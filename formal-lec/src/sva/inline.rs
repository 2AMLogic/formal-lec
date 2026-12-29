//! The concurrent assertions written in the modules of a netlist, read as
//! items for [`super::bounded::check`].
//!
//! The Verilog reader keeps each `[label :] (assert | assume | cover)
//! property (...);` of a module body as text, with its line
//! ([`crate::frontend::verilog::Assertion`]). [`read`] expands the hierarchy
//! of the netlist under its top module with the assertions kept, and reads
//! every statement it meets as one item, by the reader of a properties file
//! and over the same subset, with the lines of the netlist. An item of a
//! module below the top carries the [`Expansion`] of its instance, so that
//! the check binds its names as the logic of the instance binds its bits: a
//! port reads what the instance joins it to, and an internal net its own
//! net under the path of the instance.
//!
//! # Binding
//!
//! A check, and a replay, binds the items below the top module to the
//! netlist and the top module it is given, not to those they were read
//! from. When an instance there does not state an item on the same line, no
//! item is judged.
//!
//! # Order
//!
//! The items come in the order of the expansion: the assertions of the top
//! module in source order first, then, for each instance in source order,
//! those of the instance and then those below it. Every instance of a module
//! contributes its own items, so a module instantiated twice gives its
//! assertions twice, under two paths. A module that the top module does not
//! instantiate gives none. [`read`] returns the inline items followed by
//! those of the properties file it is given, and that is the item order of
//! the check: the index `property` of a result counts both, inline items
//! first.
//!
//! # Labels
//!
//! A label names an item under the path of its instance: `p` in the top
//! module or in the properties file, `u0.p` in an instance `u0`. Two items
//! whose labels so joined are one and the same are an error, so a label of
//! the properties file that the top module uses too is refused, while the
//! one label in two instances of one module is not: it names two items
//! under two paths.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use super::{parse_at, Inline, Item, SvaError};
use crate::frontend::verilog::{Expansion, FlattenErrorKind};
use crate::lec::{self, Diagnostic, Netlist, Side};

/// Why the assertions written in the modules of a netlist cannot be read
/// as items.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The hierarchy under the top module cannot be expanded. A check of
    /// the netlist reports the same diagnostics, which say why, so a caller
    /// about to run one reports them from there.
    Hierarchy(Vec<Diagnostic>),
    /// The hierarchy expands, but keeping the assertions under the top
    /// module takes the expansion past a bound of
    /// [`crate::frontend::verilog`]. `name` is the instance at which it
    /// did and `detail` the bound.
    Bound { name: String, detail: String },
    /// A statement is outside the accepted subset, at the line of its error.
    /// `instance` is the path of the instance whose module holds it, empty
    /// in the top module.
    Assertion { instance: String, error: SvaError },
    /// Two items have one label once the path of each instance is joined
    /// to it. `name` is that label, and `first` and `second` say where each
    /// item stands.
    Label {
        name: String,
        first: String,
        second: String,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Hierarchy(diagnostics) => {
                write!(
                    f,
                    "the hierarchy under the top module cannot be expanded, with {} diagnostics",
                    diagnostics.len()
                )?;
                if let Some(first) = diagnostics.first() {
                    write!(f, "; the first is about `{}`: {}", first.name, first.detail)?;
                }
                Ok(())
            }
            Self::Bound { name, detail } => write!(
                f,
                "keeping the assertions under the top module is beyond a bound of the expansion: \
                 {detail}, at `{name}`"
            ),
            Self::Assertion { instance, error } => {
                write!(f, "property line {}", error.line)?;
                if !instance.is_empty() {
                    write!(f, " of instance `{instance}`")?;
                }
                write!(f, ": {}", error.message)
            }
            Self::Label {
                name,
                first,
                second,
            } => {
                write!(
                    f,
                    "the label `{name}` names two items, at {first} and at {second}"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

/// The items of a check of `netlist`: those of the concurrent assertions
/// written in its modules under its top module, in the order of the
/// expansion, followed by `file`, the items of its properties file. See
/// the module documentation for the order and the rule on labels.
pub fn read(netlist: &Netlist<'_>, file: &[Item]) -> Result<Vec<Item>, Error> {
    let mut diagnostics = Vec::new();
    let Some(top) = lec::top_module(netlist, Side::Gold, &mut diagnostics) else {
        return Err(Error::Hierarchy(one_netlist(diagnostics)));
    };
    let flat = match netlist.design.flattened_with_assertions(top) {
        Ok(flat) => flat,
        Err(errors) => return Err(hierarchy(netlist, top, errors)),
    };
    let expansions: Vec<Arc<Expansion>> = flat
        .expansions()
        .iter()
        .map(|expansion| Arc::new(expansion.clone()))
        .collect();
    let mut items = Vec::with_capacity(flat.assertions().len());
    for assertion in flat.assertions() {
        let instance = assertion.instance.clone().unwrap_or_default();
        let mut read =
            parse_at(&assertion.text, assertion.line).map_err(|error| Error::Assertion {
                instance: instance.clone(),
                error,
            })?;
        debug_assert_eq!(read.len(), 1, "one statement reads as one item");
        let Some(mut item) = read.pop() else {
            continue;
        };
        item.inline = Some(Inline {
            line: assertion.line,
            instance,
        });
        item.expansion = assertion
            .expansion
            .map(|index| Arc::clone(&expansions[index]));
        items.push(item);
    }
    let mut labels = BTreeMap::new();
    for item in items.iter().chain(file) {
        let Some(label) = &item.label else {
            continue;
        };
        if let Some(first) = labels.insert(item.name(), place(item)) {
            return Err(Error::Label {
                name: label.clone(),
                first,
                second: place(item),
            });
        }
    }
    items.extend(file.iter().cloned());
    Ok(items)
}

/// Why an item, by its index, cannot be bound to a netlist, or under no
/// index why none can.
pub(super) type Unbound = (Option<usize>, String);

/// `items` with every item of an instance below the top module bound to the
/// hierarchy of `netlist` under its top module, whatever netlist it was read
/// from: the bits an [`Expansion`] holds mean something only in the
/// flattened netlist it came from. Such an item is one `netlist` holds when
/// the module of its instance states the same item on the same line. The
/// error gives each index that is not, or why no binding can be had, under
/// no index. A netlist that does not expand at all leaves the items as they
/// are, for the check to report.
pub(super) fn rebind<'i>(
    netlist: &Netlist<'_>,
    items: &'i [Item],
) -> Result<Cow<'i, [Item]>, Vec<Unbound>> {
    let below = |item: &Item| {
        item.expansion.is_some()
            || item
                .inline
                .as_ref()
                .is_some_and(|inline| !inline.instance.is_empty())
    };
    if !items.iter().any(below) {
        return Ok(Cow::Borrowed(items));
    }
    let Some(top) = lec::top_module(netlist, Side::Gold, &mut Vec::new()) else {
        return Ok(Cow::Borrowed(items));
    };
    let flat = match netlist.design.flattened_with_assertions(top) {
        Ok(flat) => flat,
        Err(errors) => {
            return match hierarchy(netlist, top, errors) {
                Error::Hierarchy(_) => Ok(Cow::Borrowed(items)),
                error => Err(vec![(None, error.to_string())]),
            }
        }
    };
    let mut statements: BTreeMap<(&str, usize), Vec<_>> = BTreeMap::new();
    for assertion in flat.assertions() {
        if let Some(instance) = &assertion.instance {
            statements
                .entry((instance, assertion.line))
                .or_default()
                .push(assertion);
        }
    }
    let expansions: Vec<Arc<Expansion>> = flat
        .expansions()
        .iter()
        .map(|expansion| Arc::new(expansion.clone()))
        .collect();
    let mut bound = items.to_vec();
    let mut missing = Vec::new();
    for (index, item) in bound.iter_mut().enumerate() {
        if !below(item) {
            continue;
        }
        let found = item.inline.as_ref().and_then(|inline| {
            statements
                .get(&(inline.instance.as_str(), inline.line))?
                .iter()
                .find(|assertion| {
                    parse_at(&assertion.text, assertion.line)
                        .is_ok_and(|read| read.first() == Some(&*item))
                })?
                .expansion
        });
        match found {
            Some(expansion) => item.expansion = Some(Arc::clone(&expansions[expansion])),
            None => missing.push((
                Some(index),
                "the netlist being checked does not hold this statement in this instance \
                 under its top module; read the inline items from that netlist"
                    .to_owned(),
            )),
        }
    }
    if missing.is_empty() {
        Ok(Cow::Owned(bound))
    } else {
        Err(missing)
    }
}

/// Why the expansion with its assertions failed: the hierarchy itself, when
/// it does not expand without them either, and otherwise the bound the
/// assertions took it past. There is one such bound, since the expansion
/// stops at it.
fn hierarchy(
    netlist: &Netlist<'_>,
    top: &crate::frontend::verilog::Module,
    errors: Vec<crate::frontend::verilog::FlattenError>,
) -> Error {
    let bound = match errors.as_slice() {
        [error] if error.kind == FlattenErrorKind::Bound => Some(error),
        _ => None,
    };
    match bound.filter(|_| netlist.design.flattened(top, &[]).is_ok()) {
        Some(error) => Error::Bound {
            name: error.name.clone(),
            detail: error.detail.clone(),
        },
        None => Error::Hierarchy(one_netlist(lec::flatten_diagnostics(errors, Side::Gold))),
    }
}

/// The diagnostics of the one netlist of a check, which no side they are
/// about: `side` is cleared, as the reports of the check clear it.
fn one_netlist(diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    diagnostics
        .into_iter()
        .map(|mut diagnostic| {
            diagnostic.side = None;
            diagnostic
        })
        .collect()
}

/// Where an item stands, for an error: its line, in the netlist and under
/// the path of its instance, or in the properties file.
fn place(item: &Item) -> String {
    let line = format!("line {}", item.line);
    match &item.inline {
        Some(inline) if !inline.instance.is_empty() => {
            format!("{line} of instance `{}`", inline.instance)
        }
        Some(_) => format!("{line} of the netlist"),
        None => format!("{line} of the properties file"),
    }
}
