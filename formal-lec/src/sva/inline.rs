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
//! # Scope
//!
//! The `sequence` and `property` declarations, the `default clocking` and the
//! `default disable iff` of a module body
//! ([`crate::frontend::verilog::Module::declarations`]) hold in that module
//! alone, for every instance of it: not in a parent, a child or a sibling,
//! nor in the properties file, whose own declarations and defaults hold in
//! the file alone. A statement with no `@(...)`, its own or that of the
//! property it names, takes the default clock, and is an error without one;
//! a statement with no `disable iff` takes the default condition. A second
//! default of one kind in a module is an error, as is a declaration that has
//! the name of a net. Where a statement or a declaration reads as a net a
//! name that is no net of its module and that another module (or, with
//! [`read_file`], the properties file) declares, that is an error too.
//!
//! # Binding
//!
//! A check, and a replay, binds the items below the top module to the
//! netlist and the top module it is given, not to those they were read
//! from. When an instance there does not state an item on the same line, read
//! with the declarations and defaults of its module there, no item is judged.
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
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

use super::parse::{module_declarations, parse_module, ModuleItems, Piece};
use super::{ErrorKind, Inline, Item, PropertiesFile, SvaError};
use crate::frontend::verilog::{Declaration, Expansion, FlattenErrorKind, Module};
use crate::lec::{self, Diagnostic, Netlist, Side};

/// The most that declarations and defaults may copy into the statements of
/// all instances together: one for every term and every expression node, as
/// [`super::MAX_EXPANDED_SIZE`] counts for one statement.
pub const MAX_INLINE_COPIED_SIZE: usize = 1 << 22;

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
    /// A statement, a declaration or a default is outside the accepted
    /// subset, at the line of its error.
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
    read_beside(netlist, file, &BTreeSet::new())
}

/// [`read`] with the properties file as [`super::parse_file`] gives it, so
/// that a module that uses a sequence or property declared in the file alone
/// is an error at its line.
pub fn read_file(netlist: &Netlist<'_>, file: &PropertiesFile) -> Result<Vec<Item>, Error> {
    read_beside(netlist, &file.items, &file.declared)
}

fn read_beside(
    netlist: &Netlist<'_>,
    file: &[Item],
    file_declared: &BTreeSet<String>,
) -> Result<Vec<Item>, Error> {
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

    // What the modules of the netlist and the properties file declare.
    let mut elsewhere: BTreeSet<&str> = file_declared.iter().map(String::as_str).collect();
    for module in netlist.design.modules() {
        let declared = module_declarations(&pieces(module.declarations()));
        elsewhere.extend(declared.into_iter().map(|(name, _)| name));
    }

    // Every instance, so that the declarations of one without a statement
    // are checked too. A module is read once for all its instances.
    let mut modules: BTreeMap<&str, ModuleItems> = BTreeMap::new();
    let mut instances: BTreeMap<&str, &str> = BTreeMap::new();
    let mut copied = 0usize;
    for (instance, name) in flat.scopes() {
        let fail = |error| Error::Assertion {
            instance: instance.clone(),
            error,
        };
        let module = netlist
            .design
            .module(name)
            .expect("a scope names a module of the design");
        instances.insert(instance, name);
        if !modules.contains_key(name.as_str()) {
            let read = module_items(module, &elsewhere).map_err(fail)?;
            modules.insert(name, read);
        }
        copied = copied.saturating_add(modules[name.as_str()].copied);
        if copied > MAX_INLINE_COPIED_SIZE {
            return Err(Error::Bound {
                name: instance.clone(),
                detail: format!(
                    "the declarations and defaults copy more than {MAX_INLINE_COPIED_SIZE} nodes into the statements"
                ),
            });
        }
    }

    let mut items = Vec::with_capacity(flat.assertions().len());
    // How many statements of each instance have been met.
    let mut met: BTreeMap<&str, usize> = BTreeMap::new();
    for assertion in flat.assertions() {
        let instance = assertion.instance.as_deref().unwrap_or_default();
        let position = met.entry(instance).or_default();
        let mut item = modules[instances[instance]].items[*position].clone();
        *position += 1;
        item.inline = Some(Inline {
            line: assertion.line,
            instance: instance.to_owned(),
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

fn pieces(declarations: &[Declaration]) -> Vec<Piece<'_>> {
    declarations
        .iter()
        .map(|declaration| (declaration.text.as_str(), declaration.line))
        .collect()
}

/// The items of the statements of `module`, read in its own scope.
/// `elsewhere` holds names declared anywhere; those `module` neither declares
/// nor has a net of are refused in it.
fn module_items(module: &Module, elsewhere: &BTreeSet<&str>) -> Result<ModuleItems, SvaError> {
    let declarations = pieces(module.declarations());
    let nets: BTreeSet<&str> = module.nets().iter().map(|net| net.name()).collect();
    let mut foreign = elsewhere.clone();
    for (name, line) in module_declarations(&declarations) {
        if nets.contains(name) {
            return Err(super::error(
                line,
                ErrorKind::BadReference,
                format!("the name {name} is declared here and as a net"),
            ));
        }
        foreign.remove(name);
    }
    foreign.retain(|name| !nets.contains(name));
    let statements: Vec<Piece<'_>> = module
        .assertions()
        .iter()
        .map(|assertion| (assertion.text.as_str(), assertion.line))
        .collect();
    parse_module(&declarations, &statements, &foreign)
}

/// A statement of an instance of the netlist items are bound to: its place
/// among those of its module, the module, and its binding.
struct Statement<'a> {
    position: usize,
    module: &'a str,
    expansion: Option<usize>,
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
    // The statements of each instance and line, read as their modules in
    // this netlist read them now, with its declarations and defaults.
    let instances: BTreeMap<&str, &str> = flat
        .scopes()
        .iter()
        .map(|(instance, module)| (instance.as_str(), module.as_str()))
        .collect();
    let mut modules: BTreeMap<&str, Option<ModuleItems>> = BTreeMap::new();
    let mut met: BTreeMap<&str, usize> = BTreeMap::new();
    let mut statements: BTreeMap<(&str, usize), Vec<Statement<'_>>> = BTreeMap::new();
    for assertion in flat.assertions() {
        let Some(instance) = assertion.instance.as_deref() else {
            continue;
        };
        let name = instances[instance];
        modules.entry(name).or_insert_with(|| {
            let module = netlist.design.module(name)?;
            module_items(module, &BTreeSet::new()).ok()
        });
        let position = met.entry(instance).or_default();
        statements
            .entry((instance, assertion.line))
            .or_default()
            .push(Statement {
                position: *position,
                module: name,
                expansion: assertion.expansion,
            });
        *position += 1;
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
                .find(|statement| {
                    modules[statement.module]
                        .as_ref()
                        .is_some_and(|read| read.items[statement.position] == *item)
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
    match bound.filter(|_| netlist.design.flattened_for_sva(top).is_ok()) {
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
