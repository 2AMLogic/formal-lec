//! Seeded faults in a mapped netlist.
//!
//! [`mutate`] changes one cell of a netlist under a seed: it swaps the type
//! of one instance for another cell of the same library with the same pins,
//! or it swaps the nets on two pins of one instance. Both keep the ports of
//! the module, so the checker and the oracles can compare the mutant with
//! the reference as they compare the original. The choice is a function of
//! the seed alone: the same seed gives the same mutant, and a report names
//! a mutant by fixture, seed and mutation.
//!
//! A swap of two pins of a commutative cell changes nothing, and a type swap
//! can change nothing else; those mutants are equivalent to the original and
//! are counted as such by the check. A swap can also tie two outputs
//! together or close a loop, which the checker reports as `unknown`.

use std::fmt;
use std::ops::Range;

use serde::{Deserialize, Serialize};

/// Which change a mutation makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutationKind {
    /// The cell of the instance is replaced by another cell with the same
    /// pins.
    CellType,
    /// The nets on two pins of the instance are exchanged.
    ConnectionSwap,
}

/// One mutation, as a report names it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Mutation {
    pub seed: u64,
    pub kind: MutationKind,
    /// The instance the mutation changes.
    pub instance: String,
    pub detail: String,
}

/// One cell of a library: its name, the names of its pins and those of
/// its input pins.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CellSpec {
    pub name: String,
    pub pins: Vec<String>,
    pub inputs: Vec<String>,
}

/// A cell instance with named pin connections, as the mutator reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance<'a> {
    pub cell: &'a str,
    pub name: &'a str,
    /// The span of the cell type in the source.
    pub cell_span: Range<usize>,
    /// The pins in source order: the pin name and the span of its argument.
    pub pins: Vec<(&'a str, Range<usize>)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MutationError {
    /// The source holds no instance with named pin connections.
    NoInstance,
    /// Every instance was passed over: none can be changed.
    NothingToChange { passed: usize },
}

impl fmt::Display for MutationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MutationError::NoInstance => write!(f, "the netlist holds no instance with named pins"),
            MutationError::NothingToChange { passed } => write!(
                f,
                "none of the {passed} instances can be changed: each has one pin and no \
                 alternative cell"
            ),
        }
    }
}

impl std::error::Error for MutationError {}

/// The instances of `source` with named pin connections:
/// `cell name (.pin(net), ...);`. Comments are skipped.
pub fn instances(source: &str) -> Vec<Instance<'_>> {
    let text = blank_comments(source);
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if !is_ident(bytes[at]) || !starts_word(bytes, at) {
            at += 1;
            continue;
        }
        let cell = identifier(bytes, at);
        let next = whitespace(bytes, cell.end);
        if next == cell.end || !bytes.get(next).is_some_and(|&byte| is_ident(byte)) {
            at = cell.end;
            continue;
        }
        let name = identifier(bytes, next);
        let mut open = whitespace(bytes, name.end);
        if open == name.end || bytes.get(open) != Some(&b'(') {
            at = name.end;
            continue;
        }
        open += 1;
        let Some(close) = matching(bytes, open) else {
            at = open;
            continue;
        };
        let Some(pins) = pin_arguments(&text, open..close) else {
            at = close + 1;
            continue;
        };
        found.push(Instance {
            cell: &source[cell.clone()],
            name: &source[name.clone()],
            cell_span: cell,
            pins: pins
                .into_iter()
                .map(|(pin, argument)| (source[pin].as_ref(), argument))
                .collect(),
        });
        at = close + 1;
    }
    found
}

/// Mutates `source` under `seed`: the result and the mutation it names.
/// The instance is drawn from those of the source, then the change from
/// what that instance allows. `cells` gives the cells of the library of the
/// netlist, which a type swap draws from.
pub fn mutate(
    source: &str,
    cells: &[CellSpec],
    seed: u64,
) -> Result<(String, Mutation), MutationError> {
    let found = instances(source);
    if found.is_empty() {
        return Err(MutationError::NoInstance);
    }
    let mut draw = SplitMix::new(seed);
    let first = draw.next() as usize % found.len();
    for passed in 0..found.len() {
        let index = (first + passed) % found.len();
        let instance = &found[index];
        let kind = draw.next() % 2;
        let alternatives: Vec<&CellSpec> = cells
            .iter()
            .filter(|cell| {
                cell.name != instance.cell
                    && same_pins(
                        cell,
                        &instance
                            .pins
                            .iter()
                            .map(|(pin, _)| *pin)
                            .collect::<Vec<_>>(),
                    )
            })
            .collect();
        if kind == 0 && !alternatives.is_empty() {
            let cell = alternatives[draw.next() as usize % alternatives.len()];
            let mut text = String::with_capacity(source.len() + cell.name.len());
            text.push_str(&source[..instance.cell_span.start]);
            text.push_str(&cell.name);
            text.push_str(&source[instance.cell_span.end..]);
            return Ok((
                text,
                Mutation {
                    seed,
                    kind: MutationKind::CellType,
                    instance: instance.name.to_owned(),
                    detail: format!("{} -> {}", instance.cell, cell.name),
                },
            ));
        }
        // A swap of two input pins keeps every output driven; one that
        // touches an output would tie two drivers to a net.
        let Some(spec) = cells.iter().find(|cell| cell.name == instance.cell) else {
            continue;
        };
        let swappable: Vec<usize> = instance
            .pins
            .iter()
            .enumerate()
            .filter(|(_, (pin, _))| spec.inputs.iter().any(|input| input == pin))
            .map(|(index, _)| index)
            .collect();
        let count = swappable.len();
        if count >= 2 {
            let first_pin = swappable[draw.next() as usize % count];
            let mut second_pin = swappable[draw.next() as usize % (count - 1)];
            if second_pin >= first_pin {
                let position = swappable
                    .iter()
                    .position(|&index| index == second_pin)
                    .unwrap_or(0);
                second_pin = swappable[(position + 1) % count];
            }
            let (a, b) = (&instance.pins[first_pin].1, &instance.pins[second_pin].1);
            let (low, high) = if a.start < b.start { (a, b) } else { (b, a) };
            let mut text = String::with_capacity(source.len());
            text.push_str(&source[..low.start]);
            text.push_str(&source[high.clone()]);
            text.push_str(&source[low.end..high.start]);
            text.push_str(&source[low.clone()]);
            text.push_str(&source[high.end..]);
            return Ok((
                text,
                Mutation {
                    seed,
                    kind: MutationKind::ConnectionSwap,
                    instance: instance.name.to_owned(),
                    detail: format!(
                        ".{} <-> .{}",
                        instance.pins[first_pin].0, instance.pins[second_pin].0
                    ),
                },
            ));
        }
    }
    Err(MutationError::NothingToChange {
        passed: found.len(),
    })
}

fn same_pins(cell: &CellSpec, pins: &[&str]) -> bool {
    let mut names: Vec<&str> = cell.pins.iter().map(String::as_str).collect();
    names.sort_unstable();
    let mut pins = pins.to_vec();
    pins.sort_unstable();
    names == pins
}

/// The first two integers a seed gives, and those after.
struct SplitMix(u64);

impl SplitMix {
    fn new(seed: u64) -> Self {
        SplitMix(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// `source` with every comment replaced by spaces, so offsets are kept.
fn blank_comments(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut text = source.as_bytes().to_vec();
    let mut at = 0;
    while at < bytes.len() {
        let end = if bytes[at..].starts_with(b"//") {
            Some(source[at..].find('\n').map_or(bytes.len(), |n| at + n))
        } else if bytes[at..].starts_with(b"/*") {
            Some(
                source[at + 2..]
                    .find("*/")
                    .map_or(bytes.len(), |n| at + n + 4),
            )
        } else {
            None
        };
        match end {
            Some(end) => {
                text[at..end].iter_mut().for_each(|byte| {
                    if *byte != b'\n' {
                        *byte = b' ';
                    }
                });
                at = end;
            }
            None => at += 1,
        }
    }
    String::from_utf8(text).expect("comments are blanked byte for byte")
}

fn is_ident(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$'
}

fn starts_word(bytes: &[u8], at: usize) -> bool {
    at == 0 || !is_ident(bytes[at - 1])
}

fn whitespace(bytes: &[u8], mut at: usize) -> usize {
    while bytes.get(at).is_some_and(u8::is_ascii_whitespace) {
        at += 1;
    }
    at
}

fn identifier(bytes: &[u8], start: usize) -> Range<usize> {
    let mut end = start;
    while bytes.get(end).is_some_and(|&byte| is_ident(byte)) {
        end += 1;
    }
    start..end
}

/// The index of the parenthesis that closes the one before `open`.
fn matching(bytes: &[u8], open: usize) -> Option<usize> {
    let mut depth = 1usize;
    for (at, &byte) in bytes.iter().enumerate().skip(open) {
        match byte {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

/// The `.pin(argument)` items of the instance body `body`, as ranges into
/// the source: the pin name and its argument. The items are split at the
/// commas that separate them. `None` when an item does not start with a pin
/// name or the body has none.
fn pin_arguments(text: &str, body: Range<usize>) -> Option<Vec<(Range<usize>, Range<usize>)>> {
    let bytes = &text.as_bytes()[body.clone()];
    let mut pins = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    for (at, &byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            b',' if depth == 0 => {
                pins.push(item(bytes, start..at, body.start)?);
                start = at + 1;
            }
            _ => {}
        }
    }
    if bytes.len() > start {
        pins.push(item(bytes, start..bytes.len(), body.start)?);
    }
    (!pins.is_empty()).then_some(pins)
}

/// One `.pin(argument)` item, as the range of its pin name and of its
/// argument, moved by `offset` into the source.
fn item(bytes: &[u8], span: Range<usize>, offset: usize) -> Option<(Range<usize>, Range<usize>)> {
    let mut at = whitespace(bytes, span.start);
    if bytes.get(at) != Some(&b'.') {
        return None;
    }
    at += 1;
    let pin = identifier(bytes, at);
    if pin.is_empty() {
        return None;
    }
    let mut open = whitespace(bytes, pin.end);
    if bytes.get(open) != Some(&b'(') {
        return None;
    }
    open += 1;
    let close = matching(&bytes[span.start..], open - span.start)? + span.start;
    (close < span.end).then_some((
        pin.start + offset..pin.end + offset,
        open + offset..close + offset,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mapped::{fixtures, Side2};

    fn specs(pair: &crate::mapped::MappedPair, side: Side2) -> Vec<CellSpec> {
        pair.parse()
            .expect("the pair parses")
            .side(side)
            .1
            .cells()
            .map(|(name, cell)| CellSpec {
                name: name.to_owned(),
                pins: cell.pins().map(|(pin, _)| pin.to_owned()).collect(),
                inputs: cell
                    .pins()
                    .filter(|(_, pin)| {
                        pin.direction() == Some(formal_lec::frontend::liberty::Direction::Input)
                    })
                    .map(|(pin, _)| pin.to_owned())
                    .collect(),
            })
            .collect()
    }

    const SOURCE: &str = "\
// a comment with an instance (fake) (.A(x)); in it
module m (input a, input b, output y);
    /* block nd2 u1 (.A1(a), .A2(b), .ZN(y)); */
    nd2 u1 /* here */ (.A1(a), .A2(b), .ZN(y));
    buf (y, a);
endmodule
";

    #[test]
    fn reads_named_pin_instances_and_skips_comments_and_primitives() {
        let found = instances(SOURCE);
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].cell, found[0].name), ("nd2", "u1"));
        assert_eq!(
            found[0]
                .pins
                .iter()
                .map(|(pin, argument)| (*pin, &SOURCE[argument.clone()]))
                .collect::<Vec<_>>(),
            [("A1", "a"), ("A2", "b"), ("ZN", "y")]
        );
    }

    #[test]
    fn the_same_seed_gives_the_same_mutant_and_seeds_differ() {
        let inputs = || vec!["A1".to_owned(), "A2".to_owned()];
        let cells = [
            CellSpec {
                name: "nd2".to_owned(),
                pins: vec!["A1".to_owned(), "A2".to_owned(), "ZN".to_owned()],
                inputs: inputs(),
            },
            CellSpec {
                name: "nr2".to_owned(),
                pins: vec!["A1".to_owned(), "A2".to_owned(), "ZN".to_owned()],
                inputs: inputs(),
            },
            CellSpec {
                name: "xr2".to_owned(),
                pins: vec!["A1".to_owned(), "A2".to_owned(), "Z".to_owned()],
                inputs: inputs(),
            },
        ];
        let (text, mutation) = mutate(SOURCE, &cells, 3).expect("a mutant");
        assert_eq!(mutation.kind, MutationKind::ConnectionSwap);
        assert_eq!((mutation.seed, mutation.instance.as_str()), (3, "u1"));
        assert_eq!(mutation.detail, ".A2 <-> .A1");
        assert!(
            text.contains("nd2 u1 /* here */ (.A1(b), .A2(a), .ZN(y));"),
            "{text}"
        );
        assert_eq!(
            mutate(SOURCE, &cells, 3).expect("a mutant"),
            (text.clone(), mutation)
        );
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..16 {
            seen.insert(mutate(SOURCE, &cells, seed).expect("a mutant").0);
        }
        assert!(seen.len() >= 2);
    }

    #[test]
    fn a_type_swap_takes_a_cell_with_the_same_pins() {
        let cells = specs(&fixtures()[0], Side2::Gate);
        let (text, mutation) = mutate(&fixtures()[0].gate.source, &cells, 0).expect("a mutant");
        assert_eq!(mutation.kind, MutationKind::CellType);
        assert!(text.contains(&format!(
            "{} {} (",
            mutation.detail.split(" -> ").nth(1).unwrap(),
            mutation.instance
        )));
        let parsed = crate::mapped::MappedPair {
            name: "mutant".to_owned(),
            gold: fixtures()[0].gold.clone(),
            gate: crate::mapped::Side {
                source: text,
                ..fixtures()[0].gate.clone()
            },
        }
        .parse()
        .expect("the mutant parses");
        assert_eq!(parsed.gate.0.modules().len(), 1);
    }

    #[test]
    fn every_fixture_yields_a_mutant_for_many_seeds() {
        for pair in fixtures() {
            let cells = specs(&pair, Side2::Gate);
            let mut distinct = std::collections::BTreeSet::new();
            for seed in 0..64 {
                let (_, mutation) = mutate(&pair.gate.source, &cells, seed)
                    .unwrap_or_else(|error| panic!("{}: {error}", pair.name));
                distinct.insert((mutation.instance.clone(), mutation.detail.clone()));
            }
            assert!(distinct.len() >= 8, "{}: {}", pair.name, distinct.len());
        }
    }

    #[test]
    fn a_netlist_without_instances_cannot_be_mutated() {
        assert_eq!(
            mutate("module m; assign y = a; endmodule", &[], 1),
            Err(MutationError::NoInstance)
        );
        let one = "module m; inv1 u (.I(a), .ZN(y)); endmodule";
        let cells = [CellSpec {
            name: "inv1".to_owned(),
            pins: vec!["I".to_owned(), "ZN".to_owned()],
            inputs: vec!["I".to_owned()],
        }];
        assert!(matches!(
            mutate(one, &cells, 1),
            Err(MutationError::NothingToChange { passed: 1 })
        ));
    }
}
