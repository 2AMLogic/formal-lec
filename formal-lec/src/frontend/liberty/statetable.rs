//! A `statetable` group read as a latch or a flip-flop.
//!
//! Written from the published Liberty syntax of the group:
//! `statetable ("inputs", "nodes") { table : "row, row"; }`, each row
//! `input values : current node value : next node value`. An input value is
//! `L`, `H`, `-` or `L/H`, and for a clock also `R`, `F`, `~R` or `~F`. A
//! current value is `L`, `H`, `-` or `L/H`, and a next value `L`, `H` or `N`
//! (no change).
//!
//! The reading is strict: every combination of inputs and current value needs
//! a row, and the rows that match one combination must agree. So nothing
//! rests on a rule of precedence between rows.

use super::Expr;

/// The most table inputs read; the table is expanded over all their values.
const MAX_INPUTS: usize = 10;

/// The model a table describes.
pub(super) enum Model {
    Latch {
        data_in: Expr,
        enable: Expr,
    },
    FlipFlop {
        next_state: Expr,
        clocked_on: Expr,
        clear: Option<Expr>,
        preset: Option<Expr>,
    },
}

/// The events of one input, as bits of a mask.
const LOW: u8 = 1;
const HIGH: u8 = 2;
const RISE: u8 = 4;
const FALL: u8 = 8;

struct Row {
    inputs: Vec<u8>,
    current: u8,
    /// `None` for no change.
    next: Option<bool>,
}

/// What the table does to the node under one combination of inputs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    Clear,
    Set,
    Hold,
    Toggle,
}

impl Action {
    fn next(self, current: bool) -> bool {
        match self {
            Action::Clear => false,
            Action::Set => true,
            Action::Hold => current,
            Action::Toggle => !current,
        }
    }
}

fn input_mask(symbol: &str) -> Option<u8> {
    Some(match symbol {
        "L" => LOW,
        "H" => HIGH,
        "L/H" | "H/L" => LOW | HIGH,
        "-" => LOW | HIGH | RISE | FALL,
        "R" => RISE,
        "F" => FALL,
        "~R" => LOW | HIGH | FALL,
        "~F" => LOW | HIGH | RISE,
        _ => return None,
    })
}

fn rows(table: &str, inputs: usize) -> Result<Vec<Row>, String> {
    // A string that spans lines keeps its line continuations.
    let table = table.replace('\\', " ");
    let mut rows = Vec::new();
    for (index, text) in table.split(',').enumerate() {
        if text.trim().is_empty() {
            continue;
        }
        let number = index + 1;
        let fields: Vec<Vec<&str>> = text
            .split(':')
            .map(|field| field.split_whitespace().collect())
            .collect();
        let [values, current, next] = &fields[..] else {
            return Err(format!("row {number} does not have three fields"));
        };
        let ([current], [next]) = (&current[..], &next[..]) else {
            return Err(format!("row {number} needs one current and one next value"));
        };
        if values.len() != inputs {
            return Err(format!(
                "row {number} has {} input values for {inputs} inputs",
                values.len()
            ));
        }
        let inputs = values
            .iter()
            .map(|symbol| {
                input_mask(symbol)
                    .ok_or_else(|| format!("row {number} has the input value {symbol:?}"))
            })
            .collect::<Result<_, _>>()?;
        let current = match *current {
            "L" => LOW,
            "H" => HIGH,
            "-" | "L/H" | "H/L" => LOW | HIGH,
            other => return Err(format!("row {number} has the current value {other:?}")),
        };
        let next = match *next {
            "L" => Some(false),
            "H" => Some(true),
            "N" => None,
            other => {
                return Err(format!(
                    "row {number} has the next value {other:?}, and only L, H and N are modelled"
                ))
            }
        };
        rows.push(Row {
            inputs,
            current,
            next,
        });
    }
    Ok(rows)
}

/// The action of `rows` when each input has the event in `events`.
fn action(rows: &[Row], names: &[String], events: &[u8]) -> Result<Action, String> {
    let describe = || {
        names
            .iter()
            .zip(events)
            .map(|(name, &event)| {
                let value = match event {
                    LOW => "L",
                    HIGH => "H",
                    RISE => "R",
                    _ => "F",
                };
                format!("{name}={value}")
            })
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut next = [None; 2];
    for (current, slot) in [false, true].into_iter().zip(&mut next) {
        let mask = if current { HIGH } else { LOW };
        for row in rows {
            let matches =
                row.current & mask != 0 && row.inputs.iter().zip(events).all(|(m, &e)| m & e != 0);
            if !matches {
                continue;
            }
            let value = row.next.unwrap_or(current);
            if slot.is_some_and(|found| found != value) {
                return Err(format!("rows disagree at {}", describe()));
            }
            *slot = Some(value);
        }
    }
    let [Some(from_low), Some(from_high)] = next else {
        return Err(format!("no row covers {}", describe()));
    };
    Ok(match (from_low, from_high) {
        (false, false) => Action::Clear,
        (true, true) => Action::Set,
        (false, true) => Action::Hold,
        (true, false) => Action::Toggle,
    })
}

/// Reads the table of the one node `node` over the inputs `names`.
pub(super) fn model(names: &[String], node: &str, table: &str) -> Result<Model, String> {
    if names.is_empty() || names.len() > MAX_INPUTS {
        return Err(format!("it needs from 1 to {MAX_INPUTS} inputs"));
    }
    let rows = rows(table, names.len())?;
    let mut clocks = (0..names.len()).filter(|&input| {
        // `-` includes the edges too, and names no clock.
        rows.iter().any(|row| {
            let mask = row.inputs[input];
            mask & (RISE | FALL) != 0 && mask != LOW | HIGH | RISE | FALL
        })
    });
    let clock = clocks.next();
    if clocks.next().is_some() {
        return Err("more than one input has edge values".to_owned());
    }
    let data: Vec<usize> = (0..names.len()).filter(|&i| Some(i) != clock).collect();
    let data_names: Vec<&str> = data.iter().map(|&i| names[i].as_str()).collect();
    let actions = |clock_event: u8| -> Result<Vec<Action>, String> {
        (0..1usize << data.len())
            .map(|values| {
                let mut events = vec![clock_event; names.len()];
                for (bit, &input) in data.iter().enumerate() {
                    events[input] = if values >> bit & 1 == 1 { HIGH } else { LOW };
                }
                action(&rows, names, &events)
            })
            .collect()
    };
    let level = actions(LOW)?;
    if level.contains(&Action::Toggle) {
        return Err("the node oscillates while the inputs are stable".to_owned());
    }
    let where_is = |actions: &[Action], wanted: Action| -> Vec<bool> {
        actions.iter().map(|&action| action == wanted).collect()
    };
    let Some(clock) = clock else {
        let enable: Vec<bool> = level.iter().map(|&a| a != Action::Hold).collect();
        let set = where_is(&level, Action::Set);
        // While the latch holds, its data is free.
        let free = level.iter().map(|&a| a != Action::Clear).collect();
        return Ok(Model::Latch {
            data_in: function(set, free, &data_names),
            enable: function(enable.clone(), enable, &data_names),
        });
    };
    if actions(HIGH)? != level {
        return Err("what it does without an edge depends on the level of the clock".to_owned());
    }
    let (rise, fall) = (actions(RISE)?, actions(FALL)?);
    let (edge, rising) = match (rise != level, fall != level) {
        (true, false) => (rise, true),
        (false, true) => (fall, false),
        (true, true) => return Err("it acts on both edges of the clock".to_owned()),
        (false, false) => return Err("no edge of the clock changes the node".to_owned()),
    };
    if level
        .iter()
        .zip(&edge)
        .any(|(&level, &edge)| level != Action::Hold && level != edge)
    {
        return Err("a clock edge overrides a level-sensitive row".to_owned());
    }
    // `next_state` reads the node too, as the variable above the data.
    let (mut lower, mut upper) = (Vec::new(), Vec::new());
    for current in [false, true] {
        for (&level, &edge) in level.iter().zip(&edge) {
            let free = level != Action::Hold;
            lower.push(!free && edge.next(current));
            upper.push(free || edge.next(current));
        }
    }
    let mut state_names = data_names.clone();
    state_names.push(node);
    let control = |wanted: Action| {
        let found = where_is(&level, wanted);
        found
            .contains(&true)
            .then(|| function(found.clone(), found, &data_names))
    };
    let clocked_on = Expr::Ref(names[clock].clone());
    Ok(Model::FlipFlop {
        next_state: function(lower, upper, &state_names),
        clocked_on: if rising {
            clocked_on
        } else {
            Expr::Not(Box::new(clocked_on))
        },
        clear: control(Action::Clear),
        preset: control(Action::Set),
    })
}

/// A function that is 1 wherever `lower` is and 0 wherever `upper` is not,
/// over `names`; bit `i` of an index is the value of `names[i]`. It reads no
/// name it can do without, taken one at a time.
fn function(mut lower: Vec<bool>, mut upper: Vec<bool>, names: &[&str]) -> Expr {
    for variable in 0..names.len() {
        let bit = 1 << variable;
        let free = (0..lower.len()).all(|i| !lower[i] || upper[i ^ bit]);
        if free {
            lower = (0..lower.len())
                .map(|i| lower[i] || lower[i ^ bit])
                .collect();
            upper = (0..upper.len())
                .map(|i| upper[i] && upper[i ^ bit])
                .collect();
        }
    }
    cover(&lower, &upper, names).0
}

/// An irredundant sum of products between `lower` and `upper` with the truth
/// table it has, after Minato, *Fast Generation of Irredundant
/// Sum-of-Products Forms from Binary Decision Diagrams* (SASIMI 1992).
fn cover(lower: &[bool], upper: &[bool], names: &[&str]) -> (Expr, Vec<bool>) {
    if !lower.contains(&true) {
        return (Expr::Const(false), vec![false; lower.len()]);
    }
    if !upper.contains(&false) {
        return (Expr::Const(true), vec![true; lower.len()]);
    }
    // Neither bound is trivial, so a variable is left.
    let half = lower.len() / 2;
    let rest = &names[..names.len() - 1];
    let name = Expr::Ref(names[names.len() - 1].to_owned());
    let (l0, l1) = lower.split_at(half);
    let (u0, u1) = upper.split_at(half);
    let only = |l: &[bool], other: &[bool]| -> Vec<bool> {
        l.iter().zip(other).map(|(&l, &o)| l && !o).collect()
    };
    let (e0, t0) = cover(&only(l0, u1), u0, rest);
    let (e1, t1) = cover(&only(l1, u0), u1, rest);
    let left: Vec<bool> = (0..half)
        .map(|i| (l0[i] && !t0[i]) || (l1[i] && !t1[i]))
        .collect();
    let both: Vec<bool> = u0.iter().zip(u1).map(|(&a, &b)| a && b).collect();
    let (ed, td) = cover(&left, &both, rest);
    let table = (0..half)
        .map(|i| t0[i] || td[i])
        .chain((0..half).map(|i| t1[i] || td[i]))
        .collect();
    let expr = or(
        or(and(Expr::Not(Box::new(name.clone())), e0), and(name, e1)),
        ed,
    );
    (expr, table)
}

fn and(literal: Expr, term: Expr) -> Expr {
    match term {
        Expr::Const(false) => Expr::Const(false),
        Expr::Const(true) => literal,
        term => Expr::And(Box::new(literal), Box::new(term)),
    }
}

fn or(left: Expr, right: Expr) -> Expr {
    match (left, right) {
        (Expr::Const(false), other) | (other, Expr::Const(false)) => other,
        (left, right) => Expr::Or(Box::new(left), Box::new(right)),
    }
}
