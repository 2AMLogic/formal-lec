//! A cycle simulator that shares nothing with the checker: it reads the
//! parsed netlist and the library directly, settles each cycle statement by
//! statement, applies the asynchronous controls to the values the registers
//! show, and moves the registers at the edge. The value a register starts
//! from when the reset sets it is found by trying every input and every
//! initial state.
//!
//! # Latches and gated clocks
//!
//! With [`Simulator::on_clock`] the simulator knows the clock port and its
//! active edge, and a cycle is two half cycles: the clock at its active
//! level, then at its idle level. A latch takes its data while its enable is
//! high in either half, and keeps it otherwise. At the edge that starts the
//! next cycle nothing has moved but the clock: a flip-flop whose clock
//! expression was low at the end of the idle half and is high then takes its
//! next value, and otherwise keeps the value it shows. A gated clock is
//! computed from the clock and the latch output like any other net, so a
//! flip-flop behind a clock gate loads exactly when the latch holds the
//! enable, and no enable multiplexer is ever formed. Without a clock every
//! call to [`Simulator::step`] is an active edge, as before.

use std::collections::BTreeMap;

use formal_lec::frontend::liberty::{Cell, Expr, Library, Reference, Sequential};
use formal_lec::frontend::verilog::{BitExpr, Connection, Gate, Module, PinConnection, Signal};

/// Named values as a report writes them: sized binary constants.
pub type Values = BTreeMap<String, String>;

pub fn sized(bits: &[bool]) -> String {
    let digits: String = bits
        .iter()
        .map(|&bit| if bit { '1' } else { '0' })
        .collect();
    format!("{}'b{digits}", bits.len())
}

/// The bits of a sized binary constant of exactly `width` bits.
pub fn digits(value: &str, width: usize) -> Vec<bool> {
    input_digits(value, width)
        .map(|bit| bit.expect("a binary constant is fully known"))
        .collect()
}

/// Sampled inputs may leave some bits of a clock bus unknown.
fn input_digits(value: &str, width: usize) -> impl Iterator<Item = Option<bool>> + '_ {
    let (size, digits) = value.split_once("'b").expect("a sized binary constant");
    assert_eq!(size.parse(), Ok(width), "the size of {value}");
    assert_eq!(digits.len(), width, "the digits of {value}");
    digits.chars().map(move |digit| match digit {
        '0' => Some(false),
        '1' => Some(true),
        'x' => None,
        _ => panic!("{value} holds an invalid digit"),
    })
}

/// One `ff` or `latch` group of one instance, as the simulator drives it.
#[derive(Clone)]
struct Element<'a> {
    name: String,
    instance: usize,
    /// The position of the group among those of its cell.
    group: usize,
    model: &'a Sequential,
}

/// One netlist as a cycle simulator: its registers and the module it reads.
#[derive(Clone)]
pub struct Simulator<'a> {
    module: &'a Module,
    instances: Vec<(&'a Cell, &'a [PinConnection])>,
    /// The first state element of each instance, if it holds any.
    first: Vec<Option<usize>>,
    elements: Vec<Element<'a>>,
    /// What each state element holds before the cycle acts on it: a
    /// flip-flop its value, a latch its state.
    raw: Vec<bool>,
    /// Latches omitted from the initial state whose reset value is unknown.
    unspecified: Vec<usize>,
    /// The clock port and whether its active edge is falling, from
    /// [`Simulator::on_clock`].
    clock: Option<(&'a str, bool)>,
}

/// The module under fixed inputs and a fixed clock level, from a fixed
/// state, once the asynchronous controls and the transparent latches have
/// acted.
struct Settled {
    /// The value of every bit, or `None` where it stays unknown.
    bits: Vec<Option<bool>>,
    /// What each state element shows: a flip-flop its value under its
    /// controls, and a transparent latch its data under its controls.
    shown: Vec<bool>,
    /// What each flip-flop takes when its clock rises. A latch keeps what
    /// it shows.
    taken: Vec<bool>,
    /// The clock expression of each flip-flop.
    clocked: Vec<bool>,
}

impl<'a> Simulator<'a> {
    /// The simulator of `module` in `cells`, every register at 0.
    pub fn new(module: &'a Module, cells: &'a Library) -> Self {
        let mut simulator = Self {
            module,
            instances: Vec::new(),
            first: Vec::new(),
            elements: Vec::new(),
            raw: Vec::new(),
            unspecified: Vec::new(),
            clock: None,
        };
        for connection in module.connections() {
            let Connection::Instance { name, cell, pins } = connection else {
                continue;
            };
            let cell = cells.cell(cell).expect("a fixture cell is in its library");
            let groups = cell.sequential();
            simulator
                .first
                .push((!groups.is_empty()).then_some(simulator.elements.len()));
            for (group, model) in groups.iter().enumerate() {
                simulator.elements.push(Element {
                    name: if groups.len() == 1 {
                        name.clone()
                    } else {
                        format!("{name}.{}", model.symbols()[0])
                    },
                    instance: simulator.instances.len(),
                    group,
                    model,
                });
            }
            simulator.instances.push((cell, pins.as_slice()));
        }
        simulator.raw = vec![false; simulator.elements.len()];
        simulator
    }

    /// The same simulator, stepping its registers on the edges of the
    /// one-bit input port `port`: it is at its active level, 0 when
    /// `falling`, when a cycle starts, and at its idle level half a cycle
    /// later. Its value in the inputs of [`Simulator::step`] is ignored.
    #[allow(dead_code)]
    pub fn on_clock(mut self, port: &'a str, falling: bool) -> Self {
        self.clock = Some((port, falling));
        self
    }

    /// The same simulator at cycle 0: each register holds the value
    /// `initial` gives it or, failing that, the value the reset gives it.
    /// At the first sample, try every setting of omitted, unreset latches.
    /// A gate latch is overwritten before then, but an ordinary latch can
    /// affect that sample or the state carried into the next cycle.
    pub fn started(mut self, initial: &Values, reset: Option<(&str, bool)>) -> Self {
        // Only a state element that `initial` leaves out needs the value
        // the reset gives it.
        let set = reset.filter(|_| {
            self.elements
                .iter()
                .any(|element| !initial.contains_key(&element.name))
        });
        let set = set.map(|reset| self.reset_values(reset));
        self.unspecified.clear();
        for (index, element) in self.elements.iter().enumerate() {
            self.raw[index] = match initial.get(&element.name) {
                Some(value) => digits(value, 1)[0],
                None => set.as_ref().and_then(|set| set[index]).unwrap_or_else(|| {
                    if matches!(element.model, Sequential::Latch { .. }) {
                        self.unspecified.push(index);
                        return false;
                    }
                    panic!(
                        "`{}` starts free and the witness gives no value",
                        element.name
                    )
                }),
            };
        }
        for name in initial.keys() {
            assert!(
                self.elements.iter().any(|element| &element.name == name),
                "`{name}` is not a register"
            );
        }
        self
    }

    /// What the reset gives every state element, in the order
    /// [`Simulator::new`] lists them: the value element `index` shows in the
    /// first cycle when every input and every initial state shows the same
    /// one, and `None` when they do not, so the reset does not set it. The
    /// clock port starts at its active level, before any latch changes phase.
    pub fn reset_values(&self, reset: (&str, bool)) -> Vec<Option<bool>> {
        let ports: Vec<(&str, usize)> = self
            .module
            .inputs()
            // The reset is held, and the clock is tried apart.
            .filter(|net| {
                net.name() != reset.0 && self.clock.is_none_or(|(port, _)| port != net.name())
            })
            .map(|net| (net.name(), net.width()))
            .collect();
        let bits: usize = ports.iter().map(|(_, width)| width).sum();
        let level = self.clock.map(|(_, falling)| !falling);
        let mut shown: Vec<Option<bool>> = vec![None; self.elements.len()];
        let mut varies = vec![false; self.elements.len()];
        for assignment in 0..1usize << bits {
            let mut inputs = Values::new();
            let mut offset = 0;
            for (name, width) in &ports {
                let value: Vec<bool> = (0..*width)
                    .map(|bit| assignment >> (offset + *width - 1 - bit) & 1 == 1)
                    .collect();
                inputs.insert((*name).to_owned(), sized(&value));
                offset += width;
            }
            inputs.insert(reset.0.to_owned(), sized(&[reset.1]));
            for state in 0..1usize << self.elements.len() {
                let raw: Vec<bool> = (0..self.elements.len())
                    .map(|bit| state >> bit & 1 == 1)
                    .collect();
                let shown_now = self.resting(&inputs, level, &raw).shown;
                for (index, value) in shown_now.into_iter().enumerate() {
                    match (varies[index], shown[index]) {
                        (true, _) => {}
                        (false, None) => shown[index] = Some(value),
                        (false, Some(before)) if before == value => {}
                        (false, Some(_)) => varies[index] = true,
                    }
                }
            }
        }
        shown
            .into_iter()
            .zip(varies)
            .map(|(value, varies)| (!varies).then_some(value).flatten())
            .collect()
    }

    /// The names of the flip-flops, latches left out.
    #[allow(dead_code)]
    pub fn registers(&self) -> Vec<String> {
        self.elements
            .iter()
            .filter(|element| matches!(element.model, Sequential::FlipFlop { .. }))
            .map(|element| element.name.clone())
            .collect()
    }

    /// The index of each flip-flop among the state elements, for
    /// [`Simulator::reset_value`], with its name.
    #[allow(dead_code)]
    pub fn flip_flops(&self) -> Vec<(usize, String)> {
        self.elements
            .iter()
            .enumerate()
            .filter(|(_, element)| matches!(element.model, Sequential::FlipFlop { .. }))
            .map(|(index, element)| (index, element.name.clone()))
            .collect()
    }

    /// What each state element holds at the start of the cycle, a latch
    /// included, in the order [`Simulator::new`] lists them.
    #[allow(dead_code)]
    pub fn state(&self) -> Vec<bool> {
        self.raw.clone()
    }

    /// The value the flip-flops show in the cycle under `inputs`, in the
    /// order [`Simulator::registers`] names them, with the asynchronous
    /// controls applied. Nothing moves.
    #[allow(dead_code)]
    pub fn shows(&self, inputs: &Values) -> Vec<bool> {
        self.resting(inputs, None, &self.raw)
            .shown
            .into_iter()
            .zip(&self.elements)
            .filter(|(_, element)| matches!(element.model, Sequential::FlipFlop { .. }))
            .map(|(shown, _)| shown)
            .collect()
    }

    /// The value of the bit `index` of `net`, a scalar when `None`, in the
    /// cycle under `inputs`, or `None` if the bit remains unknown. Nothing moves.
    #[allow(dead_code)]
    pub fn net_value(&self, inputs: &Values, net: &str, index: Option<i32>) -> Option<bool> {
        let net = self.module.net(net).expect("the net exists");
        let bit = match index {
            Some(index) => net.bit(index).expect("the bit is in range"),
            None => net.bits().next().expect("a net has a bit"),
        };
        self.resting(inputs, None, &self.raw).bits[bit.index() as usize]
    }

    /// The value of the bit `index` of `net`, a scalar when `None`, in the
    /// cycle under `inputs`. Nothing moves.
    #[allow(dead_code)]
    pub fn net(&self, inputs: &Values, net: &str, index: Option<i32>) -> bool {
        self.net_value(inputs, net, index).expect("the net settles")
    }

    /// Advances one edge and returns the sampled net values from before it,
    /// indexed by module bit. A bit without a known value stays unknown.
    #[allow(dead_code)]
    pub fn sample(&mut self, inputs: &Values) -> Vec<Option<bool>> {
        let expected = self.edge(inputs);
        for assignment in 1..1usize << self.unspecified.len() {
            for (bit, &state) in self.unspecified.iter().enumerate() {
                self.raw[state] = assignment >> bit & 1 == 1;
            }
            assert_eq!(
                self.edge(inputs),
                expected,
                "a free initial latch value is needed for replay"
            );
        }
        self.unspecified.clear();
        let (bits, taken) = expected;
        self.raw = taken;
        bits
    }

    /// Moves the registers through one cycle under `inputs` and returns the
    /// outputs of that cycle.
    pub fn step(&mut self, inputs: &Values) -> Values {
        let bits = self.sample(inputs);
        self.module
            .outputs()
            .map(|net| {
                let word: Vec<bool> = net
                    .bits()
                    .map(|bit| bits[bit.index() as usize].expect("every output settles"))
                    .collect();
                (net.name().to_owned(), sized(&word))
            })
            .collect()
    }

    /// The settled bits of the cycle under `inputs`, and what each state
    /// element holds after the edge that ends it.
    fn edge(&self, inputs: &Values) -> (Vec<Option<bool>>, Vec<bool>) {
        let Some((_, falling)) = self.clock else {
            // Without a clock every cycle is an active edge.
            let settled = self.resting(inputs, None, &self.raw);
            return (settled.bits, settled.taken);
        };
        // The clock at its active level, then at its idle level, with the
        // latches keeping what they took in each half.
        let active = !falling;
        let first = self.resting(inputs, Some(active), &self.raw);
        let second = self.resting(inputs, Some(!active), &first.shown);
        // The edge: evaluate clock pins as the clock becomes active again;
        // every flip-flop samples its data and controls from before the edge.
        let edge = self.resting(inputs, Some(active), &second.shown);
        let mut taken = self.raw.clone();
        for (index, element) in self.elements.iter().enumerate() {
            match element.model {
                Sequential::FlipFlop { .. } => {
                    taken[index] = if !second.clocked[index] && edge.clocked[index] {
                        second.taken[index]
                    } else {
                        second.shown[index]
                    };
                }
                Sequential::Latch { .. } => taken[index] = second.shown[index],
            }
        }
        // The outputs of the cycle are settled with the registers as they
        // show in it and the clock no input of the trace.
        let bits = self.settle(inputs, None, &second.shown);
        (bits, taken)
    }

    /// The module under `inputs` and the clock port at `clock`, from the
    /// state `raw`: the asynchronous controls and the transparent latches
    /// are applied until nothing changes. Nothing moves.
    fn resting(&self, inputs: &Values, clock: Option<bool>, raw: &[bool]) -> Settled {
        let mut shown = raw.to_vec();
        loop {
            let bits = self.settle(inputs, clock, &shown);
            let mut settled = shown.clone();
            let mut clocked = vec![false; self.elements.len()];
            for (index, element) in self.elements.iter().enumerate() {
                let flag = |expr: &Option<Expr>| {
                    expr.as_ref()
                        .map(|expr| self.flag(&bits, element, &shown, expr))
                };
                let (clear, preset) = match element.model {
                    Sequential::FlipFlop {
                        clear,
                        preset,
                        clocked_on: Some(expr),
                        ..
                    } => {
                        settled[index] = raw[index];
                        // A clock expression that does not settle, as one
                        // reading a clock the inputs do not give, never rises.
                        clocked[index] = self
                            .expression(&bits, element.instance, &shown, expr, 0)
                            .unwrap_or(false);
                        (flag(clear), flag(preset))
                    }
                    Sequential::Latch {
                        data_in: Some(data),
                        enable: Some(enable),
                        clear,
                        preset,
                        ..
                    } => {
                        // A transparent latch shows its data, an opaque one
                        // what it holds.
                        settled[index] = if self.flag(&bits, element, &shown, enable) {
                            self.flag(&bits, element, &shown, data)
                        } else {
                            raw[index]
                        };
                        (flag(clear), flag(preset))
                    }
                    Sequential::FlipFlop { .. } | Sequential::Latch { .. } => {
                        panic!("only complete flip-flops and latches are simulated")
                    }
                };
                settled[index] = match (clear, preset) {
                    (Some(true), _) => false,
                    (_, Some(true)) => true,
                    _ => settled[index],
                };
            }
            if settled == shown {
                let taken: Vec<bool> = self
                    .elements
                    .iter()
                    .enumerate()
                    .map(|(index, element)| {
                        let Sequential::FlipFlop {
                            next_state: Some(expr),
                            clear,
                            preset,
                            ..
                        } = element.model
                        else {
                            return settled[index];
                        };
                        let flag = |expr: &Option<Expr>| {
                            expr.as_ref()
                                .map(|expr| self.flag(&bits, element, &shown, expr))
                        };
                        match (flag(clear), flag(preset)) {
                            (Some(true), _) => false,
                            (_, Some(true)) => true,
                            _ => self.flag(&bits, element, &shown, expr),
                        }
                    })
                    .collect();
                return Settled {
                    bits,
                    shown: settled,
                    taken,
                    clocked,
                };
            }
            shown = settled;
        }
    }

    /// The value of a control expression of `element`, which every bit it
    /// reads must settle.
    fn flag(
        &self,
        bits: &[Option<bool>],
        element: &Element<'_>,
        shown: &[bool],
        expr: &Expr,
    ) -> bool {
        self.expression(bits, element.instance, shown, expr, 0)
            .expect("every bit a state element reads settles")
    }

    /// The value of every bit of the module under `inputs` with the state
    /// elements showing `shown`: each statement is retried until no further
    /// bit becomes known. The clock port, when the simulator has one, is at
    /// `clock`.
    fn settle(&self, inputs: &Values, clock: Option<bool>, shown: &[bool]) -> Vec<Option<bool>> {
        let mut bits = vec![None; self.module.bit_count() as usize];
        for net in self.module.inputs() {
            if let Some(value) = inputs.get(net.name()) {
                for (bit, value) in net.bits().zip(input_digits(value, net.width())) {
                    bits[bit.index() as usize] = value;
                }
            }
        }
        if let Some((level, (port, _))) = clock.zip(self.clock) {
            for bit in self.module.net(port).expect("the clock port exists").bits() {
                bits[bit.index() as usize] = Some(level);
            }
        }
        // Every round but the last learns a bit, so their number bounds them.
        for _ in 0..=bits.len() {
            let known = bits.iter().flatten().count();
            for connection in self.module.connections() {
                match connection {
                    Connection::Gate {
                        gate,
                        outputs,
                        inputs,
                        ..
                    } => {
                        let mut read = inputs.iter().map(|&input| signal(&bits, input));
                        let value = match gate {
                            Gate::And | Gate::Nand => read.fold(Some(true), and),
                            Gate::Or | Gate::Nor => read.fold(Some(false), or),
                            Gate::Xor | Gate::Xnor => read.fold(Some(false), xor),
                            Gate::Buf | Gate::Not => read.next().unwrap(),
                        };
                        if let Some(bit) = value {
                            let invert =
                                matches!(gate, Gate::Nand | Gate::Nor | Gate::Xnor | Gate::Not);
                            for output in outputs {
                                bits[output.index() as usize] = Some(bit ^ invert);
                            }
                        }
                    }
                    Connection::Assign { assignments } => {
                        for assignment in assignments {
                            if let Some(value) = bit_expr(&bits, &assignment.source) {
                                bits[assignment.target.index() as usize] = Some(value);
                            }
                        }
                    }
                    // The state elements drive their pins below, in
                    // instance order.
                    Connection::Instance { .. } => {}
                    Connection::Positional { .. } => {
                        unreachable!("a fixture connects a cell by name")
                    }
                }
            }
            for (instance, (cell, pins)) in self.instances.iter().enumerate() {
                for connection in *pins {
                    let pin = cell.pin(&connection.pin).expect("a fixture pin exists");
                    let Some(function) = pin.function() else {
                        continue;
                    };
                    let [Signal::Net(target)] = connection.bits[..] else {
                        continue;
                    };
                    if let Some(value) = self.expression(&bits, instance, shown, function, 0) {
                        bits[target.index() as usize] = Some(value);
                    }
                }
            }
            if bits.iter().flatten().count() == known {
                return bits;
            }
        }
        panic!("the module does not settle");
    }

    /// A Liberty expression evaluated with the settled pin and state values.
    fn expression(
        &self,
        bits: &[Option<bool>],
        instance: usize,
        shown: &[bool],
        expr: &Expr,
        depth: usize,
    ) -> Option<bool> {
        let operand = |expr| self.expression(bits, instance, shown, expr, depth);
        match expr {
            Expr::Const(value) => Some(*value),
            Expr::Ref(name) => self.reference(bits, instance, shown, name, depth),
            Expr::Not(a) => operand(a).map(|bit| !bit),
            Expr::And(a, b) => and(operand(a), operand(b)),
            Expr::Or(a, b) => or(operand(a), operand(b)),
            Expr::Xor(a, b) => xor(operand(a), operand(b)),
        }
    }

    /// What a name in an expression of the cell of the instance `instance`
    /// stands for: a state value, the function of another pin, or the bit
    /// tied to an input pin.
    fn reference(
        &self,
        bits: &[Option<bool>],
        instance: usize,
        shown: &[bool],
        name: &str,
        depth: usize,
    ) -> Option<bool> {
        let (cell, pins) = self.instances[instance];
        match cell.resolve(name)? {
            Reference::State(group) => {
                let index = self.first[instance]? + self.position(instance, group);
                Some(shown[index] == (group.symbols()[0] == name))
            }
            Reference::Pin(pin) => match pin.function() {
                Some(function) if depth < cell.pins().count() => {
                    self.expression(bits, instance, shown, function, depth + 1)
                }
                Some(_) => panic!("a pin function reads itself"),
                None => {
                    let connection = pins.iter().find(|connection| connection.pin == name)?;
                    signal(bits, *connection.bits.first()?)
                }
            },
        }
    }

    /// The position of the state group `group` among those of its cell.
    fn position(&self, instance: usize, group: &Sequential) -> usize {
        let first = self.first[instance].expect("an instance with a state symbol has a group");
        self.elements[first..]
            .iter()
            .take_while(|element| element.instance == instance)
            .find(|element| std::ptr::eq(element.model, group))
            .expect("a state symbol resolves to a group of its cell")
            .group
    }
}

fn signal(bits: &[Option<bool>], signal: Signal) -> Option<bool> {
    match signal {
        Signal::Const(value) => Some(value),
        Signal::Net(bit) => bits[bit.index() as usize],
    }
}

fn bit_expr(bits: &[Option<bool>], expr: &BitExpr) -> Option<bool> {
    let operand = |expr| bit_expr(bits, expr);
    match expr {
        BitExpr::Const(value) => Some(*value),
        BitExpr::Net(bit) => bits[bit.index() as usize],
        BitExpr::Not(a) => operand(a).map(|bit| !bit),
        BitExpr::And(a, b) => and(operand(a), operand(b)),
        BitExpr::Or(a, b) => or(operand(a), operand(b)),
        BitExpr::Xor(a, b) => xor(operand(a), operand(b)),
        BitExpr::Mux(select, then, otherwise) => match operand(select) {
            Some(true) => operand(then),
            Some(false) => operand(otherwise),
            None => operand(then).filter(|&then| operand(otherwise) == Some(then)),
        },
    }
}

fn and(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    if a == Some(false) || b == Some(false) {
        Some(false)
    } else {
        Some(a? && b?)
    }
}

fn or(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    if a == Some(true) || b == Some(true) {
        Some(true)
    } else {
        Some(a? || b?)
    }
}

fn xor(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    Some(a? ^ b?)
}

/// The inputs of one side's netlist: a port one netlist has alone is named
/// `gold.x` or `gate.x` in a witness, and that side reads its own under
/// `x`; the other side's is dropped.
#[allow(dead_code)]
pub fn side_inputs(inputs: &Values, side: usize) -> Values {
    let (own, other) = if side == 0 {
        ("gold.", "gate.")
    } else {
        ("gate.", "gold.")
    };
    inputs
        .iter()
        .filter(|(name, _)| !name.starts_with(other))
        .map(|(name, value)| {
            (
                name.strip_prefix(own).unwrap_or(name).to_owned(),
                value.clone(),
            )
        })
        .collect()
}
