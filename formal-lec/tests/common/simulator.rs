//! A cycle simulator that shares nothing with the checker: it reads the
//! parsed netlist and the library directly, settles each cycle statement by
//! statement, applies the asynchronous controls to the values the registers
//! show, and moves the registers at the edge. The value a register starts
//! from when the reset sets it is found by trying every input and every
//! initial state.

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
    /// What each register holds before the controls of the cycle apply.
    raw: Vec<bool>,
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

    /// The same simulator at cycle 0: each register holds the value
    /// `initial` gives it or, failing that, the value the reset gives it.
    pub fn started(mut self, initial: &Values, reset: Option<(&str, bool)>) -> Self {
        for (index, element) in self.elements.iter().enumerate() {
            self.raw[index] = match initial.get(&element.name) {
                Some(value) => digits(value, 1)[0],
                None => reset
                    .and_then(|reset| self.reset_value(index, reset))
                    .unwrap_or_else(|| {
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

    /// The value the reset gives the register `index` when every input and
    /// every initial state shows the same one in the first cycle, and `None`
    /// when the reset does not set it.
    pub fn reset_value(&self, index: usize, reset: (&str, bool)) -> Option<bool> {
        let ports: Vec<(&str, usize)> = self
            .module
            .inputs()
            .map(|net| (net.name(), net.width()))
            .collect();
        let bits: usize = ports.iter().map(|(_, width)| width).sum();
        let mut shown = None;
        for assignment in 0..1usize << bits {
            let mut inputs = Values::new();
            let mut offset = 0;
            for (name, width) in &ports {
                let value: Vec<bool> = (0..*width)
                    .map(|bit| {
                        if *name == reset.0 {
                            reset.1
                        } else {
                            assignment >> (offset + *width - 1 - bit) & 1 == 1
                        }
                    })
                    .collect();
                inputs.insert((*name).to_owned(), sized(&value));
                offset += width;
            }
            for state in 0..1usize << self.elements.len() {
                let mut simulator = self.clone();
                simulator.raw = (0..self.elements.len())
                    .map(|bit| state >> bit & 1 == 1)
                    .collect();
                let (shown_now, _, _) = simulator.cycle(&inputs);
                match shown {
                    None => shown = Some(shown_now[index]),
                    Some(value) if value == shown_now[index] => {}
                    Some(_) => return None,
                }
            }
        }
        shown
    }

    /// One cycle under `inputs`: the values the registers show, the outputs,
    /// and the values the registers take at the edge. Nothing moves.
    fn cycle(&self, inputs: &Values) -> (Vec<bool>, Values, Vec<bool>) {
        let mut shown = self.raw.clone();
        let (bits, controls) = loop {
            let bits = self.settle(inputs, &shown);
            let controls: Vec<(Option<bool>, Option<bool>)> = self
                .elements
                .iter()
                .map(|element| {
                    let flag = |expr: Option<&Expr>| {
                        expr.map(|expr| self.flag(&bits, element, &shown, expr))
                    };
                    (flag(element.model.clear()), flag(element.model.preset()))
                })
                .collect();
            let settled: Vec<bool> = self
                .raw
                .iter()
                .zip(&controls)
                .map(|(held, (clear, preset))| match (clear, preset) {
                    (Some(true), _) => false,
                    (_, Some(true)) => true,
                    _ => *held,
                })
                .collect();
            if settled == shown {
                break (bits, controls);
            }
            shown = settled;
        };
        let outputs = self
            .module
            .outputs()
            .map(|net| {
                let word: Vec<bool> = net
                    .bits()
                    .map(|bit| bits[bit.index() as usize].expect("every output settles"))
                    .collect();
                (net.name().to_owned(), sized(&word))
            })
            .collect();
        let taken = self
            .elements
            .iter()
            .zip(&controls)
            .map(|(element, (clear, preset))| match (clear, preset) {
                (Some(true), _) => false,
                (_, Some(true)) => true,
                _ => self.flag(&bits, element, &shown, next_state(element.model)),
            })
            .collect();
        (shown, outputs, taken)
    }

    /// The names of the registers, in the order [`Simulator::reset_value`]
    /// numbers them.
    #[allow(dead_code)]
    pub fn registers(&self) -> Vec<String> {
        self.elements
            .iter()
            .map(|element| element.name.clone())
            .collect()
    }

    /// What the registers hold at the start of the cycle.
    #[allow(dead_code)]
    pub fn state(&self) -> Vec<bool> {
        self.raw.clone()
    }

    /// The value the registers show in the cycle under `inputs`, in the
    /// order [`Simulator::registers`] names them, with the asynchronous
    /// controls applied. Nothing moves.
    #[allow(dead_code)]
    pub fn shows(&self, inputs: &Values) -> Vec<bool> {
        self.cycle(inputs).0
    }

    /// The value of the bit `index` of `net`, a scalar when `None`, in the
    /// cycle under `inputs`, or `None` if the bit remains unknown. Nothing moves.
    #[allow(dead_code)]
    pub fn net_value(&self, inputs: &Values, net: &str, index: Option<i32>) -> Option<bool> {
        self.net_values(inputs, &[(net, index)])[0]
    }

    /// The value of the bit `index` of `net`, a scalar when `None`, in the
    /// cycle under `inputs`. Nothing moves.
    #[allow(dead_code)]
    pub fn net(&self, inputs: &Values, net: &str, index: Option<i32>) -> bool {
        self.net_value(inputs, net, index).expect("the net settles")
    }

    /// Reads several bits in one cycle, settling the cycle once.
    #[allow(dead_code)]
    fn net_values(&self, inputs: &Values, wanted: &[(&str, Option<i32>)]) -> Vec<Option<bool>> {
        let bits = self.settle(inputs, &self.shows(inputs));
        wanted
            .iter()
            .map(|&(net, index)| {
                let net = self.module.net(net).expect("the net exists");
                let bit = match index {
                    Some(index) => net.bit(index).expect("the bit is in range"),
                    None => net.bits().next().expect("a net has a bit"),
                };
                bits[bit.index() as usize]
            })
            .collect()
    }

    /// Reads the values of `wanted` in order, with every bit required to settle.
    #[allow(dead_code)]
    pub fn bits(&self, inputs: &Values, wanted: &[(&str, Option<i32>)]) -> Vec<bool> {
        self.net_values(inputs, wanted)
            .into_iter()
            .map(|value| value.expect("the net settles"))
            .collect()
    }

    /// Moves the registers through one cycle under `inputs` and returns the
    /// outputs of that cycle.
    pub fn step(&mut self, inputs: &Values) -> Values {
        let (_, outputs, taken) = self.cycle(inputs);
        self.raw = taken;
        outputs
    }

    /// The value of a control or next-state expression of `element`, which
    /// every bit it reads must settle.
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

    /// The value of every bit of the module under `inputs` with the
    /// registers showing `shown`: each statement is retried until no further
    /// bit becomes known.
    fn settle(&self, inputs: &Values, shown: &[bool]) -> Vec<Option<bool>> {
        let mut bits = vec![None; self.module.bit_count() as usize];
        for net in self.module.inputs() {
            if let Some(value) = inputs.get(net.name()) {
                for (bit, value) in net.bits().zip(input_digits(value, net.width())) {
                    bits[bit.index() as usize] = value;
                }
            }
        }
        // An acyclic module settles in as many rounds as it has statements.
        for _ in 0..=self.module.connections().len() + self.elements.len() {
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
                    Connection::Instance { .. } => {}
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

/// The `next_state` of a flip-flop model.
fn next_state(model: &Sequential) -> &Expr {
    let Sequential::FlipFlop {
        next_state: Some(expr),
        ..
    } = model
    else {
        panic!("only flip-flops are simulated");
    };
    expr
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
