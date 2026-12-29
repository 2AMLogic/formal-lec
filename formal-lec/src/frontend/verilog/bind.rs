//! File-scope module and instance binds (IEEE Std 1800-2017, 23.11).
//! The target supplies the scope of each actual port expression. Keeping
//! those expressions until expansion permits forward and cross-file binds.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Target {
    Name(String),
    Paths {
        module: Option<String>,
        paths: Vec<Vec<String>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bind {
    target: Target,
    pub(super) checker: String,
    name: String,
    pub(super) line: usize,
    // A missing entry is eligible for .*, an explicit empty one is open.
    actuals: BTreeMap<String, String>,
    wildcard: bool,
}

impl Parser<'_> {
    fn bind_path(&mut self) -> Result<Vec<String>, VerilogError> {
        let mut path = vec![self.identifier("expected a bind target name")?.to_owned()];
        while self.eat(".")? {
            path.push(
                self.identifier("expected an instance name after `.`")?
                    .to_owned(),
            );
        }
        Ok(path)
    }

    /// Leaves the semicolon current, since a properties file can follow it
    /// with tokens outside the structural Verilog grammar.
    pub(super) fn bind(&mut self) -> Result<Bind, VerilogError> {
        let line = self.advance()?.line;
        let mut path = self.bind_path()?;
        let target = if self.eat(":")? {
            if path.len() != 1 {
                return Err(self.error("expected a module name before `:` in bind"));
            }
            let mut paths = vec![self.bind_path()?];
            while self.eat(",")? {
                paths.push(self.bind_path()?);
            }
            Target::Paths {
                module: path.pop(),
                paths,
            }
        } else if path.len() == 1 {
            Target::Name(path.pop().unwrap())
        } else {
            Target::Paths {
                module: None,
                paths: vec![path],
            }
        };
        let checker = self.identifier("expected the module to bind")?.to_owned();
        self.instance_parameters()?;
        let name = self
            .identifier("expected the bound instance name")?
            .to_owned();
        let mut actuals = BTreeMap::new();
        let mut wildcard = false;
        self.expect("(")?;
        if !self.at(")") {
            loop {
                self.expect(".")?;
                if self.eat("*")? {
                    if mem::replace(&mut wildcard, true) {
                        return Err(self.error("the bind has two wildcard connections"));
                    }
                } else {
                    let pin = self.identifier("expected a checker port name")?.to_owned();
                    self.expect("(")?;
                    let start = self.token.start;
                    let mut depth = 0usize;
                    while depth > 0 || !self.at(")") {
                        if self.at(";") || self.token.kind == TokenKind::Eof {
                            return Err(self.error("unterminated bind port expression"));
                        }
                        if self.at("(") {
                            depth += 1;
                        }
                        if self.at(")") {
                            depth -= 1;
                        }
                        self.advance()?;
                    }
                    let end = self.expect(")")?.start;
                    let expr = self.lexer.text[start..end].to_owned();
                    if actuals.insert(pin.clone(), expr).is_some() {
                        return Err(self.error(format!("checker port `{pin}` is connected twice")));
                    }
                }
                if !self.eat(",")? {
                    break;
                }
            }
        }
        self.expect(")")?;
        if !self.at(";") {
            return Err(self.error("expected `;` after bind"));
        }
        Ok(Bind {
            target,
            checker,
            name,
            line,
            actuals,
            wildcard,
        })
    }
}

/// One directive at the start of a properties-file token, and the number
/// of bytes it occupies including its semicolon.
pub(crate) fn read_bind(text: &str, line: usize) -> Result<(Bind, usize), VerilogError> {
    let mut parser = Parser::new(text)?;
    parser.token.line = line;
    parser.lexer.line = line;
    let bind = parser.bind()?;
    Ok((bind, parser.lexer.pos))
}

impl Bind {
    /// The actual expression for a checker port, in target-module bit IDs.
    /// An explicit open pin overrides the wildcard.
    fn actual(&self, target: &Module, port: &Net) -> Result<Option<Expr>, VerilogError> {
        let name = port.name();
        match self.actuals.get(name) {
            Some(source) if source.is_empty() => Ok(None),
            Some(source) => {
                let mut parser = Parser::new(source)?;
                let expr = parser.conditional(target)?;
                if parser.token.kind != TokenKind::Eof {
                    return Err(parser.error("unexpected token in bind port expression"));
                }
                Ok(Some(expr))
            }
            None if self.wildcard => {
                let net = target
                    .net(name)
                    .ok_or_else(|| error(self.line, "wildcard has no matching target net"))?;
                Ok(Some(Expr::nets(net.first..net.first + net.width() as u32)))
            }
            None => Ok(None),
        }
    }
}

type OrderedBind<'a> = (usize, &'a Bind);

/// A module entry is reused for every instance. A path entry must match
/// exactly once under the selected top. Path components stay separate so
/// an escaped name containing a dot cannot match two nested instances.
#[derive(Default)]
pub(super) struct BindPlan<'a> {
    modules: BTreeMap<&'a str, Vec<OrderedBind<'a>>>,
    paths: BTreeMap<Vec<&'a str>, Vec<OrderedBind<'a>>>,
}

impl<'a> BindPlan<'a> {
    pub(super) fn new(design: &'a Design, top: &Module) -> Self {
        let mut plan = Self::default();
        for (index, bind) in design.binds.iter().enumerate() {
            let entry = (index, bind);
            match &bind.target {
                Target::Name(name) if design.module(name).is_some() => {
                    plan.modules.entry(name).or_default().push(entry);
                }
                Target::Name(name) => {
                    plan.paths
                        .entry(vec![name.as_str()])
                        .or_default()
                        .push(entry);
                }
                Target::Paths { paths, .. } => {
                    for path in paths {
                        let path = if path[0] == top.name() {
                            &path[1..]
                        } else {
                            &path[..]
                        };
                        let components = path.iter().map(String::as_str).collect();
                        plan.paths.entry(components).or_default().push(entry);
                    }
                }
            }
        }
        plan
    }
}

impl Flattener<'_> {
    pub(super) fn finish_binds(&mut self) {
        if self.errors.is_empty() {
            for (path, binds) in mem::take(&mut self.bind_plan.paths) {
                self.error(
                    FlattenErrorKind::BindTarget,
                    path.join("."),
                    format!(
                        "line {}: bind target does not exist under the selected top",
                        binds[0].1.line
                    ),
                );
            }
        }
    }

    pub(super) fn expand_binds(&mut self, target: &Module, path: &str, map: &[Signal]) {
        let specific = self.bind_plan.paths.remove(self.instance_path.as_slice());
        let all = self.bind_plan.modules.get(target.name());
        if all.is_none() && specific.is_none() {
            return;
        }
        let mut binds = specific.unwrap_or_default();
        if let Some(all) = all {
            binds.extend_from_slice(all);
            binds.sort_by_key(|&(index, _)| index);
        }
        for (_, bind) in binds {
            if self.exhausted {
                break;
            }
            if let Target::Paths {
                module: Some(expected),
                ..
            } = &bind.target
            {
                if target.name() != expected {
                    self.error(
                        FlattenErrorKind::BindTarget,
                        path,
                        format!(
                            "line {}: expected module `{expected}`, found `{}`",
                            bind.line,
                            target.name()
                        ),
                    );
                    continue;
                }
            }
            let full = under(path, &bind.name);
            if !self.charge(&full, 1) {
                break;
            }
            // Gate names and connected ports may have no flattened net.
            if target.net(&bind.name).is_some() || target.connections().iter().any(|c| {
                matches!(c, Connection::Gate { name: Some(name), .. } if name == &bind.name)
            }) {
                self.error(FlattenErrorKind::Ambiguous, full, format!("line {}: bound instance name is already in use", bind.line));
                continue;
            }
            self.instance(
                path,
                map,
                &bind.name,
                &bind.checker,
                Pins::Bound(bind, target),
            );
        }
    }

    pub(super) fn bound_ports(
        &mut self,
        checker: &Module,
        instance: &str,
        map: &[Signal],
        bind: &Bind,
        target: &Module,
    ) -> Vec<Option<Vec<Signal>>> {
        let cost = bind.actuals.values().map(|text| 1 + text.len()).sum();
        if !self.charge(instance, cost) {
            return Vec::new();
        }
        for pin in bind.actuals.keys() {
            if checker.net(pin).is_none_or(|port| port.direction.is_none()) {
                self.error(
                    FlattenErrorKind::UnknownPort,
                    instance,
                    format!(
                        "line {}: module `{}` has no port `{pin}`",
                        bind.line,
                        checker.name()
                    ),
                );
            }
        }
        checker
            .ports()
            .map(|port| {
                if self.exhausted {
                    return None;
                }
                let expr = match bind.actual(target, port) {
                    Ok(expr) => expr?,
                    Err(err) => {
                        self.error(
                            FlattenErrorKind::BindConnection,
                            instance,
                            format!(
                                "line {}: port `{}`: {}",
                                bind.line,
                                port.name(),
                                err.message
                            ),
                        );
                        return None;
                    }
                };
                if port.direction() == Some(Direction::Output) {
                    self.error(
                        FlattenErrorKind::BindConnection,
                        instance,
                        format!(
                            "line {}: bound output port `{}` may not drive the target",
                            bind.line,
                            port.name()
                        ),
                    );
                    return None;
                }
                if expr.width != port.width() {
                    self.error(
                        FlattenErrorKind::Width,
                        instance,
                        format!(
                            "line {}: port `{}` is {} bits wide and its connection holds {}",
                            bind.line,
                            port.name(),
                            port.width(),
                            expr.width
                        ),
                    );
                    return None;
                }
                self.bind_input(instance, port, expr, map)
            })
            .collect()
    }

    /// Alias simple actuals directly (in particular, a sampling clock).
    /// A computed actual drives the checker's local input through a normal
    /// continuous assignment, visible to lowering and witness replay.
    fn bind_input(
        &mut self,
        instance: &str,
        port: &Net,
        expr: Expr,
        map: &[Signal],
    ) -> Option<Vec<Signal>> {
        let cost = expr.terms.saturating_mul(expr.width as u64);
        if !self.charge(instance, usize::try_from(cost).unwrap_or(usize::MAX)) {
            return None;
        }
        let sources: Vec<_> = (0..expr.width)
            .rev()
            .map(|i| self.expr(&expr.bit(i), map))
            .collect();
        if let Some(bits) = sources
            .iter()
            .map(|source| match source {
                BitExpr::Const(bit) => Some(Signal::Const(*bit)),
                BitExpr::Net(bit) => Some(Signal::Net(*bit)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
        {
            return Some(bits);
        }
        let width = port.width() as u32;
        if u64::from(self.bits) + u64::from(width) > u64::from(self.limits.bits) {
            self.exhaust(
                instance,
                format!(
                    "bind expression exceeds the limit of {} flattened bits",
                    self.limits.bits
                ),
            );
            return None;
        }
        let net = Net {
            name: under(instance, port.name()),
            first: self.bits,
            range: port.range,
            direction: None,
        };
        self.bits += width;
        self.connections.push(Connection::Assign {
            assignments: net
                .bits()
                .zip(sources)
                .map(|(target, source)| Assignment { target, source })
                .collect(),
        });
        let bits = net.bits().map(Signal::Net).collect();
        self.nets.push(net);
        Some(bits)
    }
}
