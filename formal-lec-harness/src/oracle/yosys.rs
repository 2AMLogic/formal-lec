//! Yosys script generation and log reading.
//!
//! The scripts use the documented equivalence-checking passes: `equiv_make`,
//! `equiv_simple`, `equiv_induct` and `equiv_status` compare the two designs,
//! and `equiv_miter` turns the output comparisons into a trigger that `sat`
//! searches for a concrete input assignment. The readers accept only the
//! summary lines those passes print; anything else is left unparsed, so an
//! unrecognized log can never be mistaken for a proof.

use std::collections::BTreeMap;
use std::fmt;

/// The `$equiv` cell counts printed by `equiv_status`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofStatus {
    pub total: usize,
    pub proven: usize,
    pub unproven: usize,
}

/// The result of the `sat` witness search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatOutcome {
    /// A model was found: the shown signals with their binary digits.
    Model(BTreeMap<String, String>),
    /// The proof held: no input assignment raises the trigger.
    NoModel,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptError {
    NotAnIdentifier { module: String },
}

impl fmt::Display for ScriptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScriptError::NotAnIdentifier { module } => {
                write!(f, "`{module}` is not a plain Verilog identifier")
            }
        }
    }
}

impl std::error::Error for ScriptError {}

/// The script that proves or refutes the equivalence of the two modules.
pub fn prove_script(gold: &str, gate: &str, induction_steps: u32) -> Result<String, ScriptError> {
    let mut script = comparison_prelude(gold, gate)?;
    script.push_str("equiv_simple\n");
    script.push_str(&format!("equiv_induct -seq {induction_steps}\n"));
    script.push_str("equiv_status\n");
    Ok(script)
}

/// The script that searches for a concrete input assignment on which an
/// output of the two modules differs.
pub fn witness_script(gold: &str, gate: &str) -> Result<String, ScriptError> {
    let mut script = comparison_prelude(gold, gate)?;
    script.push_str(
        "select -clear\n\
         select o:* %ci1 t:$equiv %i\n\
         equiv_miter -trigger miter\n\
         hierarchy -top miter\n\
         sat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n",
    );
    Ok(script)
}

fn comparison_prelude(gold: &str, gate: &str) -> Result<String, ScriptError> {
    for module in [gold, gate] {
        plain_identifier(module)?;
    }
    Ok(format!(
        "read_verilog gate.v\n\
         hierarchy -top {gate}\n\
         flatten\n\
         design -stash dut\n\
         read_verilog gold.v\n\
         hierarchy -top {gold}\n\
         flatten\n\
         design -stash ref\n\
         design -copy-from ref -as ref {gold}\n\
         design -copy-from dut -as dut {gate}\n\
         equiv_make ref dut equiv\n\
         hierarchy -top equiv\n"
    ))
}

/// Reject anything but a plain Verilog identifier, which is safe to place on
/// a script line.
pub(super) fn plain_identifier(module: &str) -> Result<(), ScriptError> {
    let mut chars = module.chars();
    let head_ok = matches!(chars.next(), Some('$' | '_' | 'a'..='z' | 'A'..='Z'));
    if !head_ok || !chars.all(|ch| matches!(ch, '$' | '_' | 'a'..='z' | 'A'..='Z' | '0'..='9')) {
        return Err(ScriptError::NotAnIdentifier {
            module: module.to_string(),
        });
    }
    Ok(())
}

/// Read the last `equiv_status` summary in `log`.
///
/// Both published wordings of the counts are recognized: the current one,
/// `Of those cells N are proven and M are unproven.`, and the earlier one that
/// splits the unproven cells into those proven not equivalent and those that
/// remain unproven.
pub fn parse_proof_status(log: &str) -> Option<ProofStatus> {
    let start = log.rfind("Executing EQUIV_STATUS pass")?;
    let mut lines = log[start..].lines().skip(1);
    let mut header = lines.next()?.strip_prefix("Found ")?.split_whitespace();
    let total: usize = header.next()?.parse().ok()?;
    if (header.next(), header.next(), header.next()) != (Some("$equiv"), Some("cells"), Some("in"))
    {
        return None;
    }
    let mut counts = lines
        .next()?
        .trim()
        .strip_prefix("Of those cells ")?
        .split_whitespace();
    let proven: usize = counts.next()?.parse().ok()?;
    if (counts.next(), counts.next()) != (Some("are"), Some("proven")) {
        return None;
    }
    let unproven = match counts.next() {
        Some("and") => {
            let unproven: usize = counts.next()?.parse().ok()?;
            if (counts.next(), counts.next()) != (Some("are"), Some("unproven.")) {
                return None;
            }
            unproven
        }
        Some("to") => {
            if counts.next()? != "be" || counts.next()? != "equivalent." {
                return None;
            }
            let not_equivalent =
                parse_legacy_count(lines.next()?, "are proven to be not equivalent.")?;
            let remaining = parse_legacy_count(lines.next()?, "remain unproven.")?;
            not_equivalent + remaining
        }
        _ => return None,
    };
    let status = ProofStatus {
        total,
        proven,
        unproven,
    };
    (status.proven.checked_add(status.unproven) == Some(total)).then_some(status)
}

fn parse_legacy_count(line: &str, suffix: &str) -> Option<usize> {
    let line = line.trim().strip_prefix("Of those cells ")?;
    let (count, rest) = line.split_once(' ')?;
    (rest == suffix).then(|| count.parse().ok()).flatten()
}

/// Read the last `sat` result in `log` together with its shown signals.
pub fn parse_sat_model(log: &str) -> Option<SatOutcome> {
    let tail = &log[log.rfind("Executing SAT pass")?..];
    let (table_start, result) = tail
        .split_inclusive('\n')
        .scan(0usize, |offset, line| {
            let start = *offset;
            *offset += line.len();
            Some((start, line.trim_end_matches(['\r', '\n'])))
        })
        .find(|(_, line)| line.starts_with("SAT proof finished - "))?;
    if result.contains("no model found") {
        return Some(SatOutcome::NoModel);
    }
    if !result.contains("model found") {
        return None;
    }
    let mut lines = tail[table_start + result.len()..]
        .lines()
        .skip_while(|line| !line.contains("Signal Name"));
    lines.next()?;
    if !lines.next()?.contains('-') {
        return None;
    }
    let mut signals = BTreeMap::new();
    for line in lines.take_while(|line| !line.trim().is_empty()) {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() < 4 {
            return None;
        }
        signals.insert(
            tokens[0].trim_start_matches('\\').to_string(),
            tokens[tokens.len() - 1].to_string(),
        );
    }
    (!signals.is_empty()).then_some(SatOutcome::Model(signals))
}

#[cfg(test)]
mod tests {
    use super::*;

    const CURRENT: &str = "\
7. Executing EQUIV_STATUS pass.
Found 5 $equiv cells in equiv:
  Of those cells 4 are proven and 1 are unproven.
  Unproven $equiv $auto$equiv_make.cc:258:find_same_wires$15: \\cout_gold \\cout_gate
Found a total of 1 unproven $equiv cells.
";

    const LEGACY: &str = "\
7. Executing EQUIV_STATUS pass.
Found 10 $equiv cells in equiv:
  Of those cells 9 are proven to be equivalent.
  Of those cells 0 are proven to be not equivalent.
  Of those cells 1 remain unproven.
  Unproven $equiv $auto$equiv_make.cc:258:find_same_wires$15: \\y_gold \\y_gate
Found a total of 1 unproven $equiv cells.
";

    #[test]
    fn the_status_counts_are_read_from_the_last_equiv_status_block() {
        let proven = CURRENT.replace(
            "4 are proven and 1 are unproven",
            "5 are proven and 0 are unproven",
        );
        assert_eq!(
            parse_proof_status(&proven),
            Some(ProofStatus {
                total: 5,
                proven: 5,
                unproven: 0
            })
        );
        assert_eq!(
            parse_proof_status(CURRENT),
            Some(ProofStatus {
                total: 5,
                proven: 4,
                unproven: 1
            })
        );
        assert_eq!(
            parse_proof_status(LEGACY),
            Some(ProofStatus {
                total: 10,
                proven: 9,
                unproven: 1
            })
        );
        let refuted = LEGACY
            .replace(
                "0 are proven to be not equivalent",
                "1 are proven to be not equivalent",
            )
            .replace("Found 10 $equiv", "Found 11 $equiv");
        assert_eq!(
            parse_proof_status(&refuted),
            Some(ProofStatus {
                total: 11,
                proven: 9,
                unproven: 2
            })
        );
        assert_eq!(
            parse_proof_status(&LEGACY.replace("Found 10 $equiv", "Found 9 $equiv")),
            None
        );
        assert_eq!(
            parse_proof_status(&format!("{CURRENT}noise{LEGACY}")),
            parse_proof_status(LEGACY)
        );
        assert_eq!(
            parse_proof_status(&format!("{LEGACY}{CURRENT}")),
            parse_proof_status(CURRENT)
        );
    }

    #[test]
    fn an_unrecognized_status_is_not_a_proof() {
        assert_eq!(parse_proof_status(""), None);
        assert_eq!(parse_proof_status("Found 5 $equiv cells in equiv:\n  Of those cells 4 are proven and 1 are unproven.\n"), None);
        for broken in [
            "Executing EQUIV_STATUS pass.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n  Of those cells 3 are proven and 1 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 $equiv cells in equiv:\n  Of those cells 5 are proven and 0 are unproven\n",
            "Executing EQUIV_STATUS pass.\nFound five $equiv cells in equiv:\n  Of those cells 5 are proven and 0 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 5 cells in equiv:\n  Of those cells 5 are proven and 0 are unproven.\n",
            "Executing EQUIV_STATUS pass.\nFound 10 $equiv cells in equiv:\n  Of those cells 9 are proven to be equivalent.\n  Of those cells 0 remain unproven.\n",
        ] {
            assert_eq!(parse_proof_status(broken), None, "{broken}");
        }
    }

    #[test]
    fn the_sat_table_is_read_into_named_binary_digits() {
        const LOG: &str = "\
13. Executing SAT pass (solving SAT problems in the circuit).
Solving problem with 1133 variables and 2932 clauses..
SAT proof finished - model found: FAIL!

  Signal Name             Dec       Hex           Bin
  --------------- ----------- --------- -------------
  \\data                     2         2      00000010
  \\out                      0         0             0
  \\sel                      0         0           000
  \\trigger                  1         1             1

End of script. Logfile hash: 96c9b7be88, time: 0.01s, user: 0.01s, system: 0.00s
";
        let mut expected = BTreeMap::new();
        expected.insert("data".to_string(), "00000010".to_string());
        expected.insert("out".to_string(), "0".to_string());
        expected.insert("sel".to_string(), "000".to_string());
        expected.insert("trigger".to_string(), "1".to_string());
        assert_eq!(parse_sat_model(LOG), Some(SatOutcome::Model(expected)));
        assert_eq!(
            parse_sat_model("14. Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 4 variables.\nSAT proof finished - no model found: SUCCESS!\n"),
            Some(SatOutcome::NoModel)
        );
        assert_eq!(parse_sat_model(""), None);
        assert_eq!(parse_sat_model("Executing SAT pass (solving SAT problems in the circuit).\nSolving problem with 4 variables.\nSAT proof finished - time limit reached\n"), None);
        assert_eq!(parse_sat_model("Executing SAT pass (solving SAT problems in the circuit).\nSAT proof finished - model found: FAIL!\n\n  Signal Name             Dec       Hex           Bin\n\n"), None);
        assert_eq!(parse_sat_model(&format!("{LOG}13. Executing SAT pass (solving SAT problems in the circuit).\nSAT proof finished - no model found: SUCCESS!\n")), Some(SatOutcome::NoModel));
    }

    #[test]
    fn scripts_name_both_modules_once_and_reject_anything_else() {
        let prove = prove_script("mux4_tree", "mux4_decoder", 4).unwrap();
        assert_eq!(
            prove,
            "read_verilog gate.v\n\
             hierarchy -top mux4_decoder\n\
             flatten\n\
             design -stash dut\n\
             read_verilog gold.v\n\
             hierarchy -top mux4_tree\n\
             flatten\n\
             design -stash ref\n\
             design -copy-from ref -as ref mux4_tree\n\
             design -copy-from dut -as dut mux4_decoder\n\
             equiv_make ref dut equiv\n\
             hierarchy -top equiv\n\
             equiv_simple\n\
             equiv_induct -seq 4\n\
             equiv_status\n"
        );
        let witness = witness_script("mux4_tree", "mux4_decoder").unwrap();
        assert!(witness.starts_with(
            &prove[..prove.len() - "equiv_simple\nequiv_induct -seq 4\nequiv_status\n".len()]
        ));
        assert!(witness.ends_with("equiv_miter -trigger miter\nhierarchy -top miter\nsat -set-def-inputs -show-inputs -show-outputs -prove trigger 0 miter\n"));
        assert_eq!(
            witness
                .lines()
                .filter(|line| line.contains("mux4_tree"))
                .count(),
            2
        );
        assert_eq!(
            witness
                .lines()
                .filter(|line| line.contains("mux4_decoder"))
                .count(),
            2
        );
        for odd in ["top; equiv_make", "a b", "", "9bit", "x\nread_verilog"] {
            assert_eq!(
                prove_script(odd, "gate", 4),
                Err(ScriptError::NotAnIdentifier {
                    module: odd.to_string()
                })
            );
            assert_eq!(
                witness_script("gold", odd),
                Err(ScriptError::NotAnIdentifier {
                    module: odd.to_string()
                })
            );
        }
        assert!(prove_script("$_u1", "$_u2", 1).is_ok());
    }
}
