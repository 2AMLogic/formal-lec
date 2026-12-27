//! Canned Yosys logs for the stand-in executables of the equivalence
//! suites: the version line under the banner and the table of a SAT model.

/// The version line of a Yosys run, as printed under the banner.
pub const VERSION: &str = "Yosys 0.71 (git sha1 b4c586fd3, Release)";

/// `log` under the start of a Yosys log: a banner rule and the version line.
pub fn under_banner(version: &str, log: &str) -> String {
    format!("\n \\{}/\n {version}\n\n{log}", "-".repeat(76))
}

/// The log of a `sat` run whose model shows `rows`: each a signal and its
/// binary digits, most significant first.
pub fn model_found(rows: &[(&str, &str)]) -> String {
    let mut log = String::from(
        "14. Executing SAT pass (solving SAT problems in the circuit).\n\
         Solving problem with 277 variables and 706 clauses..\n\
         SAT proof finished - model found: FAIL!\n\n",
    );
    log.push_str("  Signal Name             Dec       Hex           Bin\n");
    log.push_str("  --------------- ----------- --------- -------------\n");
    for (signal, digits) in rows {
        let value = u64::from_str_radix(digits, 2).expect("binary digits");
        log.push_str(&format!(
            "  \\{signal:<14} {value:>11} {value:>9x} {digits:>13}\n"
        ));
    }
    log.push_str("\nEnd of script. Logfile hash: 9f8e7d, time: 0.01s\n");
    log
}
