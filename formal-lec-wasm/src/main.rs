use std::io::{self, Read, Write};

fn main() {
    let mut input = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut input) {
        let _ = writeln!(io::stderr(), "failed to read stdin: {err}");
        std::process::exit(1);
    }
    let output = formal_lec_wasm::solve_json(&input);
    if let Err(err) = io::stdout().write_all(output.as_bytes()) {
        let _ = writeln!(io::stderr(), "failed to write stdout: {err}");
        std::process::exit(1);
    }
}
