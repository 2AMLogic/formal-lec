//! One run of Yosys on a script, for a live oracle test.
//!
//! `tests/sequence_oracle.rs` and `tests/induction_oracle.rs` include this
//! module by path, `#[path = "support/yosys_run.rs"] mod yosys_run;`. Each
//! call to [`run`] has a directory of its own, removed when it returns.

use std::fmt::Display;
use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[path = "run_dir.rs"]
mod run_dir;

use run_dir::RunDir;

/// The longest one run may take.
const TIMEOUT: Duration = Duration::from_secs(120);

/// Runs `program` on `script` in a new private directory that also holds
/// `inputs`, and returns the log of the run: its standard output, then its
/// standard error, read once the process has exited, whatever its status.
/// A run that has not exited after 120 seconds panics with `context`, the
/// case being run.
pub fn run(program: &Path, inputs: &[(&str, &str)], script: &str, context: impl Display) -> String {
    let run = RunDir::default();
    let dir = run.dir();
    for (name, contents) in inputs {
        fs::write(dir.join(name), contents).expect("run file");
    }
    fs::write(dir.join("run.ys"), script).expect("run file");
    let log = File::create(dir.join("run.log")).expect("log file");
    let errors = File::create(dir.join("run.err")).expect("log file");
    let mut command = Command::new(program);
    command
        .arg("-s")
        .arg("run.ys")
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::from(log))
        .stderr(Stdio::from(errors));
    let mut child = command.spawn().expect("yosys starts");
    let started = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if started.elapsed() < TIMEOUT => {
                std::thread::sleep(Duration::from_millis(10))
            }
            status => panic!("{context}: {status:?}"),
        }
    }
    let read = |name: &str| fs::read_to_string(dir.join(name)).unwrap_or_default();
    format!("{}{}", read("run.log"), read("run.err"))
}
