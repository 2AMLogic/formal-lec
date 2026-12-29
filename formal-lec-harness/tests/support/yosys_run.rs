//! File-backed Yosys runs for the live oracle tests.

use std::fmt::Display;
use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// The longest one run may take.
const TIMEOUT: Duration = Duration::from_secs(120);

/// Writes the inputs and script in the caller's private directory. Returns
/// the combined log (stdout followed by stderr) after a successful exit.
/// A timeout kills and reaps the child before reporting the failing case.
pub fn run(
    program: &Path,
    dir: &Path,
    inputs: &[(&str, &str)],
    script: &str,
    context: impl Display,
) -> String {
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
    let status = loop {
        if let Some(status) = child
            .try_wait()
            .unwrap_or_else(|err| panic!("{context}: waiting for Yosys: {err}"))
        {
            break status;
        }
        if started.elapsed() >= TIMEOUT {
            child.kill().expect("kill timed-out Yosys");
            child.wait().expect("reap timed-out Yosys");
            panic!(
                "{context}: Yosys timed out after {} seconds",
                TIMEOUT.as_secs()
            );
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let read = |name: &str| {
        fs::read(dir.join(name)).unwrap_or_else(|err| panic!("{context}: {name}: {err}"))
    };
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&read("run.log")),
        String::from_utf8_lossy(&read("run.err"))
    );
    assert!(
        status.success(),
        "{context}: Yosys exited with {status}\n{script}{log}"
    );
    log
}
