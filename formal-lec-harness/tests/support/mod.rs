//! Stand-in executables for the suites that run an external tool as a
//! black-box program.
//!
//! Unix-only: a stand-in is a file with its executable permission bits set,
//! most often a `/bin/sh` script. Each suite declares this module under
//! `#[cfg(unix)]` and adds the stand-ins of its own tools in an
//! `impl StubDir` block of its own. The policy for a live test whose tool
//! is missing is in `live.rs`, which the suites include by path on every
//! platform.

use std::path::{Path, PathBuf};

/// A private directory of stand-in executables, removed with everything in
/// it when dropped.
pub struct StubDir {
    dir: PathBuf,
}

impl StubDir {
    /// A new directory for the test `name`, under the system temporary
    /// directory.
    pub fn new(name: &str) -> StubDir {
        Self::in_dir(&std::env::temp_dir(), name)
    }

    /// A new directory for the test `name`, under `parent`. A relative
    /// `parent` stays relative, in the directory and in every path written
    /// into it.
    ///
    /// The directory is named after the suite, the process and the test.
    /// This module is compiled into each suite, so `CARGO_CRATE_NAME` is the
    /// name of the suite that is running. Suites that run at the same time,
    /// and the tests one suite runs on separate threads, therefore never
    /// share a directory as long as `name` is unique within its suite. A
    /// directory that already exists is a failure and is never reused.
    pub fn in_dir(parent: &Path, name: &str) -> StubDir {
        let dir = parent.join(format!(
            "formal-lec-harness-{}-stub-{}-{name}",
            env!("CARGO_CRATE_NAME"),
            std::process::id()
        ));
        std::fs::create_dir(&dir).expect("stub directory");
        StubDir { dir }
    }

    /// The directory itself.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Writes `contents`, byte for byte, as the executable file `name` and
    /// returns its path. An earlier file of that name is replaced.
    pub fn raw(&self, name: &str, contents: impl AsRef<[u8]>) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let path = self.dir.join(name);
        std::fs::write(&path, contents).expect("stub file");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))
            .expect("executable stub");
        path
    }

    /// Writes a `/bin/sh` script that runs `body` as the executable `name`
    /// and returns its path.
    pub fn shell(&self, name: &str, body: &str) -> PathBuf {
        self.raw(name, format!("#!/bin/sh\n{body}"))
    }
}

impl Drop for StubDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
