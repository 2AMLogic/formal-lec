//! Scratch directories owned by a single integration test.

use std::fmt::Display;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct RunDir(PathBuf);

impl RunDir {
    /// Only a successful, exclusive create gives this test ownership.
    pub(super) fn create(parent: &Path, kind: &str, id: impl Display) -> Self {
        let path = parent.join(format!(
            "formal-lec-harness-{}-{kind}-{}-{id}",
            env!("CARGO_CRATE_NAME"),
            std::process::id()
        ));
        fs::create_dir(&path).unwrap_or_else(|err| panic!("create {}: {err}", path.display()));
        Self(path)
    }

    pub fn dir(&self) -> &Path {
        &self.0
    }
}

/// Each live invocation gets its own process-local run number.
impl Default for RunDir {
    fn default() -> Self {
        static NEXT_RUN: AtomicUsize = AtomicUsize::new(0);
        let run = NEXT_RUN.fetch_add(1, Ordering::Relaxed);
        Self::create(&std::env::temp_dir(), "run", run)
    }
}

impl Drop for RunDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
