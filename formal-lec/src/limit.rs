//! Limits on the work of one check.
//!
//! A [`Budget`] holds the conflicts one run may resolve. Every solver of the
//! run draws on it, so that the limit covers the whole run, and the solver is
//! deterministic, so that equal inputs stop at the same place. A query the
//! budget stops has no answer: [`crate::sat::Solver::solve_limited`] returns
//! `None`, never `Unsat`, and every check turns that into an `unknown`.
//!
//! A limit on time is the caller's: it cannot be kept from inside lowering,
//! simulation or proof checking. A check given a budget leaves in it the
//! report it would give if it were stopped now ([`Budget::latest`]), and the
//! command-line program prints that report when its time is up.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use serde::{Deserialize, Serialize};

use crate::{lec, seq, sva::bounded};

/// Which limit stopped a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Limit {
    /// The conflicts of the run's solvers, the limit of a [`Budget`].
    Conflicts,
    /// The wall-clock time of the run.
    Timeout,
}

/// What a run was doing when it stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    /// Reading the files.
    Read,
    /// Lowering the netlists, with the queries that settle their controls.
    Build,
    /// Merging equal nodes before the endpoints are queried.
    Sweep,
    /// Querying the endpoints.
    Solve,
    /// Searching the cycles of a bounded check.
    Search,
    /// The base case of an induction.
    Base,
    /// The induction step.
    Step,
    /// Naming the registers a failed induction proved no equality for.
    Unproved,
    /// Solving again for a certificate, and checking it.
    Certificate,
}

/// The report of a run as it would be if it were stopped now.
#[derive(Clone)]
pub enum Snapshot {
    /// Of a combinational comparison.
    Comb(lec::Report),
    /// Of a bounded sequential comparison.
    Seq(seq::Report),
    /// Of a proof by induction.
    Induction(seq::induction::Report),
    /// Of a property check, with the vacuous passes judged so far.
    Sva(bounded::Report, bounded::Vacuity),
}

/// The work one run may do. Clones share it.
#[derive(Clone, Default)]
pub struct Budget(Arc<Inner>);

#[derive(Default)]
struct Inner {
    max_conflicts: Option<u64>,
    conflicts: AtomicU64,
    exhausted: AtomicBool,
    stopped: AtomicU64,
    latest: Mutex<Option<Snapshot>>,
}

impl std::fmt::Debug for Budget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Budget")
            .field("max_conflicts", &self.0.max_conflicts)
            .field("conflicts", &self.conflicts())
            .field("exhausted", &self.exhausted())
            .finish()
    }
}

impl Budget {
    /// A budget of `max_conflicts` conflicts, or with `None` of any number.
    pub fn new(max_conflicts: Option<u64>) -> Self {
        Self(Arc::new(Inner {
            max_conflicts,
            ..Inner::default()
        }))
    }

    /// The conflicts drawn so far.
    pub fn conflicts(&self) -> u64 {
        self.0.conflicts.load(Ordering::Relaxed)
    }

    /// Whether a query has been stopped. From then on every query is.
    pub fn exhausted(&self) -> bool {
        self.0.exhausted.load(Ordering::Relaxed)
    }

    /// The queries stopped so far. Unlike [`Budget::exhausted`], a caller
    /// can compare two readings to learn whether its own queries were.
    pub(crate) fn stopped_queries(&self) -> u64 {
        self.0.stopped.load(Ordering::Relaxed)
    }

    pub(crate) fn stop_query(&self) {
        self.0.stopped.fetch_add(1, Ordering::Relaxed);
    }

    /// Draws one conflict. `false`, and exhausted, when none is left.
    pub(crate) fn spend(&self) -> bool {
        let mut used = self.conflicts();
        loop {
            if self.0.max_conflicts.is_some_and(|max| used >= max) {
                self.0.exhausted.store(true, Ordering::Relaxed);
                return false;
            }
            match self.0.conflicts.compare_exchange_weak(
                used,
                used.saturating_add(1),
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(now) => used = now,
            }
        }
    }

    fn slot(&self) -> MutexGuard<'_, Option<Snapshot>> {
        self.0.latest.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The last report the run left, if it has left one.
    pub fn latest(&self) -> Option<Snapshot> {
        self.slot().clone()
    }

    pub(crate) fn publish(&self, snapshot: Snapshot) {
        *self.slot() = Some(snapshot);
    }

    pub(crate) fn amend(&self, change: impl FnOnce(&mut Snapshot)) {
        if let Some(snapshot) = self.slot().as_mut() {
            change(snapshot);
        }
    }
}

/// Two budgets are equal when they are one budget.
impl PartialEq for Budget {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Budget {}
