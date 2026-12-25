//! A live oracle test and a tool it cannot find.
//!
//! Every suite with live tests includes this module by path,
//! `#[path = "support/live.rs"] mod live;`, and each site that would skip a
//! test for want of a tool calls [`missing`] first. By default the test
//! skips with a message, as it always did. With `FORMAL_LEC_REQUIRE_ORACLES`
//! set to a non-empty value, which the CI oracle job does, a missing tool
//! fails the test instead, so no live test can pass there without running.

/// Reports `tool` missing for `reason`. The test fails when the oracles are
/// required (`FORMAL_LEC_REQUIRE_ORACLES` set and not empty); otherwise
/// this returns, and the caller goes on to skip.
pub fn missing(tool: &str, reason: &str) {
    if std::env::var_os("FORMAL_LEC_REQUIRE_ORACLES").is_some_and(|value| !value.is_empty()) {
        panic!("{tool} is required by FORMAL_LEC_REQUIRE_ORACLES but is unavailable: {reason}");
    }
}
