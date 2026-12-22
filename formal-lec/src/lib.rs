//! `formal_lec` — clean-room mit rust combinational/sequential equivalence checker (lec) and bounded sva property engine.

pub mod aig;
pub mod frontend;
pub mod lec;
pub mod rup;
pub mod sat;
pub mod tseitin;

#[cfg(test)]
mod tests {
    #[test]
    fn skeleton_builds() {
        assert_eq!(2 + 2, 4);
    }
}
