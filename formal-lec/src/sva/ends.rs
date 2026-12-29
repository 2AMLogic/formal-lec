//! Sets of tick numbers held as intervals: the match ends and lengths of
//! sequences, which after a goto or a non-consecutive repetition have no
//! upper bound.

/// The upper bound of an interval that has none.
pub(super) const UNBOUNDED: u64 = u64::MAX;

/// A set of numbers, as intervals in order with a gap between each two, both
/// bounds included.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Ends(Vec<(u64, u64)>);

impl Ends {
    /// The numbers from `low` through `high`, none when `low` exceeds it.
    pub(super) fn range(low: u64, high: u64) -> Self {
        Self(if low <= high {
            vec![(low, high)]
        } else {
            Vec::new()
        })
    }

    pub(super) fn one(value: u64) -> Self {
        Self::range(value, value)
    }

    /// The set of intervals given in any order.
    fn collect(mut intervals: Vec<(u64, u64)>) -> Self {
        intervals.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::with_capacity(intervals.len());
        for (low, high) in intervals {
            if low > high {
                continue;
            }
            match merged.last_mut() {
                Some(last) if low <= last.1.saturating_add(1) => last.1 = last.1.max(high),
                _ => merged.push((low, high)),
            }
        }
        Self(merged)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn contains(&self, value: u64) -> bool {
        self.0
            .iter()
            .any(|&(low, high)| low <= value && value <= high)
    }

    pub(super) fn first(&self) -> Option<u64> {
        self.0.first().map(|&(low, _)| low)
    }

    pub(super) fn last(&self) -> Option<u64> {
        self.0.last().map(|&(_, high)| high)
    }

    pub(super) fn union(sets: impl IntoIterator<Item = Self>) -> Self {
        Self::collect(sets.into_iter().flat_map(|set| set.0).collect())
    }

    /// The members of at least `low`.
    pub(super) fn at_least(&self, low: u64) -> Self {
        self.intersection(&Self::range(low, UNBOUNDED))
    }

    pub(super) fn intersection(&self, other: &Self) -> Self {
        let mut both = Vec::new();
        let (mut a, mut b) = (0, 0);
        while let (Some(&x), Some(&y)) = (self.0.get(a), other.0.get(b)) {
            if x.0.max(y.0) <= x.1.min(y.1) {
                both.push((x.0.max(y.0), x.1.min(y.1)));
            }
            if x.1 < y.1 {
                a += 1;
            } else {
                b += 1;
            }
        }
        Self::collect(both)
    }

    /// Every sum of a member of each.
    pub(super) fn sum(&self, other: &Self) -> Self {
        Self::collect(
            self.0
                .iter()
                .flat_map(|&(a, b)| {
                    other
                        .0
                        .iter()
                        .map(move |&(c, d)| (a.saturating_add(c), b.saturating_add(d)))
                })
                .collect(),
        )
    }

    /// Every member less `by`, those below it left out.
    pub(super) fn less(&self, by: u64) -> Self {
        Self::collect(
            self.0
                .iter()
                .filter(|&&(_, high)| high >= by)
                .map(|&(low, high)| {
                    let high = if high == UNBOUNDED { high } else { high - by };
                    (low.saturating_sub(by), high)
                })
                .collect(),
        )
    }

    /// The members up to `last`, in order.
    pub(super) fn through(&self, last: u64) -> impl Iterator<Item = u64> + '_ {
        self.0
            .iter()
            .flat_map(move |&(low, high)| low..=high.min(last))
    }
}
