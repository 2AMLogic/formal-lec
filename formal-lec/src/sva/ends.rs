//! Sets of tick numbers held as intervals: the match ends and lengths of
//! sequences, which after a goto or a non-consecutive repetition have no
//! upper bound.

use super::MAX_EXPANSION;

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

    /// The single interval the set is, when it is one.
    fn interval(&self) -> Option<(u64, u64)> {
        match self.0.as_slice() {
            &[interval] => Some(interval),
            _ => None,
        }
    }

    /// Whether [`Self::repeated`] without an upper bound is exact for these
    /// lengths: the non-zero ones are an interval whose multiples leave only
    /// a few gaps.
    pub(super) fn repeats_exactly(&self) -> bool {
        self.at_least(1).interval().is_some_and(|(low, high)| {
            low == 1
                || high == UNBOUNDED
                || high > low && (low - 1).div_ceil(high - low) <= MAX_EXPANSION as u64
        })
    }

    /// The sums of `min` to `max` members, each chosen freely: the lengths of
    /// that many matches one after another, `self` being those of one. A
    /// `max` of [`UNBOUNDED`] is no upper bound. Where that is not exact
    /// ([`Self::repeats_exactly`]) every number from the smallest sum on is
    /// given, which has the same smallest member, holds 0 when the sums do
    /// and has no last one either. A finite `max` above 1 with lengths other
    /// than 1 to some number takes one step per count.
    pub(super) fn repeated(&self, min: u64, max: u64) -> Self {
        let none = Self::one(0);
        if max == 0 {
            return none;
        }
        // An empty match drops out of the others, and lets any be left out.
        let min = if self.contains(0) { 0 } else { min };
        let one = self.at_least(1);
        let Some(shortest) = one.first() else {
            return if min == 0 { none } else { Self::default() };
        };
        let fewest = min.max(1);
        // `UNBOUNDED` times anything stays it.
        let times = |a: u64, b: u64| a.saturating_mul(b);
        let some = match one.interval() {
            // The sums of one count meet those of the next.
            Some((1, high)) => Self::range(fewest, times(high, max)),
            Some((low, UNBOUNDED)) => Self::range(times(low, fewest), UNBOUNDED),
            interval if max == UNBOUNDED => {
                let mut found = Vec::new();
                let mut count = fewest;
                if let Some((low, high)) = interval.filter(|_| one.repeats_exactly()) {
                    while times(count, high - low) < low - 1 {
                        found.push((times(low, count), times(high, count)));
                        count += 1;
                    }
                }
                found.push((times(shortest, count), UNBOUNDED));
                Self::collect(found)
            }
            _ => {
                // By squaring up to the fewest, then one by one.
                let (mut power, mut square, mut left) = (Self::one(0), one.clone(), fewest);
                while left > 0 {
                    if left & 1 == 1 {
                        power = power.sum(&square);
                    }
                    left >>= 1;
                    if left > 0 {
                        square = square.sum(&square);
                    }
                }
                let mut all = power.0.clone();
                for _ in fewest..max {
                    power = power.sum(&one);
                    all.extend_from_slice(&power.0);
                }
                Self::collect(all)
            }
        };
        if min == 0 {
            Self::union([none, some])
        } else {
            some
        }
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

#[cfg(test)]
mod tests {
    use super::{Ends, UNBOUNDED};

    /// The sums of `min` to `max` members below `bound`, by listing them.
    fn listed(one: &[u64], min: u64, max: u64, bound: u64) -> Vec<u64> {
        let mut sums = std::collections::BTreeSet::from([0]);
        let mut all = std::collections::BTreeSet::new();
        // Past `bound` copies every non-empty one is too long.
        for count in 0..=max.min(bound + min) {
            if count >= min {
                all.extend(sums.iter().copied());
            }
            sums = sums
                .iter()
                .flat_map(|sum| one.iter().map(move |value| sum + value))
                .filter(|&sum| sum < bound)
                .collect();
        }
        all.into_iter().collect()
    }

    #[test]
    fn repeated_lengths_agree_with_listing_them() {
        const BOUND: u64 = 60;
        for one in [
            &[0][..],
            &[1],
            &[2],
            &[0, 2],
            &[1, 2],
            &[2, 3],
            &[4, 5],
            &[7, 8, 9],
            &[2, 5],
            &[3, 4, 8],
        ] {
            let set = Ends::union(one.iter().map(|&value| Ends::one(value)));
            for min in 0..4 {
                for max in [min, min + 1, min + 5, UNBOUNDED] {
                    // An open range repeats nothing that can be empty.
                    if max == UNBOUNDED && set.contains(0) {
                        continue;
                    }
                    let found = set.repeated(min, max);
                    let expected = listed(one, min, max, BOUND);
                    let context = format!("{one:?} from {min} to {max}: {found:?}");
                    if max == UNBOUNDED && !set.repeats_exactly() {
                        assert_eq!(found.first(), expected.first().copied(), "{context}");
                        assert_eq!(found.last(), Some(UNBOUNDED), "{context}");
                    } else {
                        let found: Vec<u64> = found.through(BOUND - 1).collect();
                        assert_eq!(found, expected, "{context}");
                    }
                }
            }
        }
    }
}
