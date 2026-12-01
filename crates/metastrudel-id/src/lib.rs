//! Fresh ids and the system clock: the only M0 code that reads a clock or a
//! random source.

use metastrudel_core::{Clock, Id, IdGen, Timestamp};
use std::time::{SystemTime, UNIX_EPOCH};

/// A monotonic ULID generator: within one millisecond it increments the
/// random part, so ids from one generator strictly increase. The 48-bit time
/// prefix keeps ids far above the reserved range and keeps bit 127 clear
/// until the millisecond count reaches 2^47.
// @tg: implements:: [[openspec:kernel#Fresh identity]]
pub struct UlidGen {
    gen: ulid::Generator,
}

impl UlidGen {
    pub fn new() -> UlidGen {
        UlidGen {
            gen: ulid::Generator::new(),
        }
    }
}

impl Default for UlidGen {
    fn default() -> Self {
        UlidGen::new()
    }
}

impl IdGen for UlidGen {
    fn next_id(&mut self) -> Id {
        loop {
            match self.gen.generate() {
                Ok(u) => return Id(u128::from(u)),
                // The random part overflowed within one millisecond: wait for the next one.
                Err(_) => std::thread::yield_now(),
            }
        }
    }
}

/// Wall-clock time in microseconds since the Unix epoch.
pub struct SystemClock;

impl Clock for SystemClock {
    fn now(&self) -> Timestamp {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_micros() as Timestamp)
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn check(ids: &[Id]) {
        for w in ids.windows(2) {
            assert!(w[1] > w[0], "ids must strictly increase");
        }
        for i in ids {
            assert!(!i.is_hashed() && !i.is_reserved());
        }
    }

    // @tg: verifies:: [[openspec:kernel#Fresh identity#Two asserts get different ids]] {level: unit}
    #[test]
    fn two_asserts_get_different_ids() {
        let mut g = UlidGen::new();
        let (a, b) = (g.next_id(), g.next_id());
        assert!(b > a);
        assert!(!a.is_hashed() && !b.is_hashed());
    }

    #[test]
    fn ten_thousand_in_one_millisecond() {
        let mut g = UlidGen::new();
        let ids: Vec<Id> = (0..10_000).map(|_| g.next_id()).collect();
        check(&ids);
    }

    proptest! {
        #[test]
        fn batches_increase(n in 1usize..2000) {
            let mut g = UlidGen::new();
            let ids: Vec<Id> = (0..n).map(|_| g.next_id()).collect();
            check(&ids);
        }
    }

    #[test]
    fn clock_is_after_2025() {
        assert!(SystemClock.now() > 1_735_689_600_000_000);
    }
}
