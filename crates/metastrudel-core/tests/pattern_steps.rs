//! The step-count test of add-typing design D6: matching n scalar values
//! against a pattern of p positions takes at most n · (p + 1) steps (one step
//! is one `pd c` applied to one held term) and holds at most p + 1 terms.
use metastrudel_core::pattern::{self, Matcher, CACHE_SETS};

/// `a` exactly 128 scalar values before the end: 2 + 1 + 252 + 1 = 256 positions.
const P256: &str = "(a|b)*a(a|b){126}[ab]";

fn expected(s: &str) -> bool {
    let cs: Vec<char> = s.chars().collect();
    cs.len() >= 128 && cs[cs.len() - 128] == 'a'
}

// @tg: verifies:: [[openspec:typing#Pattern matching]] {level: integration}
#[test]
fn one_mebibyte_against_256_positions_stays_within_the_step_bound() {
    let r = pattern::parse(P256).unwrap();
    let p = r.positions();
    assert_eq!(p, 256);
    assert_eq!(pattern::positions(&r), p);
    let n: u64 = 1 << 20;
    let s = "ab".repeat((n / 2) as usize);
    let st = Matcher::new(r, CACHE_SETS).run(&s);
    assert_eq!(st.matched, expected(&s));
    assert!(st.matched);
    assert!(st.steps <= n * (p + 1), "{st:?}");
    assert!(st.held as u64 <= p + 1, "{st:?}");
}

// @tg: verifies:: [[openspec:typing#Pattern matching]] {level: integration}
#[test]
fn uncached_matching_counts_every_step_within_the_bound() {
    let r = pattern::parse(P256).unwrap();
    let p = r.positions();
    let mut x: u64 = 0x2545_f491_4f6c_dd1d;
    for len in [0usize, 1, 127, 128, 129, 16_384] {
        let s: String = (0..len)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                if x & 1 == 0 {
                    'a'
                } else {
                    'b'
                }
            })
            .collect();
        let st = Matcher::new(r.clone(), 0).run(&s);
        assert_eq!(st.matched, expected(&s), "length {len}");
        assert!(st.steps <= len as u64 * (p + 1), "{st:?}");
        // `(a|b)*` keeps at least one term alive, so every scalar value costs a step.
        assert!(st.steps >= len as u64, "{st:?}");
        assert!(st.held as u64 <= p + 1, "{st:?}");
        // the cache never changes an answer, and holds at most its 16 sets
        let mut m = Matcher::new(r.clone(), 16);
        let cached = m.run(&s);
        assert_eq!(cached.matched, st.matched, "length {len}");
        assert!(cached.steps <= st.steps);
        assert!(m.cached_sets() <= 16, "{} sets", m.cached_sets());
        if len > 0 {
            assert!(m.cached_sets() >= 2, "{} sets", m.cached_sets());
        }
        // a small cache is cleared when full, never grows past its size
        let mut small = Matcher::new(r.clone(), 3);
        assert_eq!(small.run(&s).matched, st.matched, "length {len}");
        assert!(small.cached_sets() <= 3, "{} sets", small.cached_sets());
        // the smallest cache (two sets) restarts on every miss
        let mut m2 = Matcher::new(r.clone(), 2);
        assert_eq!(m2.run(&s).matched, st.matched);
        assert!(m2.cached_sets() <= 2, "{} sets", m2.cached_sets());
    }
}
