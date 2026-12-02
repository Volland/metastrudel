//! Pattern differential testing (add-typing task 10.3, design D6 and D10):
//! patterns generated from the grammar of `openspec:typing#Pattern syntax`,
//! some with a near-miss mutation (an anchor, an unbalanced group or set, a
//! bad or oversized repetition, an unknown escape, a dropped or doubled
//! character), and inputs drawn from the pattern's own alphabet plus noise,
//! together with strings built to match. Each case asks `metastrudel-ref` the
//! format 2 `matches` queries and compares its `match` / `nomatch` /
//! `invalid` answers with `pattern::parse` and `pattern::match_b`.
//!
//! `cargo test -p metastrudel-store-mem --features differential --release --test pattern_differential -- --nocapture`
//! (`PATTERN_CASES=n` sets the number of cases, 10,000 by default).
#![cfg(feature = "differential")]

use metastrudel_store_conformance::vectors::{self, CommitQ, MatchQ, Request};
use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestRng, TestRunner};
use std::sync::Mutex;

struct Choices<'a> {
    ch: &'a [u32],
    i: usize,
}

impl Choices<'_> {
    fn next(&mut self, n: usize) -> usize {
        let v = self.ch.get(self.i).copied().unwrap_or(0) as usize;
        self.i += 1;
        if n == 0 {
            0
        } else {
            v % n
        }
    }
    fn chance(&mut self, pct: usize) -> bool {
        self.next(100) < pct
    }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.next(xs.len())].clone()
    }
}

/// Literal characters of the generated patterns: ASCII, a line feed, a
/// space, digits, `_`, `-` and scalar values outside ASCII.
const LITS: [char; 10] = ['a', 'b', 'c', 'x', '0', '7', '_', '-', 'é', '😀'];
/// Characters only inputs use.
const NOISE: [char; 8] = ['\n', ' ', '\t', 'Z', '9', '.', '^', 'ü'];

/// A generated pattern and a sample string it matches (when it is valid).
struct Gen {
    text: String,
    sample: String,
}

fn lit(c: char) -> String {
    match c {
        '-' => "\\-".into(),
        c => c.to_string(),
    }
}

fn atom(c: &mut Choices, depth: usize) -> Gen {
    match c.next(if depth == 0 { 6 } else { 8 }) {
        0 | 1 => {
            let ch = c.pick(&LITS);
            Gen {
                text: lit(ch),
                sample: ch.to_string(),
            }
        }
        2 => Gen {
            text: ".".into(),
            sample: c.pick(&['a', '\n', 'é']).to_string(),
        },
        3 => {
            // A set, maybe negated, with ranges and a shorthand.
            let neg = c.chance(25);
            let mut items = String::new();
            let mut first = None;
            for _ in 0..1 + c.next(3) {
                match c.next(4) {
                    0 => {
                        items.push_str("a-c");
                        first.get_or_insert('b');
                    }
                    1 => {
                        items.push_str("\\d");
                        first.get_or_insert('5');
                    }
                    2 => {
                        items.push_str("\\-");
                        first.get_or_insert('-');
                    }
                    _ => {
                        let ch = c.pick(&['x', 'é', '_', '0']);
                        items.push(ch);
                        first.get_or_insert(ch);
                    }
                }
            }
            Gen {
                text: format!("[{}{items}]", if neg { "^" } else { "" }),
                sample: if neg {
                    "Q".into()
                } else {
                    first.unwrap().to_string()
                },
            }
        }
        4 => {
            let (e, s) = c.pick(&[
                ("\\d", "3"),
                ("\\w", "w"),
                ("\\s", " "),
                ("\\n", "\n"),
                ("\\t", "\t"),
                ("\\.", "."),
                ("\\^", "^"),
                ("\\$", "$"),
                ("\\*", "*"),
            ]);
            Gen {
                text: e.into(),
                sample: s.into(),
            }
        }
        5 => Gen {
            text: "()".into(),
            sample: String::new(),
        },
        _ => {
            let g = alt(c, depth - 1);
            Gen {
                text: format!("({})", g.text),
                sample: g.sample,
            }
        }
    }
}

fn quantified(c: &mut Choices, depth: usize) -> Gen {
    let a = atom(c, depth);
    match c.next(10) {
        0 => Gen {
            text: format!("{}*", a.text),
            sample: a.sample.repeat(c.next(3)),
        },
        1 => Gen {
            text: format!("{}+", a.text),
            sample: a.sample.repeat(1 + c.next(2)),
        },
        2 => Gen {
            text: format!("{}?", a.text),
            sample: a.sample.repeat(c.next(2)),
        },
        3 => {
            let n = c.next(4);
            Gen {
                text: format!("{}{{{n}}}", a.text),
                sample: a.sample.repeat(n),
            }
        }
        4 => {
            let n = c.next(3);
            Gen {
                text: format!("{}{{{n},}}", a.text),
                sample: a.sample.repeat(n + c.next(2)),
            }
        }
        5 => {
            let (n, k) = (c.next(3), c.next(3));
            Gen {
                text: format!("{}{{{n},{}}}", a.text, n + k),
                sample: a.sample.repeat(n + c.next(k + 1)),
            }
        }
        _ => a,
    }
}

fn concat(c: &mut Choices, depth: usize) -> Gen {
    let mut g = Gen {
        text: String::new(),
        sample: String::new(),
    };
    for _ in 0..c.next(4) {
        let q = quantified(c, depth);
        g.text.push_str(&q.text);
        g.sample.push_str(&q.sample);
    }
    g
}

fn alt(c: &mut Choices, depth: usize) -> Gen {
    let first = concat(c, depth);
    let mut text = first.text.clone();
    let mut samples = vec![first.sample];
    for _ in 0..c.next(3) {
        let b = concat(c, depth);
        text.push('|');
        text.push_str(&b.text);
        samples.push(b.sample);
    }
    let sample = c.pick(&samples);
    Gen { text, sample }
}

/// A near-miss mutation of a pattern.
fn mutate(c: &mut Choices, p: &str) -> String {
    let cs: Vec<char> = p.chars().collect();
    let at = c.next(cs.len() + 1);
    let (a, b): (String, String) = (cs[..at].iter().collect(), cs[at..].iter().collect());
    match c.next(10) {
        0 => format!(
            "{a}{}{b}",
            c.pick(&["^", "$", "(", ")", "[", "]", "{", "}", "|"])
        ),
        1 => format!(
            "{a}{}{b}",
            c.pick(&["\\q", "\\", "\\^", "[]", "[^]", "[c-a]", "[a-]"])
        ),
        2 => format!(
            "{a}{}{b}",
            c.pick(&["{1001}", "{01}", "{3,2}", "{1000}", "{,2}", "**", "+?"])
        ),
        3 if !cs.is_empty() => {
            // Drop one character.
            let i = c.next(cs.len());
            cs.iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, ch)| ch)
                .collect()
        }
        4 if !cs.is_empty() => {
            // Double one character.
            let i = c.next(cs.len());
            let mut out = String::new();
            for (j, ch) in cs.iter().enumerate() {
                out.push(*ch);
                if j == i {
                    out.push(*ch);
                }
            }
            out
        }
        // Repetition of the whole pattern: over the position limit (rejected
        // on the syntax count alone), or small. Valid repetitions near the
        // limit wrap only star-free bodies: the Lean reference's partial
        // derivatives are plain terms without sharing, and a nullable body
        // under `{256}` (such as `(|.*){256}`) takes it minutes, while the
        // Rust matcher hash-conses them (`Pathological pattern stays linear`).
        5 => format!(
            "({p}){}",
            c.pick(&["{300}", "{257}", "+{2}", "{2}", "{0,3}"])
        ),
        8 => c
            .pick(&[
                "a{256}",
                "a{257}",
                "(ab){128}",
                "(abc){85}",
                "(abc){86}",
                "[a-c]{2,256}",
            ])
            .to_string(),
        6 => format!("^{p}$"),
        7 => format!("{p}\\{}", c.pick(&["$", "^", "-", "n", "d", "z"])),
        _ => format!("{a}{}{b}", c.pick(&["a", "\\w", ".", "é"])),
    }
}

fn input(c: &mut Choices, alphabet: &[char]) -> String {
    (0..c.next(7))
        .map(|_| {
            if c.chance(80) && !alphabet.is_empty() {
                c.pick(alphabet)
            } else {
                c.pick(&NOISE)
            }
        })
        .collect()
}

fn generate(ch: &[u32]) -> Vec<MatchQ> {
    let mut c = Choices { ch, i: 0 };
    let g = alt(&mut c, 3);
    let pattern = if c.chance(35) {
        mutate(&mut c, &g.text)
    } else {
        g.text.clone()
    };
    let alphabet: Vec<char> = g.sample.chars().chain(pattern.chars()).collect();
    let mut inputs = vec![g.sample.clone()];
    // A near miss of the sample: one character dropped or appended.
    let mut near = g.sample.clone();
    if c.chance(50) {
        near.pop();
    } else {
        near.push(c.pick(&alphabet.iter().copied().chain(NOISE).collect::<Vec<_>>()));
    }
    inputs.push(near);
    for _ in 0..4 {
        inputs.push(input(&mut c, &alphabet));
    }
    inputs
        .into_iter()
        .enumerate()
        .map(|(i, input)| MatchQ {
            name: format!("m{i}"),
            pattern: pattern.clone(),
            input,
        })
        .collect()
}

#[derive(Default)]
struct Tally {
    patterns: usize,
    invalid: usize,
    matched: usize,
    nomatch: usize,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn check(ch: &[u32]) -> Result<(), TestCaseError> {
    let qs = generate(ch);
    let req = Request {
        format: 2,
        commits: vec![(vec![], 100)],
        queries: vec![CommitQ {
            matches: qs.clone(),
            ..CommitQ::default()
        }],
        ..Request::default()
    };
    if let Some(f) = std::env::var_os("PATTERN_TRACE") {
        std::fs::write(f, format!("{:?}", qs)).unwrap();
    }
    let reply = metastrudel_ref_bridge::ask(&vectors::request_j(&req));
    let want = &reply["commits"][0]["matches"];
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    t.patterns += 1;
    for q in &qs {
        let got = vectors::match_answer(q);
        // `parse` on its own agrees with the reference's `invalid`.
        let parsed = metastrudel_core::pattern::parse(&q.pattern).is_some();
        if want[&q.name] != got || parsed != (got != "invalid") {
            return Err(TestCaseError::fail(format!(
                "pattern {:?} on {:?}: rust {got}, ref {}",
                q.pattern, q.input, want[&q.name]
            )));
        }
        match got {
            "invalid" => t.invalid += 1,
            "match" => t.matched += 1,
            _ => t.nomatch += 1,
        }
    }
    Ok(())
}

// @tg: verifies:: [[openspec:typing#Pattern syntax]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching]] {level: differential}
#[test]
fn generated_patterns_agree_with_metastrudel_ref() {
    let cases: u32 = std::env::var("PATTERN_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(10_000);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner = if std::env::var_os("PATTERN_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha))
    };
    if let Err(e) = runner.run(&prop::collection::vec(any::<u32>(), 32..256), |ch| {
        check(&ch)
    }) {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    eprintln!(
        "pattern differential: {cases} cases, {} patterns; answers: {} match, {} nomatch, {} invalid",
        t.patterns, t.matched, t.nomatch, t.invalid
    );
    let total = (t.matched + t.nomatch + t.invalid).max(1);
    for (n, what) in [
        (t.matched, "match"),
        (t.nomatch, "nomatch"),
        (t.invalid, "invalid"),
    ] {
        assert!(n * 10 >= total, "fewer than 10% of answers are {what}");
    }
}
