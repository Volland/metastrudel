//! Patterns: the one pattern dialect of add-typing design D6
//! ([[tg.md/adr/0038-one-pattern-dialect]]). Mirrors
//! `lean/Metastrudel/Pattern.lean` name for name: the surface syntax `Pat`
//! and its parser, the syntax count, the expansion into the core `Re`,
//! `positions`, `nullable`, Antimirov's partial derivative `pd`, `dedup`,
//! `step` and `match_b`.
//!
//! The core terms are hash-consed in an arena, so equal terms share one id,
//! `dedup` is a set operation on ids, and repetitions such as `r{1000}` cost
//! one node per copy. A matcher may cache transitions between held term sets
//! (at most [`CACHE_SETS`] sets); caching never changes an answer. One step is
//! one `pd c` applied to one held term, and the matcher counts its steps, so
//! a test can check the bound n · (positions + 1) of design D6.

use std::collections::{HashMap, HashSet};

/// Patterns longer than this many bytes do not parse.
pub const MAX_BYTES: usize = 4096;
/// Patterns with more positions than this do not parse.
pub const MAX_POSITIONS: u64 = 256;
/// Largest repetition bound.
pub const MAX_REPEAT: u32 = 1000;
/// The most term sets a caching matcher keeps (design D6).
pub const CACHE_SETS: usize = 4096;

/// Whether `c` lies in one of the ranges, flipped by `neg`.
pub fn in_set(neg: bool, ranges: &[(char, char)], c: char) -> bool {
    ranges.iter().any(|&(lo, hi)| lo <= c && c <= hi) != neg
}

/* ---------- surface syntax ---------- */

/// A node of a parsed pattern before expansion (`Pat` in Lean). `One` is a
/// literal, `.`, a set or a shorthand; `Between(a, n, k)` is `a{n,n+k}`.
/// Children are indices of earlier nodes of the same [`Pat`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PatNode {
    One(bool, Vec<(char, char)>),
    Eps,
    Alt(usize, usize),
    Cat(usize, usize),
    Star(usize),
    Plus(usize),
    Opt(usize),
    Exactly(usize, u32),
    AtLeast(usize, u32),
    Between(usize, u32, u32),
}

/// A parsed pattern: its nodes, each after its children, and the root. Kept
/// flat so that counting, expanding and dropping need no recursion.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Pat {
    pub nodes: Vec<PatNode>,
    pub root: usize,
}

impl Pat {
    fn push(&mut self, n: PatNode) -> usize {
        self.nodes.push(n);
        self.nodes.len() - 1
    }

    /// Concatenation of factors, in order (`Eps` when empty), nested to the
    /// right (`mkCat` in Lean).
    pub fn mk_cat(&mut self, factors: &[usize]) -> usize {
        match factors.split_last() {
            None => self.push(PatNode::Eps),
            Some((&last, init)) => init
                .iter()
                .rev()
                .fold(last, |acc, &a| self.push(PatNode::Cat(a, acc))),
        }
    }

    /// The syntax count of design D6 (`Pat.count`): 1 per literal, `.`, set or
    /// shorthand; sums for `|` and concatenation; `*` and `?` keep it; `+`
    /// doubles it; `{n}` times n, `{n,}` times n + 1, `{n,m}` times m.
    /// Saturating: a count above `u64::MAX` reads as `u64::MAX`, still over the limit.
    pub fn count(&self) -> u64 {
        let mut c: Vec<u64> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let v = match *n {
                PatNode::One(..) => 1,
                PatNode::Eps => 0,
                PatNode::Alt(a, b) | PatNode::Cat(a, b) => c[a].saturating_add(c[b]),
                PatNode::Star(a) | PatNode::Opt(a) => c[a],
                PatNode::Plus(a) => c[a].saturating_mul(2),
                PatNode::Exactly(a, n) => c[a].saturating_mul(n as u64),
                PatNode::AtLeast(a, n) => c[a].saturating_mul(n as u64 + 1),
                PatNode::Between(a, n, k) => c[a].saturating_mul(n as u64 + k as u64),
            };
            c.push(v);
        }
        c.get(self.root).copied().unwrap_or(0)
    }
}

/// Characters that are not literals outside a set.
pub fn is_meta(c: char) -> bool {
    matches!(
        c,
        '\\' | '.' | '|' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '^' | '$'
    )
}

/// The character an escape `\e` stands for, if `e` is an escapable character.
pub fn esc_lit(e: char) -> Option<char> {
    match e {
        'n' => Some('\n'),
        't' => Some('\t'),
        'r' => Some('\r'),
        e if is_meta(e) || e == '-' => Some(e),
        _ => None,
    }
}

/// The ranges of the shorthands `\d`, `\w` and `\s`.
pub fn shorthand(e: char) -> Option<Vec<(char, char)>> {
    match e {
        'd' => Some(vec![('0', '9')]),
        'w' => Some(vec![('A', 'Z'), ('a', 'z'), ('0', '9'), ('_', '_')]),
        's' => Some(vec![(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')]),
        _ => None,
    }
}

type Rest<'a> = &'a [char];

/// A decimal natural without leading zeros, at most 1,000.
pub fn parse_num(cs: Rest<'_>) -> Option<(u32, Rest<'_>)> {
    let n = cs.iter().take_while(|c| c.is_ascii_digit()).count();
    let (ds, rest) = cs.split_at(n);
    match ds {
        [] => None,
        ['0'] => Some((0, rest)),
        ['0', ..] => None,
        _ if ds.len() > 4 => None,
        _ => {
            let v = ds
                .iter()
                .fold(0u32, |a, d| 10 * a + (*d as u32 - '0' as u32));
            (v <= MAX_REPEAT).then_some((v, rest))
        }
    }
}

/// An optional quantifier after the atom `a` (at most one).
pub fn quant<'a>(p: &mut Pat, a: usize, cs: Rest<'a>) -> Option<(usize, Rest<'a>)> {
    let (n, rest) = match cs {
        ['*', rest @ ..] => (PatNode::Star(a), rest),
        ['+', rest @ ..] => (PatNode::Plus(a), rest),
        ['?', rest @ ..] => (PatNode::Opt(a), rest),
        ['{', rest @ ..] => match parse_num(rest)? {
            (n, ['}', rest @ ..]) => (PatNode::Exactly(a, n), rest),
            (n, [',', '}', rest @ ..]) => (PatNode::AtLeast(a, n), rest),
            (n, [',', rest @ ..]) => match parse_num(rest)? {
                (m, ['}', rest @ ..]) if n <= m => (PatNode::Between(a, n, m - n), rest),
                _ => return None,
            },
            _ => return None,
        },
        _ => return Some((a, cs)),
    };
    Some((p.push(n), rest))
}

/// One set character: anything but `\ [ ] -`, or an escape.
pub fn set_char(cs: Rest<'_>) -> Option<(char, Rest<'_>)> {
    match cs {
        ['\\', e, rest @ ..] => esc_lit(*e).map(|c| (c, rest)),
        [c, rest @ ..] => {
            if matches!(c, '\\' | '[' | ']' | '-') {
                None
            } else {
                Some((*c, rest))
            }
        }
        [] => None,
    }
}

/// The items of a set up to its `]`, at least one. Every round but the last
/// consumes a character, so Lean's fuel (`length + 1`) never runs out.
pub fn set_items(mut cs: Rest<'_>) -> Option<(Vec<(char, char)>, Rest<'_>)> {
    let mut acc = Vec::new();
    loop {
        if let [']', rest @ ..] = cs {
            return if acc.is_empty() {
                None
            } else {
                Some((acc, rest))
            };
        }
        if let ['\\', e, rest @ ..] = cs {
            if let Some(rs) = shorthand(*e) {
                acc.extend(rs);
                cs = rest;
                continue;
            }
        }
        // `range`
        let (lo, r) = set_char(cs)?;
        match r {
            ['-', r @ ..] => {
                let (hi, r2) = set_char(r)?;
                if lo > hi {
                    return None;
                }
                acc.push((lo, hi));
                cs = r2;
            }
            _ => {
                acc.push((lo, lo));
                cs = r;
            }
        }
    }
}

/// A parsed set: `(neg, ranges, rest)`.
pub type SetParse<'a> = (bool, Vec<(char, char)>, Rest<'a>);

/// A set `[...]` or `[^...]`, after its `[`: `(neg, ranges, rest)`.
pub fn parse_set(cs: Rest<'_>) -> Option<SetParse<'_>> {
    match cs {
        ['^', rest @ ..] => set_items(rest).map(|(rs, r)| (true, rs, r)),
        _ => set_items(cs).map(|(rs, r)| (false, rs, r)),
    }
}

/// One open group of the parser: the alternation so far and the factors of
/// the current concatenation.
#[derive(Default)]
struct Group {
    alt: Option<usize>,
    factors: Vec<usize>,
}

impl Group {
    /// `pAltTail` at the end of a group: `alt (alt (c₁ | c₂) | …)`, left-nested.
    fn close(self, p: &mut Pat) -> usize {
        let cat = p.mk_cat(&self.factors);
        match self.alt {
            None => cat,
            Some(a) => p.push(PatNode::Alt(a, cat)),
        }
    }
}

/// An atom (`pAtom` in Lean, groups excepted): a literal, `.`, a set, an
/// escape or a shorthand.
fn p_atom<'a>(p: &mut Pat, cs: Rest<'a>) -> Option<(usize, Rest<'a>)> {
    let (n, rest) = match cs {
        ['.', rest @ ..] => (PatNode::One(true, vec![]), rest),
        ['[', rest @ ..] => {
            let (neg, rs, rest) = parse_set(rest)?;
            (PatNode::One(neg, rs), rest)
        }
        ['\\', e, rest @ ..] => match shorthand(*e) {
            Some(rs) => (PatNode::One(false, rs), rest),
            None => (
                PatNode::One(false, vec![(esc_lit(*e)?, esc_lit(*e)?)]),
                rest,
            ),
        },
        [c, rest @ ..] if !is_meta(*c) => (PatNode::One(false, vec![(*c, *c)]), rest),
        _ => return None,
    };
    Some((p.push(n), rest))
}

/// The surface parse of a pattern of at most 4,096 bytes, before the position
/// limit: `pAlt`, `pAltTail`, `pCat` and `pAtom` of Lean, run with an
/// explicit stack of open groups instead of recursion, so a deeply nested
/// pattern cannot exhaust the call stack.
///
/// Lean runs the mutual recursion on fuel 4 · (length + 1). The fuel never
/// runs out: a call at depth d has used at most 3 calls per `(` (`pAtom`,
/// `pAlt`, the first `pCat`), 2 per `|` (`pAltTail`, the first `pCat`) and 1
/// per other consumed character (a later `pCat` round), plus the root `pAlt`
/// and `pCat`, so d ≤ 3 · length + 3 < 4 · (length + 1). Hence this parser,
/// which has no fuel, accepts exactly what Lean's `parsePat` accepts.
// @tg: implements:: [[openspec:typing#Pattern syntax]]
pub fn parse_pat(s: &str) -> Option<Pat> {
    if s.len() > MAX_BYTES {
        return None;
    }
    let chars: Vec<char> = s.chars().collect();
    let mut cs: Rest<'_> = &chars;
    let mut p = Pat::default();
    let mut stack: Vec<Group> = vec![Group::default()];
    loop {
        match cs {
            [] => {
                let g = stack.pop()?;
                if !stack.is_empty() {
                    return None; // an unclosed `(`
                }
                p.root = g.close(&mut p);
                return Some(p);
            }
            ['|', rest @ ..] => {
                let top = stack.last_mut()?;
                let g = std::mem::take(top);
                let a = g.close(&mut p);
                stack.last_mut()?.alt = Some(a);
                cs = rest;
            }
            [')', rest @ ..] => {
                if stack.len() == 1 {
                    return None; // `)` with no open group: input left over
                }
                let a = stack.pop()?.close(&mut p);
                let (q, rest) = quant(&mut p, a, rest)?;
                stack.last_mut()?.factors.push(q);
                cs = rest;
            }
            ['(', rest @ ..] => {
                stack.push(Group::default());
                cs = rest;
            }
            _ => {
                let (a, rest) = p_atom(&mut p, cs)?;
                let (q, rest) = quant(&mut p, a, rest)?;
                stack.last_mut()?.factors.push(q);
                cs = rest;
            }
        }
    }
}

/// Whether `p` parses with at most 256 positions (`(parse p).isSome`), without expanding it.
// @tg: implements:: [[openspec:typing#Pattern syntax]]
pub fn parses(p: &str) -> bool {
    parse_pat(p).is_some_and(|a| a.count() <= MAX_POSITIONS)
}

/// `parse p`: the expanded core of `p`, if `p` parses with at most 256 positions.
// @tg: implements:: [[openspec:typing#Pattern syntax]]
pub fn parse(p: &str) -> Option<Re> {
    let a = parse_pat(p)?;
    if a.count() > MAX_POSITIONS {
        return None;
    }
    let mut terms = Terms::default();
    let root = terms.expand(&a);
    Some(Re { terms, root })
}

/// Whether a value matches a pattern; `None` if the pattern does not parse.
pub fn match_str(p: &str, v: &str) -> Option<bool> {
    parse(p).map(|r| match_b(&r, v))
}

/* ---------- core terms ---------- */

/// A hash-consed core term: an index into a [`Terms`] arena.
pub type TermId = u32;

/// A core term node (`Re` in Lean) over the arena. `Chars(neg, ranges)` is one position.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Empty,
    Eps,
    Chars(bool, Box<[(char, char)]>),
    Alt(TermId, TermId),
    Cat(TermId, TermId),
    Star(TermId),
}

/// The arena of hash-consed terms, with `nullable` and `positions` per term.
#[derive(Clone, Default, Debug)]
pub struct Terms {
    nodes: Vec<Node>,
    nullable: Vec<bool>,
    /// Saturating.
    positions: Vec<u64>,
    index: HashMap<Node, TermId>,
}

impl Terms {
    /// The id of `n`, made once.
    pub fn mk(&mut self, n: Node) -> TermId {
        if let Some(&i) = self.index.get(&n) {
            return i;
        }
        let (nl, ps) = match &n {
            Node::Empty => (false, 0),
            Node::Eps => (true, 0),
            Node::Chars(..) => (false, 1),
            Node::Alt(r, s) => (
                self.nullable(*r) || self.nullable(*s),
                self.positions(*r).saturating_add(self.positions(*s)),
            ),
            Node::Cat(r, s) => (
                self.nullable(*r) && self.nullable(*s),
                self.positions(*r).saturating_add(self.positions(*s)),
            ),
            Node::Star(r) => (true, self.positions(*r)),
        };
        let i = self.nodes.len() as TermId;
        self.nodes.push(n.clone());
        self.nullable.push(nl);
        self.positions.push(ps);
        self.index.insert(n, i);
        i
    }

    pub fn node(&self, t: TermId) -> &Node {
        &self.nodes[t as usize]
    }

    pub fn nullable(&self, t: TermId) -> bool {
        self.nullable[t as usize]
    }

    /// Positions of a term: its `Chars` occurrences.
    pub fn positions(&self, t: TermId) -> u64 {
        self.positions[t as usize]
    }

    /// Number of distinct terms made so far.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// `power r n` is rⁿ (`Eps` for n = 0), nested to the right.
    pub fn power(&mut self, r: TermId, n: u32) -> TermId {
        let mut acc = self.mk(Node::Eps);
        for _ in 0..n {
            acc = self.mk(Node::Cat(r, acc));
        }
        acc
    }

    /// Expansion into the core (`Pat.expand`): `r+ = r r*`, `r? = r | ε`,
    /// `r{n} = rⁿ`, `r{n,} = rⁿ r*`, `r{n,m} = rⁿ (r?)^(m−n)`. Children come
    /// before parents in a [`Pat`], so one pass in order expands every node.
    pub fn expand(&mut self, a: &Pat) -> TermId {
        let mut t: Vec<TermId> = Vec::with_capacity(a.nodes.len());
        for n in &a.nodes {
            let v = match *n {
                PatNode::One(neg, ref rs) => {
                    self.mk(Node::Chars(neg, rs.clone().into_boxed_slice()))
                }
                PatNode::Eps => self.mk(Node::Eps),
                PatNode::Alt(x, y) => self.mk(Node::Alt(t[x], t[y])),
                PatNode::Cat(x, y) => self.mk(Node::Cat(t[x], t[y])),
                PatNode::Star(x) => self.mk(Node::Star(t[x])),
                PatNode::Plus(x) => {
                    let s = self.mk(Node::Star(t[x]));
                    self.mk(Node::Cat(t[x], s))
                }
                PatNode::Opt(x) => {
                    let e = self.mk(Node::Eps);
                    self.mk(Node::Alt(t[x], e))
                }
                PatNode::Exactly(x, n) => self.power(t[x], n),
                PatNode::AtLeast(x, n) => {
                    let p = self.power(t[x], n);
                    let s = self.mk(Node::Star(t[x]));
                    self.mk(Node::Cat(p, s))
                }
                PatNode::Between(x, n, k) => {
                    let p = self.power(t[x], n);
                    let e = self.mk(Node::Eps);
                    let o = self.mk(Node::Alt(t[x], e));
                    let q = self.power(o, k);
                    self.mk(Node::Cat(p, q))
                }
            };
            t.push(v);
        }
        t[a.root]
    }

    /// Antimirov's partial derivative of `t` by `c` (`pd` in Lean), appended
    /// to `out` in Lean's list order. A term without positions has none. Run
    /// with an explicit stack, so deep terms cannot exhaust the call stack.
    pub fn pd(&mut self, c: char, t: TermId, out: &mut Vec<TermId>) {
        enum Task {
            Visit(TermId),
            /// Wrap the derivatives found since `start` as `cat · s`.
            CatFrom(usize, TermId),
        }
        let mut todo = vec![Task::Visit(t)];
        while let Some(task) = todo.pop() {
            match task {
                Task::CatFrom(start, s) => {
                    for x in &mut out[start..] {
                        *x = self.mk(Node::Cat(*x, s));
                    }
                }
                Task::Visit(t) => {
                    if self.positions(t) == 0 {
                        continue;
                    }
                    let node = match self.node(t) {
                        Node::Chars(neg, rs) => {
                            if in_set(*neg, rs, c) {
                                let e = self.mk(Node::Eps);
                                out.push(e);
                            }
                            continue;
                        }
                        n => n.clone(),
                    };
                    match node {
                        Node::Empty | Node::Eps | Node::Chars(..) => {}
                        Node::Alt(r, s) => {
                            todo.push(Task::Visit(s));
                            todo.push(Task::Visit(r));
                        }
                        Node::Cat(r, s) => {
                            if self.nullable(r) {
                                todo.push(Task::Visit(s));
                            }
                            todo.push(Task::CatFrom(out.len(), s));
                            todo.push(Task::Visit(r));
                        }
                        Node::Star(r) => {
                            todo.push(Task::CatFrom(out.len(), t));
                            todo.push(Task::Visit(r));
                        }
                    }
                }
            }
        }
    }
}

/// Duplicate removal on a list of terms (keeps the last occurrence, as Lean's `dedup`).
pub fn dedup(l: &[TermId]) -> Vec<TermId> {
    let mut seen = HashSet::new();
    let mut out: Vec<TermId> = l
        .iter()
        .rev()
        .copied()
        .filter(|x| seen.insert(*x))
        .collect();
    out.reverse();
    out
}

/// The expanded core of a pattern: a term in its own arena.
#[derive(Clone, Debug)]
pub struct Re {
    pub terms: Terms,
    pub root: TermId,
}

impl Re {
    /// Positions of the pattern: the `Chars` occurrences of its expanded core.
    pub fn positions(&self) -> u64 {
        self.terms.positions(self.root)
    }
}

/// `positions r`.
pub fn positions(r: &Re) -> u64 {
    r.positions()
}

/// The matcher: some held derivative is nullable once the whole value is read.
// @tg: implements:: [[openspec:typing#Pattern matching]]
pub fn match_b(r: &Re, s: &str) -> bool {
    Matcher::new(r.clone(), 0).run(s).matched
}

/// What a match did: the answer, the steps taken (one `pd c` applied to one
/// held term) and the largest number of terms held (`matchStats` in Lean).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MatchStats {
    pub matched: bool,
    pub steps: u64,
    pub held: usize,
}

/// An Antimirov matcher over one pattern, with an optional bounded cache of
/// transitions between held term sets.
pub struct Matcher {
    terms: Terms,
    root: TermId,
    cap: usize,
    sets: Vec<Vec<TermId>>,
    set_index: HashMap<Vec<TermId>, usize>,
    trans: HashMap<(usize, char), usize>,
}

impl Matcher {
    /// A matcher caching at most `cache_sets` term sets (0: no cache; at
    /// least 2 otherwise, and at most [`CACHE_SETS`]).
    pub fn new(r: Re, cache_sets: usize) -> Matcher {
        Matcher {
            terms: r.terms,
            root: r.root,
            cap: if cache_sets == 0 {
                0
            } else {
                cache_sets.clamp(2, CACHE_SETS)
            },
            sets: Vec::new(),
            set_index: HashMap::new(),
            trans: HashMap::new(),
        }
    }

    /// One matcher step: the partial derivatives of every held term, without
    /// duplicates. Counts one step per held term.
    pub fn step(&mut self, d: &[TermId], c: char, steps: &mut u64) -> Vec<TermId> {
        let mut out = Vec::new();
        for &t in d {
            self.terms.pd(c, t, &mut out);
        }
        *steps += d.len() as u64;
        dedup(&out)
    }

    fn intern(&mut self, d: Vec<TermId>) -> usize {
        if let Some(&i) = self.set_index.get(&d) {
            return i;
        }
        let i = self.sets.len();
        self.sets.push(d.clone());
        self.set_index.insert(d, i);
        i
    }

    /// How many term sets the cache holds now (at most the `cache_sets` it was built with).
    pub fn cached_sets(&self) -> usize {
        self.sets.len()
    }

    /// Read the whole value and report the answer, the steps and the most terms held.
    pub fn run(&mut self, s: &str) -> MatchStats {
        let mut steps = 0u64;
        let mut held = 1usize;
        let mut d = vec![self.root];
        if self.cap == 0 {
            for c in s.chars() {
                d = self.step(&d, c, &mut steps);
                held = held.max(d.len());
            }
        } else {
            let mut cur = self.intern(d);
            for c in s.chars() {
                cur = match self.trans.get(&(cur, c)) {
                    Some(&n) => n,
                    None => {
                        let from = self.sets[cur].clone();
                        let next = self.step(&from, c, &mut steps);
                        if self.sets.len() + 2 > self.cap {
                            // full: start over with the two sets in hand
                            self.sets.clear();
                            self.set_index.clear();
                            self.trans.clear();
                        }
                        let src = self.intern(from);
                        let n = self.intern(next);
                        self.trans.insert((src, c), n);
                        n
                    }
                };
                held = held.max(self.sets[cur].len());
            }
            d = self.sets[cur].clone();
        }
        MatchStats {
            matched: d.iter().any(|t| self.terms.nullable(*t)),
            steps,
            held,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ms(p: &str, v: &str) -> Option<bool> {
        match_str(p, v)
    }

    /// Every pattern named in the checks below (`guardPatterns` in Lean).
    fn guard_patterns() -> Vec<String> {
        let mut v: Vec<String> = [
            "[A-Z][a-z0-9_]{2,8}(\\.[a-z]+)*|-?\\d+",
            "^[a-z]+$",
            "^",
            "$",
            "\\^a\\$",
            "(abc){100}",
            "(a{200})+",
            "(a{100})+",
            "b",
            ".b.",
            ".",
            "..",
            "a.b",
            "a|",
            "a",
            "(a|a)*(a|a)*c",
            "\\1",
            "*?",
            "a*?",
            "a**",
            "a{2,1}",
            "a{1001}",
            "a{01}",
            "a{0}",
            "a{3}",
            "a{3,}",
            "a{2,5}",
            "a{1000}",
            "a*",
            "a+",
            "a?",
            "ab",
            "a|b",
            "(a)",
            "()",
            "",
            "[abc]",
            "[^abc]",
            "[a-z]",
            "[\\d\\w\\s]",
            "[\\]\\-]",
            "[^^]",
            "[$]",
            "[a-]",
            "[]",
            "[^]",
            "[z-a]",
            "\\d",
            "\\w",
            "\\s",
            "\\n\\t\\r",
            "\\.",
            "\\-",
            "-",
            "a)",
            "(a",
            "a{",
            "}",
            "]",
            "((((a))))",
            "a{2}{3}",
            "a^",
            "a$",
            "[a^]",
            "a{256}",
            "a{257}",
            "a{}",
            "a{,2}",
            "a{1,3}",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        v.push("a".repeat(4096));
        v
    }

    #[test]
    fn positions_agree_with_the_syntax_count() {
        for p in guard_patterns() {
            if let Some(a) = parse_pat(&p) {
                let mut t = Terms::default();
                let r = t.expand(&a);
                assert_eq!(t.positions(r), a.count(), "{p}");
            }
        }
    }

    // @tg: verifies:: [[openspec:typing#Pattern syntax#Supported constructs parse]] {level: unit}
    #[test]
    fn supported_constructs_parse() {
        assert!(parses("[A-Z][a-z0-9_]{2,8}(\\.[a-z]+)*|-?\\d+"));
    }

    // @tg: verifies:: [[openspec:typing#Pattern syntax#Anchors are rejected]] {level: unit}
    #[test]
    fn anchors_are_rejected() {
        for p in ["^[a-z]+$", "^", "$", "a^", "a$"] {
            assert!(!parses(p), "{p}");
        }
    }

    // @tg: verifies:: [[openspec:typing#Pattern syntax#Escaped anchors are literals]] {level: unit}
    #[test]
    fn escaped_anchors_are_literals() {
        assert_eq!(ms("\\^a\\$", "^a$"), Some(true));
    }

    // @tg: verifies:: [[openspec:typing#Pattern syntax#Oversized repetition is rejected]] {level: unit}
    #[test]
    fn oversized_repetition_is_rejected() {
        assert_eq!(parse_pat("(abc){100}").map(|a| a.count()), Some(300));
        assert!(!parses("(abc){100}"));
        assert!(parse("(abc){100}").is_none());
    }

    // @tg: verifies:: [[openspec:typing#Pattern syntax#Repetition counts expanded positions]] {level: unit}
    #[test]
    fn repetition_counts_expanded_positions() {
        assert_eq!(parse_pat("(a{200})+").map(|a| a.count()), Some(400));
        assert!(!parses("(a{200})+"));
        assert_eq!(parse_pat("(a{100})+").map(|a| a.count()), Some(200));
        assert_eq!(parse("(a{100})+").map(|r| r.positions()), Some(200));
    }

    #[test]
    fn rejections_and_acceptances() {
        for p in [
            "\\1", "*?", "a*?", "a**", "a{2}{3}", "a{2,1}", "a{1001}", "a{01}", "a{", "}", "a)",
            "(a", "]", "[]", "[^]", "[a-]", "[z-a]", "a{1000}", "a{257}", "a{}", "a{,2}",
        ] {
            assert!(!parses(p), "{p} must not parse");
        }
        assert_eq!(parse_pat("a{1000}").map(|a| a.count()), Some(1000));
        for p in ["a{256}", "(a{100})+", "\\^a\\$"] {
            assert!(parses(p), "{p} must parse");
        }
        assert!(!parses(&"a".repeat(4097)));
        assert!(parse_pat(&"a".repeat(4096)).is_some());
        // byte length, not scalar values
        assert!(parse_pat(&"é".repeat(2049)).is_none());
    }

    #[test]
    fn grammar_productions() {
        let cases: &[(&str, &str, bool)] = &[
            ("ab", "ab", true),
            ("ab", "a", false),
            ("-", "-", true),
            ("a|b", "b", true),
            ("a|b", "c", false),
            ("", "", true),
            ("()", "", true),
            ("", "a", false),
            ("((((a))))", "a", true),
            ("a*", "", true),
            ("a*", "aaa", true),
            ("a+", "", false),
            ("a+", "aa", true),
            ("a?", "", true),
            ("a?", "aa", false),
            ("a{0}", "", true),
            ("a{3}", "aaa", true),
            ("a{3}", "aa", false),
            ("a{3,}", "aa", false),
            ("a{3,}", "aaaaa", true),
            ("a{2,5}", "a", false),
            ("a{2,5}", "aaaa", true),
            ("a{2,5}", "aaaaaa", false),
            ("a{2,5}", "aaaaa", true),
            ("a{1,3}", "aaa", true),
            ("a{1,3}", "aaaa", false),
            ("[abc]", "b", true),
            ("[abc]", "d", false),
            ("[^abc]", "d", true),
            ("[^abc]", "a", false),
            ("[a-z]", "q", true),
            ("[a-z]", "Q", false),
            ("[\\d\\w\\s]", "_", true),
            ("[\\d\\w\\s]", "\t", true),
            ("[\\d\\w\\s]", "-", false),
            ("[\\]\\-]", "]", true),
            ("[\\]\\-]", "-", true),
            ("[^^]", "^", false),
            ("[^^]", "a", true),
            ("[a^]", "^", true),
            ("[$]", "$", true),
            ("\\d", "7", true),
            ("\\d", "a", false),
            ("\\w", "Z", true),
            ("\\w", "-", false),
            ("\\s", " ", true),
            ("\\s", "\r", true),
            ("\\n\\t\\r", "\n\t\r", true),
            ("\\.", ".", true),
            ("\\.", "a", false),
            ("\\-", "-", true),
        ];
        for (p, v, want) in cases {
            assert_eq!(ms(p, v), Some(*want), "{p:?} against {v:?}");
        }
    }

    // @tg: verifies:: [[openspec:typing#Pattern matching#Whole-value match]] {level: unit}
    #[test]
    fn whole_value_match() {
        assert_eq!(ms("b", "abc"), Some(false));
        assert_eq!(ms(".b.", "abc"), Some(true));
    }

    // @tg: verifies:: [[openspec:typing#Pattern matching#Unicode scalar values]] {level: unit}
    #[test]
    fn unicode_scalar_values() {
        assert_eq!("é".len(), 2);
        assert_eq!(ms(".", "é"), Some(true));
        assert_eq!(ms("..", "é"), Some(false));
    }

    // @tg: verifies:: [[openspec:typing#Pattern matching#Dot matches line feed]] {level: unit}
    #[test]
    fn dot_matches_line_feed() {
        assert_eq!(ms("a.b", "a\nb"), Some(true));
        assert_eq!(ms(".", "\r"), Some(true));
    }

    // @tg: verifies:: [[openspec:typing#Pattern matching#Empty alternative]] {level: unit}
    #[test]
    fn empty_alternative() {
        assert_eq!(ms("a|", ""), Some(true));
        assert_eq!(ms("a", ""), Some(false));
    }

    // @tg: verifies:: [[openspec:typing#Pattern matching#Pathological pattern stays linear]] {level: unit}
    #[test]
    fn pathological_pattern_stays_linear() {
        let r = parse("(a|a)*(a|a)*c").unwrap();
        let p = r.positions();
        let s = "a".repeat(100_000) + "b";
        let st = Matcher::new(r.clone(), 0).run(&s);
        assert!(!st.matched);
        assert!(st.held as u64 <= p + 1, "{st:?}");
        assert!(st.steps <= 100_001 * (p + 1), "{st:?}");
        let cached = Matcher::new(r, CACHE_SETS).run(&s);
        assert_eq!(cached.matched, st.matched);
        assert!(cached.steps <= st.steps);
    }

    #[test]
    fn nested_zero_position_repetitions_stay_small() {
        // A thousand copies per level, shared by hash-consing.
        let p = "((((){1000}){1000}){1000}){1000}";
        let r = parse(p).unwrap();
        assert_eq!(r.positions(), 0);
        assert!(r.terms.len() < 10_000);
        assert!(match_b(&r, ""));
        assert!(!match_b(&r, "a"));
    }

    #[test]
    fn deep_nesting_parses() {
        let p = "(".repeat(2047) + "a" + &")".repeat(2047);
        assert!(p.len() <= MAX_BYTES);
        assert_eq!(match_str(&p, "a"), Some(true));
    }

    #[test]
    fn dedup_keeps_last_occurrence() {
        assert_eq!(dedup(&[1, 2, 1, 3, 2]), vec![1, 3, 2]);
    }

    /// A repetition bound past `u32` is rejected on its digit count, before
    /// any arithmetic (add-typing task 10.5).
    #[test]
    fn huge_repetition_bounds_are_rejected() {
        for p in ["a{4294967297}", "a{99999}", "a{1,4294967297}", "a{10000,}"] {
            assert!(parse_pat(p).is_none(), "{p}");
        }
        assert!(parse_pat("a{1000}").is_some());
        assert!(parse_pat("a{1001}").is_none());
    }

    /// A one-character range `[a-a]` is a range (task 10.5).
    #[test]
    fn single_character_range_parses() {
        assert_eq!(match_str("[a-a]", "a"), Some(true));
        assert_eq!(match_str("[a-a]", "b"), Some(false));
        assert_eq!(match_str("[b-a]", "a"), None);
    }

    /// The arena counts its distinct terms (task 10.5).
    #[test]
    fn arena_counts_distinct_terms() {
        let empty = Terms::default();
        assert_eq!(empty.is_empty(), empty.len() == 0);
        let a = parse("a").unwrap();
        let abc = parse("abc").unwrap();
        assert!(!a.terms.is_empty());
        assert!(
            abc.terms.len() >= a.terms.len() + 2,
            "{} {}",
            abc.terms.len(),
            a.terms.len()
        );
    }
}
