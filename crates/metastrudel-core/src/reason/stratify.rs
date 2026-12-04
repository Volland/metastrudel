//! The predicate dependency graph and stratification: `edges`, `nodes`,
//! `reachable`, `sccs`, `strataOf`, `negCycle` and `stratify` of
//! `lean/Metastrudel/Datalog.lean` (design D2), with Lean's orders, so the
//! strata and the negative cycle are Lean's.

use super::fragment::{DClause, Lit};
use crate::query::engine::builtin;
use crate::types::Id;
use std::collections::HashSet;

/// A dependency edge `(p, q, negative)`: a clause of `p` Calls `q`.
pub type Edge = (Id, Id, bool);

fn lit_deps(neg: bool, l: &Lit, out: &mut Vec<(Id, bool)>) {
    match l {
        Lit::Match(_) | Lit::Cmp(..) => {}
        Lit::Call(p, _) => out.push((*p, neg)),
        Lit::Neg(b) => lits_deps(true, b, out),
        Lit::Or(l, r) => {
            lits_deps(neg, l, out);
            lits_deps(neg, r, out);
        }
        Lit::Scoped(_, b) => lits_deps(neg, b, out),
    }
}

fn lits_deps(neg: bool, ls: &[Lit], out: &mut Vec<(Id, bool)>) {
    ls.iter().for_each(|l| lit_deps(neg, l, out));
}

/// The dependency edges of a program. `of` is a leaf: clauses whose head is
/// `of` add no edge.
pub fn edges(p: &[DClause]) -> Vec<Edge> {
    p.iter()
        .filter(|c| c.head != builtin::OF)
        .flat_map(|c| {
            let mut d = Vec::new();
            lits_deps(false, &c.body, &mut d);
            d.into_iter().map(move |(q, n)| (c.head, q, n))
        })
        .collect()
}

/// Deduplicated and sorted by id (`sortIds`).
pub fn sort_ids(mut l: Vec<Id>) -> Vec<Id> {
    l.sort();
    l.dedup();
    l
}

/// The predicates of the graph, in id order.
pub fn nodes(p: &[DClause]) -> Vec<Id> {
    let mut l: Vec<Id> = p.iter().filter(|c| c.head != builtin::OF).map(|c| c.head).collect();
    l.extend(edges(p).iter().map(|e| e.1));
    sort_ids(l)
}

/// The successors of `p`, in edge order, with repeats (`succs`).
pub fn succs(e: &[Edge], p: Id) -> Vec<Id> {
    e.iter().filter(|(a, _, _)| *a == p).map(|(_, b, _)| *b).collect()
}

/// The nodes reachable from `p` in one step or more.
pub fn reachable(e: &[Edge], p: Id) -> HashSet<Id> {
    let mut seen: HashSet<Id> = HashSet::new();
    let mut frontier: Vec<Id> = succs(e, p);
    while let Some(x) = frontier.pop() {
        if seen.insert(x) {
            frontier.extend(succs(e, x));
        }
    }
    seen
}

/// The reachability table of the nodes `n` (`R` in Lean).
pub struct Reach(Vec<(Id, HashSet<Id>)>);

impl Reach {
    pub fn new(e: &[Edge], n: &[Id]) -> Reach {
        Reach(n.iter().map(|&p| (p, reachable(e, p))).collect())
    }

    /// `q` is reachable from `p` in one step or more (false for `p` not a node).
    pub fn reaches(&self, p: Id, q: Id) -> bool {
        self.0.iter().find(|(x, _)| *x == p).is_some_and(|(_, r)| r.contains(&q))
    }
}

/// The SCCs of `n` (in id order of their least member), each in id order.
pub fn sccs(n: &[Id], r: &Reach) -> Vec<Vec<Id>> {
    let mut acc: Vec<Vec<Id>> = Vec::new();
    for &p in n {
        if acc.iter().any(|c| c.contains(&p)) {
            continue;
        }
        acc.push(n.iter().copied().filter(|&q| q == p || (r.reaches(p, q) && r.reaches(q, p))).collect());
    }
    acc
}

/// For each SCC, the SCCs it depends on (by index), with whether through a `not`.
fn comp_deps(c: &[Vec<Id>], e: &[Edge]) -> Vec<Vec<(usize, bool)>> {
    c.iter()
        .map(|comp| {
            e.iter()
                .filter(|(a, b, _)| comp.contains(a) && !comp.contains(b))
                .map(|(_, b, n)| (c.iter().position(|x| x.contains(b)).unwrap_or(c.len()), *n))
                .collect()
        })
        .collect()
}

/// Longest weighted paths in the SCC DAG by `fuel` rounds of relaxation.
fn relax(d: &[Vec<(usize, bool)>], w: impl Fn(bool) -> usize, fuel: usize, mut l: Vec<usize>) -> Vec<usize> {
    for _ in 0..fuel {
        l = d
            .iter()
            .map(|ds| ds.iter().fold(0, |m, &(j, n)| m.max(l.get(j).copied().unwrap_or(0) + w(n))))
            .collect();
    }
    l
}

/// Strata of SCCs in evaluation order: an SCC's stratum is the most
/// negations on a dependency path below it; within a stratum, an SCC comes
/// after the SCCs it depends on (by height, then by least id).
pub fn strata_of(c: &[Vec<Id>], e: &[Edge]) -> Vec<Vec<Vec<Id>>> {
    let d = comp_deps(c, e);
    let lv = relax(&d, |n| n as usize, c.len() + 1, vec![0; c.len()]);
    let ht = relax(&d, |_| 1, c.len() + 1, vec![0; c.len()]);
    let mut order: Vec<usize> = (0..c.len()).collect();
    order.sort_by_key(|&i| (ht[i], i));
    let max_l = lv.iter().copied().max().unwrap_or(0);
    (0..=max_l)
        .map(|l| order.iter().filter(|&&i| lv[i] == l).map(|&i| c[i].clone()).collect::<Vec<_>>())
        .filter(|s| !s.is_empty())
        .collect()
}

/// Breadth-first search for a path to `target`; `frontier` holds reversed paths.
fn bfs_path(e: &[Edge], target: Id, fuel: usize, mut seen: Vec<Id>, mut frontier: Vec<Vec<Id>>) -> Option<Vec<Id>> {
    for _ in 0..fuel {
        if let Some(p) = frontier.iter().find(|p| p.first() == Some(&target)) {
            return Some(p.iter().rev().copied().collect());
        }
        let mut next: Vec<Vec<Id>> = Vec::new();
        for path in &frontier {
            let head = path.first().copied().unwrap_or(Id(0));
            for q in succs(e, head) {
                if !seen.contains(&q) {
                    seen.push(q);
                    let mut np = vec![q];
                    np.extend_from_slice(path);
                    next.push(np);
                }
            }
        }
        if next.is_empty() {
            return None;
        }
        frontier = next;
    }
    None
}

/// The negative cycle through the negative edge `a → b`: `a`, then a shortest
/// path from `b` back to (but excluding) `a`.
pub fn neg_cycle(e: &[Edge], fuel: usize, a: Id, b: Id) -> Vec<Id> {
    match bfs_path(e, a, fuel, vec![b], vec![vec![b]]) {
        Some(mut path) => {
            path.pop();
            let mut c = vec![a];
            c.extend(path);
            c
        }
        None => vec![a, b],
    }
}

/// The first negative edge inside a cycle, as its negative cycle (in cycle
/// order, starting at the Caller of the negated edge).
pub fn first_neg_cycle(e: &[Edge], n: &[Id], r: &Reach) -> Option<Vec<Id>> {
    e.iter()
        .find(|(a, b, neg)| *neg && (a == b || r.reaches(*b, *a)))
        .map(|&(a, b, _)| neg_cycle(e, n.len() + 1, a, b))
}

/// The strata of SCCs in evaluation order, or the predicates of a negative cycle.
// @tg: implements:: [[openspec:reasoning#Stratification]]
pub fn stratify(p: &[DClause]) -> Result<Vec<Vec<Vec<Id>>>, Vec<Id>> {
    let e = edges(p);
    let n = nodes(p);
    let r = Reach::new(&e, &n);
    match first_neg_cycle(&e, &n, &r) {
        Some(c) => Err(c),
        None => Ok(strata_of(&sccs(&n, &r), &e)),
    }
}

/// The index of the stratum that holds `p`.
pub fn stratum_of(s: &[Vec<Vec<Id>>], p: Id) -> Option<usize> {
    s.iter().position(|st| st.iter().any(|c| c.contains(&p)))
}

#[cfg(test)]
mod tests {
    use super::super::fragment::tests::*;
    use super::*;
    use crate::query::{Clause, Goal, Slot, Term};

    // @tg: verifies:: [[openspec:reasoning#Stratification#Negation on a lower stratum]] {level: unit}
    #[test]
    fn negation_on_a_lower_stratum() {
        // `knows_someone X :- knows X Y.` and `lonely X :- person X, not (knows_someone X).`
        let p = lower_all(&[
            cl(KNOWS_SOMEONE, vec![v(0)], vec![link(KNOWS, Slot::Var(0), Slot::Var(1))]),
            cl(
                LONELY,
                vec![v(0)],
                vec![
                    call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(PERSON)]),
                    Goal::Not(vec![call(KNOWS_SOMEONE, vec![v(0)])]),
                ],
            ),
        ]);
        let s = stratify(&p).unwrap();
        assert!(stratum_of(&s, KNOWS_SOMEONE).unwrap() < stratum_of(&s, LONELY).unwrap());
    }

    fn win_c() -> Clause {
        cl(
            WIN,
            vec![v(0)],
            vec![link(MOVE, Slot::Var(0), Slot::Var(1)), Goal::Not(vec![call(WIN, vec![v(1)])])],
        )
    }

    // @tg: verifies:: [[openspec:reasoning#Stratification#Negative cycle]] {level: unit}
    #[test]
    fn negative_cycle() {
        assert_eq!(stratify(&lower_all(&[win_c()])), Err(vec![WIN]));
    }

    #[test]
    fn more_strata() {
        // a negative cycle through two predicates, found through `;` and `M |- G` bodies
        let p = lower_all(&[
            cl(
                P,
                vec![v(0)],
                vec![call(R, vec![v(0)]), Goal::Or(vec![Goal::Not(vec![call(Q, vec![v(0)])])], vec![])],
            ),
            cl(Q, vec![v(0)], vec![call(R, vec![v(1)]), Goal::Within(Slot::Var(1), vec![call(P, vec![v(0)])])]),
        ]);
        assert_eq!(stratify(&p), Err(vec![P, Q]));
        // positive recursion is one SCC in one stratum
        assert_eq!(stratify(&lower_all(&[reach1(), reach2()])), Ok(vec![vec![vec![REACH]]]));
        // after the leaf it Calls
        let p = lower_all(&[
            cl(P, vec![v(0)], vec![call(Q, vec![v(0)])]),
            cl(Q, vec![v(0)], vec![call(P, vec![v(0)]), call(R, vec![v(0)])]),
        ]);
        assert_eq!(stratify(&p), Ok(vec![vec![vec![R], vec![P, Q]]]));
    }

    #[test]
    fn longer_negative_cycle_in_cycle_order() {
        // p :- not q.  q :- r.  r :- p.  The cycle starts at p, the Caller of the negated edge.
        let p = lower_all(&[
            cl(P, vec![v(0)], vec![call(R, vec![v(0)]), Goal::Not(vec![call(Q, vec![v(0)])])]),
            cl(Q, vec![v(0)], vec![call(KNOWS, vec![v(0)])]),
            cl(KNOWS, vec![v(0)], vec![call(P, vec![v(0)])]),
        ]);
        assert_eq!(stratify(&p), Err(vec![P, Q, KNOWS]));
        // two strata, by negation depth: r below p
        let p = lower_all(&[cl(P, vec![v(0)], vec![call(Q, vec![v(0)]), Goal::Not(vec![call(R, vec![v(0)])])])]);
        assert_eq!(stratify(&p), Ok(vec![vec![vec![Q], vec![R]], vec![vec![P]]]));
    }
}
