## 1. Directive and export

- [ ] 1.1 Parse `#given <family> = <LeanFn>.` in `Elpi/LF/Check.lean`; reject `#given` for a syntax family or an unknown family, and reject constants that target a given family when exporting
- [ ] 1.2 `exportSource`: skip given families; `judgmentCtor` and `goalL` emit `<LeanFn>` applications
- [ ] 1.3 `ProofTerm`: record and list the leaves (given-family atoms in order of first use, without duplicates)
- [ ] 1.4 Certificate API: take `leaf : Atom → Option Lean.Expr`; `proofL` uses it at given-family atoms and fails, naming the atom, on `none`

## 2. Tests

- [ ] 2.1 `tests/LF/Given.lean`: one test per scenario of the three requirements
- [ ] 2.2 Byte-stability: export a signature with `#given` against two different definitions of the bound function; the outputs must be equal
- [ ] 2.3 Regression: every existing `lf_export` golden file is unchanged

## 3. Release

- [ ] 3.1 Component and change sections in `tg.md/`; a CHANGELOG entry naming `#given` and the `leaf` argument
- [ ] 3.2 Release (0.6.0, or with `add-sliced-host-predicates` in 0.5.0)
