#!/usr/bin/env bash
# The front-end conformance corpora (add-query-frontends 9.3), as the `Front-end conformance` CI job runs them:
# first the manifests must follow from the rules (design D10) without a hand edit, then both suites run and
# fail when a `pass` test fails, a `deviation` or `excluded` test passes, or a pinned count changes.
# Usage: scripts/frontend-conformance.sh
# @tg: verifies:: [[openspec:frontends#SPARQL conformance corpus#SPARQL manifest is enforced]] {level: integration}
# @tg: verifies:: [[openspec:frontends#Cypher conformance corpus#TCK manifest is enforced]] {level: integration}
# @tg: implements:: [[openspec:frontends#Conformance manifests follow fixed rules]]
set -euo pipefail
S=testvectors/frontends/sparql/w3c
T=testvectors/frontends/cypher/tck
python3 tools/w3c_sparql_classify.py "$S/corpus.json" "$S/static.tsv" "$S/manifest.json" "$S/reviews.json" >/dev/null
python3 tools/tck_cypher_classify.py "$T/corpus.json" "$T/static.tsv" "$T/manifest.json" "$T/reviews.json" >/dev/null
git diff --exit-code -- "$S/manifest.json" "$T/manifest.json" ||
  { echo "a manifest differs from what its rules derive: review it, never regenerate to make CI pass" >&2; exit 1; }
cargo test -p metastrudel-engine --release --test sparql_conformance --test cypher_conformance -- --nocapture
