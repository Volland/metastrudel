#!/usr/bin/env bash
# The sorry count cannot grow unnoticed, and an axiom is refused (add-reasoning-proofs, requirement
# `reasoning#Open proofs are tracked`): run `sorry-count.sh` over a scratch tree.
# @tg: verifies:: [[openspec:reasoning#Open proofs are tracked#The sorry count cannot grow unnoticed]] {level: unit}
# @tg: verifies:: [[openspec:reasoning#Open proofs are tracked#An axiom is refused]] {level: unit}
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/src"
echo 1 > "$t/baseline"
run() { SORRY_COUNT_SRC="$t/src" SORRY_COUNT_BASELINE="$t/baseline" "$root/scripts/sorry-count.sh"; }
printf 'theorem a : True := sorry\n' > "$t/src/A.lean"
run >/dev/null 2>&1 || { echo "FAIL: a count at the baseline must pass" >&2; exit 1; }
printf 'theorem b : True := sorry\n' > "$t/src/B.lean"
if run >/dev/null 2>&1; then echo "FAIL: a count above the baseline must fail" >&2; exit 1; fi
rm "$t/src/B.lean"
printf 'axiom bad : False\n' > "$t/src/C.lean"
if run >/dev/null 2>&1; then echo "FAIL: an axiom must fail" >&2; exit 1; fi
echo "ok: the sorry count and axiom checks fail where they must"
