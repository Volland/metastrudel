#!/usr/bin/env bash
# Fails if the number of `sorry` in lean/Metastrudel grew past lean/.sorry-baseline,
# @tg: implements:: [[openspec:reasoning#Open proofs are tracked]]
# @tg: verifies:: [[openspec:reasoning#Open proofs are tracked#The sorry count cannot grow unnoticed]] {level: unit}
# or if any `axiom` is declared there (ADR 0020: Axioms.lean stays empty).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
src="${SORRY_COUNT_SRC:-$root/lean/Metastrudel}"
baseline="$(tr -d '[:space:]' < "${SORRY_COUNT_BASELINE:-$root/lean/.sorry-baseline}")"
count="$( (grep -rwo --include='*.lean' 'sorry' "$src" || true) | wc -l | tr -d ' ')"
status=0
if grep -rnE --include='*.lean' '^[[:space:]]*(private |protected |noncomputable )*axiom[[:space:]]' "$src"; then
  echo "error: axiom found in lean/Metastrudel (ADR 0020 forbids new axioms)" >&2
  status=1
fi
echo "sorry count: $count (baseline $baseline)"
if [ "$count" -gt "$baseline" ]; then
  echo "error: sorry count grew from $baseline to $count" >&2
  status=1
fi
exit $status
