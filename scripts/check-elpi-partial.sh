#!/usr/bin/env bash
# The Lean shells of the lean-elpi reasoner use no partial accessor (add-reasoning task 6.7,
# `reasoning#Lean shells have no partial accessors`): a file under `lean/Metastrudel/Elpi/` may not
# use `panic!`, `get!` (`xs.get! i`, `s.get!`), `[i]!` indexing or `.fromUTF8!` and the other
# `!`-suffixed accessors that panic on bad input. A panic in Lean aborts the process, which no
# Rust caller can catch, so the shells decode with total functions and answer an error.
# Usage: scripts/check-elpi-partial.sh [directory]   (default lean/Metastrudel/Elpi)
# @tg: implements:: [[openspec:reasoning#Lean shells have no partial accessors]]
# @tg: verifies:: [[openspec:reasoning#Lean shells have no partial accessors#No partial accessors in the shells]] {level: unit}
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="${1:-$root/lean/Metastrudel/Elpi}"
status=0
# comments (`--` to the end of the line) do not count
pattern='panic!|\bget!|\[[^]]*\]!|\b(head|tail|back|getLast|get|fromUTF8|toNat|find|extract)!'
while IFS= read -r hit; do
  code="${hit#*:*:}"
  code="${code%%--*}"
  if grep -qE "$pattern" <<<"$code"; then
    echo "error: ${hit%%:*}:${hit#*:}: a partial accessor in a Lean shell" >&2
    status=1
  fi
done < <(grep -rnE --include='*.lean' "$pattern" "$dir" || true)
if [ "$status" -eq 0 ]; then
  echo "ok: no partial accessor under $(basename "$dir")"
fi
exit "$status"
