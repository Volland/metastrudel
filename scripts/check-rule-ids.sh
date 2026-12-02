#!/usr/bin/env bash
# The Lean RuleId names must equal the <rule id> set of tg.md/kernel-invariants.md,
# minus the rules that are not violation rules.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
doc=$(grep -o '<rule id="[a-z-]*"' "$root/tg.md/kernel-invariants.md" | sed 's/<rule id="//; s/"//' |
  grep -vxE 'delta-set|violations|cascade|layer-fn|prelude-table|q-vocab-table' | sort)
lean=$(sed -n '/^def RuleId.name/,/^$/p' "$root/lean/Metastrudel/Graph.lean" | grep -o '=> "[a-z-]*"' |
  sed 's/=> "//; s/"//' | sort)
if [ "$doc" = "$lean" ]; then echo "rule ids agree ($(echo "$doc" | wc -l | tr -d ' ') rules)"; exit 0; fi
echo "rule ids differ:"; diff <(echo "$doc") <(echo "$lean") || true; exit 1
