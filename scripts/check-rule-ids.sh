#!/usr/bin/env bash
# The Lean RuleId names must equal the <rule id> set of tg.md/kernel-invariants.md,
# minus the rules that are not violation rules.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
doc=$(grep -o '<rule id="[a-z-]*"' "$root/tg.md/kernel-invariants.md" | sed 's/<rule id="//; s/"//' |
  grep -vxE 'delta-set|violations|cascade|layer-fn|prelude-table|q-vocab-table' | sort)
lean=$(sed -n '/^def RuleId.name/,/^$/p' "$root/lean/Metastrudel/Graph.lean" | grep -o '=> "[a-z-]*"' |
  sed 's/=> "//; s/"//' | sort)
fail=0
if [ "$doc" = "$lean" ]; then echo "rule ids agree ($(echo "$doc" | wc -l | tr -d ' ') rules)"
else echo "rule ids differ:"; diff <(echo "$doc") <(echo "$lean") || true; fail=1; fi
# the checker rule ids of category tx: the Lean CheckerRuleId names equal the table in typing-rules.md
tdoc=$(sed -n '/^## Category tx/,$p' "$root/tg.md/typing-rules.md" | grep -o '^| `[a-z-]*` ' |
  sed 's/| `//; s/` //' | sort)
tlean=$(sed -n '/^def CheckerRuleId.name/,/^$/p' "$root/lean/Metastrudel/Graph.lean" | grep -o '"[a-z-]*"' |
  sed 's/"//g' | sort)
if [ "$tdoc" = "$tlean" ]; then echo "checker rule ids agree ($(echo "$tdoc" | wc -l | tr -d ' ') rules)"
else echo "checker rule ids differ:"; diff <(echo "$tdoc") <(echo "$tlean") || true; fail=1; fi
exit $fail
