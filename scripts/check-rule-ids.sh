#!/usr/bin/env bash
# The Lean RuleId names must equal the <rule id> set of tg.md/kernel-invariants.md,
# minus the rules that are not violation rules.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
doc=$(grep -o '<rule id="[a-z-]*"' "$root/tg.md/kernel-invariants.md" | sed 's/<rule id="//; s/"//' |
  grep -vxE 'delta-set|violations|cascade|layer-fn|prelude-table|q-vocab-table|chk-vocab-table' | sort)
lean=$(sed -n '/^def RuleId.name/,/^$/p' "$root/lean/Metastrudel/Graph.lean" | grep -o '=> "[a-z-]*"' |
  sed 's/=> "//; s/"//' | sort)
# The tx rule ids of tg.md/typing-rules.md (category tx, first backticked list) equal TxRuleId.name.
txdoc=$(sed -n '/^## Category tx/,$p' "$root/tg.md/typing-rules.md" | grep -m1 '^`TxRuleId`' |
  grep -o '`[a-z]*-[a-z-]*`' | tr -d '`' | sort)
txlean=$(sed -n '/^def TxRuleId.name/,/^$/p' "$root/lean/Metastrudel/Graph.lean" | grep -o '=> "[a-z-]*"' |
  sed 's/=> "//; s/"//' | sort)
rc=0
if [ "$doc" != "$lean" ]; then echo "rule ids differ:"; diff <(echo "$doc") <(echo "$lean") || true; rc=1; fi
if [ "$txdoc" != "$txlean" ]; then echo "tx rule ids differ:"; diff <(echo "$txdoc") <(echo "$txlean") || true; rc=1; fi
if [ $rc = 0 ]; then echo "rule ids agree ($(echo "$doc" | wc -l | tr -d ' ') rules, $(echo "$txdoc" | wc -l | tr -d ' ') tx rules)"; fi
exit $rc
