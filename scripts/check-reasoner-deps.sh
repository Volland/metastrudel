#!/usr/bin/env bash
# The reasoning crates depend only on the core (add-reasoning task 4.4,
# `constraints#Crate dependency rule`): the dependency tree of each reasoner
# holds no workspace crate but metastrudel-core (and, for lean-elpi,
# metastrudel-lean-sys and the codec crate, which depends on those two only and
# frames the bytes of the solve calls), so no store crate, no query crate and not the other
# reasoner. Normal and build dependencies are checked; a test may still use a
# store as a dev-dependency.
# metastrudel-reason-elpi is gated (add-reasoning section 6): while it does
# not exist the script says so and checks the Datalog reasoner alone.
# The front-end crate (add-query-frontends task 1.1, design D2) depends only on
# metastrudel-core, metastrudel-codec and metastrudel-lean-sys.
# Usage: scripts/check-reasoner-deps.sh
# @tg: verifies:: [[openspec:reasoning#Reasoning crates depend only on the core#Reasoning crates stay apart]] {level: integration}
set -euo pipefail
cd "$(dirname "$0")/.."

members=$(cargo metadata --no-deps --format-version 1 --offline 2>/dev/null ||
  cargo metadata --no-deps --format-version 1)

status=0
check() {
  local crate=$1 required=$2
  shift 2
  local allowed=("$crate" "$@")
  if ! grep -q "\"name\":\"$crate\"" <<<"$members"; then
    if [ "$required" = required ]; then
      echo "FAIL: $crate is not a workspace member" >&2
      status=1
    else
      echo "skip: $crate does not exist yet (gated)"
    fi
    return
  fi
  local deps bad=()
  deps=$(cargo tree -p "$crate" -e normal,build --prefix none --format '{p}' |
    awk '{print $1}' | grep '^metastrudel' | sort -u)
  for d in $deps; do
    local ok=0
    for a in "${allowed[@]}"; do
      [ "$d" = "$a" ] && ok=1
    done
    [ $ok = 1 ] || bad+=("$d")
  done
  if [ ${#bad[@]} -gt 0 ]; then
    echo "FAIL: $crate depends on ${bad[*]} (allowed: ${allowed[*]:1})" >&2
    status=1
  else
    echo "ok: $crate depends on $(echo "$deps" | grep -vx "$crate" | tr '\n' ' ')"
  fi
}

check metastrudel-reason-datalog required metastrudel-core
check metastrudel-reason-elpi gated metastrudel-core metastrudel-codec metastrudel-lean-sys
check metastrudel-frontends required metastrudel-core metastrudel-codec metastrudel-lean-sys
exit $status
