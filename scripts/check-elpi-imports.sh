#!/usr/bin/env bash
# lean-elpi is reached only through `Elpi.Host` (add-reasoning task 6.1,
# `reasoning#lean-elpi runs in-process through Elpi.Host`): a file under
# `lean/Metastrudel/Elpi/` may import `Elpi.Host` or one of its submodules and no
# other module of the lean-elpi package (`Elpi.Runtime.Api`, `Elpi.Core.*`, ...).
# Modules of this package, `Metastrudel.Elpi.*`, are not lean-elpi modules.
# Usage: scripts/check-elpi-imports.sh [directory]   (default lean/Metastrudel/Elpi)
# @tg: verifies:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host#No engine internals]] {level: unit}
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dir="${1:-$root/lean/Metastrudel/Elpi}"
status=0
while IFS= read -r hit; do
  # hit is file:line:import Elpi.X (possibly several modules on one line)
  mods="${hit#*:*:import }"
  for m in $mods; do
    case "$m" in
      Elpi.Host | Elpi.Host.*) ;;
      *)
        echo "error: ${hit%%:*}: imports lean-elpi module $m, only Elpi.Host and its submodules are allowed" >&2
        status=1
        ;;
    esac
  done
done < <(grep -rnE --include='*.lean' '^import[[:space:]]+(.*[[:space:]])?Elpi([.[:space:]]|$)' "$dir" || true)
if [ "$status" -eq 0 ]; then
  echo "ok: lean-elpi is imported only through Elpi.Host"
fi
exit "$status"
