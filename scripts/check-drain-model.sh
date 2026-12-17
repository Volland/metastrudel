#!/usr/bin/env bash
# Model-check specs/tla/OfflineDrain.tla (add-certified-checking 8.6) with TLC.
# Set TLA2TOOLS to a tla2tools.jar, or the script fetches one into target/tla/.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
jar="${TLA2TOOLS:-$root/target/tla/tla2tools.jar}"
if [ ! -f "$jar" ]; then
  mkdir -p "$(dirname "$jar")"
  curl -sL -o "$jar" https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar
fi
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
cp "$root"/specs/tla/OfflineDrain.* "$work"/
cd "$work"
out=$(java -XX:+UseParallelGC -cp "$jar" tlc2.TLC -nowarning -deadlock -workers 4 -config OfflineDrain.cfg OfflineDrain.tla 2>&1) || true
echo "$out" | tail -4
echo "$out" | grep -q "No error has been found" || { echo "OfflineDrain: violation"; echo "$out" | grep -E "Error|violated" | head; exit 1; }
echo "OfflineDrain: no violation"
