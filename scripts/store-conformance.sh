#!/usr/bin/env bash
# The store contract on one store (add-persistent-stores 9.3, 11.4), as the
# `Store conformance` CI job runs it: `run_all` and the M3 query conformance
# suite on the in-memory store, `run_all_durable` with and without the fault
# layer on a durable store. A store requirement added to the conformance suite
# therefore fails every store that does not meet it.
# Usage: scripts/store-conformance.sh mem|redb|sqlite
# @tg: verifies:: [[openspec:persistence#Durable stores follow the store contract#New store requirement reaches every store]] {level: integration}
set -euo pipefail
case "${1:?usage: $0 mem|redb|sqlite}" in
  mem)
    cargo test -p metastrudel-store-mem --test conformance --test query_conformance
    ;;
  redb | sqlite)
    cargo test -p "metastrudel-store-$1" --features fault-injection
    cargo test -p "metastrudel-store-$1" --release
    ;;
  *)
    echo "unknown store $1" >&2
    exit 2
    ;;
esac
