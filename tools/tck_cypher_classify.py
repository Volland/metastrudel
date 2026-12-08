#!/usr/bin/env python3
"""Derive the openCypher TCK conformance manifest (design D10) from the rules, before any run.

Usage: tck_cypher_classify.py <corpus.json> <static.tsv> <manifest.json> [reviews.json]

`static.tsv` holds what the front-end decides without evaluating (`skipped` by the test-only loader or the
harness, `rejected` by the compiler), written by `CONF_MODE=static cargo test --test cypher_conformance`.
Rules, first match wins:
 1 update              the scenario checks side effects (a write query)
 2 unsupported-construct   the scenario expects a TCK error other than UndefinedVariable (the front-end's error
                       kinds are its own, spec Compile errors); or the compiler rejects the query
 3 unsupported-literal / setup-not-loadable   the loader or an expected cell cannot be represented
 4 unknown-name        compilation fails with unknown-name (a label, type or key no data names)
 5 bag                 the expected rows repeat (answers are sets)
 6 pass
`reviews.json` maps a test id to {status, reason?, note}: a classification changed by review after a run
contradicted the rule.
"""
import json, sys, collections

ADR = {"bag": "0067", "unknown-name": "0041", "mixed-type-order": "0068", "ne-two-valued": "0068",
       "multi-valued-property": "0066", "promotion": "0068"}


def main(corpus, static, out, reviews_path=None):
    tests = json.load(open(corpus))["tests"]
    st = {}
    for line in open(static).read().splitlines():
        k, i, d = (line.split("\t") + [""])[:3]
        st[i] = (k, d)
    reviews = json.load(open(reviews_path)) if reviews_path else {}
    manifest, pins = [], collections.defaultdict(collections.Counter)
    for t in tests:
        i = t["id"]
        k, d = st.get(i, ("", ""))
        rows = t["expected"].get("rows", [])
        canon = [json.dumps(r, sort_keys=True) for r in rows]

        def put(status, reason=None, detail=None):
            if i in reviews:
                r = reviews[i]
                status, reason, detail = r["status"], r.get("reason"), r["note"]
            e = {"test": i, "group": t["group"], "status": status}
            if reason:
                e["reason"] = reason
            if status == "deviation":
                e["adr"] = ADR[reason]
            if detail:
                e["detail"] = detail
            manifest.append(e)
            pins[e["group"]][status] += 1
            pins[e["group"]]["tests"] += 1

        if t["writes"]:
            put("excluded", "update")
        elif k == "skipped" and d.startswith("TCK error"):
            put("excluded", "unsupported-construct", d)
        elif k == "skipped" and d.startswith("update"):
            put("excluded", "update")
        elif k == "skipped":
            put("excluded", "unsupported-literal" if d.startswith("unsupported-literal") else "setup-not-loadable", d)
        elif k == "rejected" and d.startswith("unknown-name"):
            put("deviation", "unknown-name", d.split(":")[0])
        elif k == "rejected":
            put("excluded", "unsupported-construct", d.split(":")[0])
        elif len(canon) != len(set(canon)):
            put("deviation", "bag")
        else:
            put("pass")
    json.dump({"rules": 1, "pins": {k: dict(v) for k, v in sorted(pins.items())}, "tests": manifest},
              open(out, "w"), indent=1, sort_keys=True)
    print(collections.Counter((m["status"], m.get("reason")) for m in manifest))


main(*sys.argv[1:5])
