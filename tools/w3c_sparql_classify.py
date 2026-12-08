#!/usr/bin/env python3
"""Derive the W3C SPARQL conformance manifest (design D10) from the rules, before any run.

Usage: w3c_sparql_classify.py <corpus.json> <static.tsv> <manifest.json> [reviews.json]

`reviews.json` maps a test id to {status, reason?, note}: a classification changed by review after a run contradicted
the rule (never by an automatic update).

`static.tsv` holds what the front-end decides without evaluating: per test `skipped` (the test-only
loader cannot represent the data) or `rejected` (compilation fails), one line `kind<TAB>id<TAB>detail`
as written by `CONF_MODE=static cargo test --test sparql_conformance`. Rules, first match wins:
 1 result-format      csv/tsv/json result tests, expected results that are not bindings or a boolean
 2 dataset-clause     the query has FROM / FROM NAMED
 3 unsupported-literal / setup-not-loadable   the loader skips the test
 4 unsupported-construct   the compiler rejects the query as `unsupported`; or the group is outside the subset
 5 unknown-name       compilation fails with unknown-name (a query IRI no data names)
 6 bag                the expected rows repeat (answers are sets)
 7 nested-graph       a GRAPH group inside a GRAPH group (scopes do not accumulate)
 8 promotion          groups type-promotion, open-world, expr-equals
 9 mixed-type-order   sort and solution-seq whose data mixes Primitives
10 pass
"""
import json, re, sys, collections

ADR = {"promotion": "0068", "ne-two-valued": "0068", "mixed-type-order": "0068", "bag": "0067",
       "typing-predicate": "0066", "subtype-predicate": "0090", "not-well-designed": "0069",
       "multi-valued-property": "0066", "nested-graph": "0046", "unknown-name": "0041"}
GROUP_UNSUPPORTED = {"aggregates", "bind", "bindings", "construct", "functions", "grouping",
                     "project-expression", "subquery", "service"}
GROUP_PROMOTION = {"type-promotion", "open-world", "expr-equals"}
XSD = "http://www.w3.org/2001/XMLSchema#"

def prim(t):
    if t["t"] != "lit": return None
    dt = t.get("dt")
    return {None: "str", XSD + "string": "str", XSD + "integer": "int", XSD + "decimal": "dec",
            XSD + "boolean": "bool"}.get(dt, dt)

def nested_graph(q):
    q = re.sub(r"#[^\n]*", "", q)
    q = re.sub(r'"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'', '""', q)
    depth, stack, toks = 0, [], re.finditer(r"\bGRAPH\b|[{}]", q, re.I)
    pending = False
    for m in toks:
        s = m.group(0)
        if s.upper() == "GRAPH":
            if any(stack): return True
            pending = True
        elif s == "{":
            stack.append(pending); pending = False
        else:
            if stack: stack.pop()
    return False

def main(corpus, static, out):
    tests = json.load(open(corpus))["tests"]
    st = {}
    for line in open(static).read().splitlines():
        k, i, d = (line.split("\t") + [""])[:3]
        st[i] = (k, d)
    reviews = json.load(open(sys.argv[4])) if len(sys.argv) > 4 else {}
    manifest, pins = [], collections.defaultdict(lambda: collections.Counter())
    for t in tests:
        i, g, exp = t["id"], t["group"], t["expected"]
        k, d = st.get(i, ("", ""))
        rows = exp.get("rows", [])
        canon = [json.dumps(r, sort_keys=True) for r in rows]
        def put(status, reason=None, detail=None):
            if i in reviews:
                r = reviews[i]; status, reason, detail = r["status"], r.get("reason"), r["note"]
            e = {"test": i, "group": f"{t['suite']}/{g}", "status": status}
            if reason: e["reason"] = reason
            if status == "deviation": e["adr"] = ADR[reason]
            if detail: e["detail"] = detail
            manifest.append(e); pins[e["group"]][status] += 1; pins[e["group"]]["tests"] += 1
        if t["kind"] == "CSVResultFormatTest" or g in ("csv-tsv-res", "json-res") or exp["kind"] not in ("bindings", "boolean"):
            if exp["kind"] == "graph": put("excluded", "unsupported-construct", "CONSTRUCT or DESCRIBE result")
            else: put("excluded", "result-format")
        elif t["dataClause"]: put("excluded", "dataset-clause")
        elif k == "skipped":
            put("excluded", "unsupported-literal" if d.startswith("UnsupportedLiteral") else "setup-not-loadable", d)
        elif k == "rejected" and d.startswith("unsupported"):
            put("excluded", "unsupported-construct", d.split(":")[0].replace("unsupported", "").strip() or None)
        elif g in GROUP_UNSUPPORTED: put("excluded", "unsupported-construct", f"group {g}")
        elif k == "rejected" and d.startswith("unknown-name"): put("deviation", "unknown-name", d.split(":")[0])
        elif k == "rejected": put("excluded", "unsupported-construct", d)
        elif len(canon) != len(set(canon)): put("deviation", "bag")
        elif nested_graph(t["query"]): put("deviation", "nested-graph")
        elif g in GROUP_PROMOTION: put("deviation", "promotion", f"group {g}")
        elif g in ("sort", "solution-seq") and len({prim(x) for tr in (t["default"] + [x for v in t["named"].values() for x in v]) for x in [tr[2]] if prim(x)}) > 1:
            put("deviation", "mixed-type-order")
        else: put("pass")
    json.dump({"rules": 1, "pins": {k: dict(v) for k, v in sorted(pins.items())}, "tests": manifest},
              open(out, "w"), indent=1, sort_keys=True)
    c = collections.Counter(m["status"] for m in manifest); print(dict(c), len(manifest))
    print(collections.Counter((m["status"], m.get("reason")) for m in manifest))

main(*sys.argv[1:4])
