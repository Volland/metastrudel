#!/usr/bin/env python3
"""Normalise the vendored W3C SPARQL query-evaluation tests into one JSON corpus.

Dev-time tool (needs `rdflib`); the Rust conformance job reads only the JSON it writes.
Usage: w3c_sparql_prep.py <vendored dir> <output.json>
The vendored dir holds `sparql10/` (data-r2) and `sparql11/` (data-sparql11) with their manifests.
"""
import json, re, sys, os, xml.etree.ElementTree as ET
from rdflib import Graph, Dataset, URIRef, BNode, Literal, Namespace, RDF
from rdflib.collection import Collection

MF = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#")
QT = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-query#")
RS = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/result-set#")
BASES = {"sparql10": "http://www.w3.org/2001/sw/DataAccess/tests/data-r2/",
         "sparql11": "http://www.w3.org/2009/sparql/docs/tests/data-sparql11/"}

def term(t):
    if isinstance(t, URIRef): return {"t": "iri", "v": str(t)}
    if isinstance(t, BNode): return {"t": "bnode", "v": str(t)}
    d = {"t": "lit", "v": str(t)}
    if t.language: d["lang"] = t.language
    if t.datatype: d["dt"] = str(t.datatype)
    return d

def load_graph(path, base):
    g = Graph()
    fmt = {".ttl": "turtle", ".rdf": "xml", ".nt": "nt", ".n3": "n3"}.get(os.path.splitext(path)[1])
    g.parse(path, format=fmt, publicID=base)
    return [[term(s), term(p), term(o)] for s, p, o in g]

def xml_term(el):
    tag = el.tag.split('}')[1]
    if tag == "uri": return {"t": "iri", "v": el.text or ""}
    if tag == "bnode": return {"t": "bnode", "v": el.text or ""}
    d = {"t": "lit", "v": el.text or ""}
    for k, v in el.attrib.items():
        if k.endswith("lang"): d["lang"] = v
        if k == "datatype": d["dt"] = v
    return d

def read_srx(path):
    root = ET.parse(path).getroot()
    ns = "{http://www.w3.org/2005/sparql-results#}"
    b = root.find(ns + "boolean")
    if b is not None: return {"kind": "boolean", "value": b.text.strip() == "true"}
    vars_ = [v.attrib["name"] for v in root.find(ns + "head").findall(ns + "variable")]
    rows = []
    for r in root.find(ns + "results").findall(ns + "result"):
        row = {}
        for bd in r.findall(ns + "binding"):
            row[bd.attrib["name"]] = xml_term(list(bd)[0])
        rows.append(row)
    return {"kind": "bindings", "vars": vars_, "rows": rows}

def read_srj(path):
    j = json.load(open(path))
    if "boolean" in j: return {"kind": "boolean", "value": j["boolean"]}
    def t(b):
        d = {"uri": "iri", "bnode": "bnode", "literal": "lit", "typed-literal": "lit"}[b["type"]]
        o = {"t": d, "v": b["value"]}
        if "xml:lang" in b: o["lang"] = b["xml:lang"]
        if "datatype" in b: o["dt"] = b["datatype"]
        return o
    return {"kind": "bindings", "vars": j["head"]["vars"],
            "rows": [{k: t(v) for k, v in r.items()} for r in j["results"]["bindings"]]}

def read_rs(path, base):
    g = Graph(); g.parse(path, format="turtle" if path.endswith(".ttl") else "xml", publicID=base)
    rs = next(g.subjects(RDF.type, RS.ResultSet), None)
    if rs is None:
        return {"kind": "graph", "triples": [[term(s), term(p), term(o)] for s, p, o in g]}
    b = g.value(rs, RS.boolean)
    if b is not None: return {"kind": "boolean", "value": str(b) == "true"}
    vars_ = [str(v) for v in g.objects(rs, RS.resultVariable)]
    rows = []
    for sol in g.objects(rs, RS.solution):
        row = {}
        for bd in g.objects(sol, RS.binding):
            row[str(g.value(bd, RS.variable))] = term(g.value(bd, RS.value))
        rows.append(row)
    return {"kind": "bindings", "vars": vars_, "rows": rows}

def read_result(path, base):
    ext = os.path.splitext(path)[1]
    if ext == ".srx": return read_srx(path)
    if ext == ".srj": return read_srj(path)
    if ext in (".ttl", ".rdf"): return read_rs(path, base)
    return {"kind": "unsupported", "ext": ext}

def manifests(path, seen):
    path = os.path.abspath(path)
    if path in seen or not os.path.exists(path): return
    seen.add(path)
    g = Graph(); g.parse(path, format="turtle", publicID="file://" + path)
    yield path, g
    for m in g.subjects(RDF.type, MF.Manifest):
        for inc in g.objects(m, MF.include):
            for x in Collection(g, inc):
                yield from manifests(str(x)[len("file://"):], seen)

def main(root, out):
    root = os.path.abspath(root)
    tests = []
    seen = set()
    for suite in ("sparql10", "sparql11"):
        top = {"sparql10": "manifest.ttl", "sparql11": "manifest-sparql11-query.ttl"}[suite]
        tops = [os.path.join(root, suite, top)]
        if suite == "sparql11": tops.append(os.path.join(root, suite, "manifest-sparql11-results.ttl"))
        for t in tops:
            for mpath, g in manifests(t, seen):
                group = os.path.basename(os.path.dirname(mpath))
                mdir = os.path.dirname(mpath)
                for m in g.subjects(RDF.type, MF.Manifest):
                    ents = g.value(m, MF.entries)
                    if ents is None: continue
                    for e in Collection(g, ents):
                        types = {str(x).split("#")[1] for x in g.objects(e, RDF.type)}
                        kind = next(iter(types & {"QueryEvaluationTest", "CSVResultFormatTest"}), None)
                        if kind is None: continue
                        act = g.value(e, MF.action)
                        rel = lambda u: os.path.relpath(str(u)[len("file://"):], root)
                        qpath = str(g.value(act, QT.query))[len("file://"):]
                        query = open(qpath, encoding="utf-8").read()
                        datas = [str(x)[len("file://"):] for x in g.objects(act, QT.data)]
                        graphs = [str(x)[len("file://"):] for x in g.objects(act, QT.graphData)]
                        resf = g.value(e, MF.result)
                        tid = f"{suite}/{group}/{str(e).split('#')[-1]}"
                        entry = {"id": tid, "suite": suite, "group": group,
                                 "name": str(g.value(e, MF.name) or ""), "kind": kind,
                                 "queryFile": os.path.relpath(qpath, root), "query": query,
                                 "ordered": bool(re.search(r"\border\s+by\b", query, re.I)),
                                 "dataClause": bool(re.search(r"\bfrom\s+(named\s+)?[<\w:]", re.sub(r"#[^\n]*", "", query), re.I)),
                                 "loadErrors": []}
                        base = lambda p: BASES[suite] + os.path.relpath(p, os.path.join(root, suite))
                        def safe(p):
                            try: return load_graph(p, base(p))
                            except Exception as ex:
                                entry["loadErrors"].append(f"{os.path.basename(p)}: {type(ex).__name__}")
                                return []
                        entry["default"] = [t for p in datas for t in safe(p)]
                        entry["dataFiles"] = [os.path.relpath(p, root) for p in datas]
                        entry["named"] = {base(p): safe(p) for p in graphs}
                        entry["graphFiles"] = [os.path.relpath(p, root) for p in graphs]
                        entry["queryBase"] = base(qpath)
                        if resf is not None:
                            rp = str(resf)[len("file://"):]
                            entry["resultFile"] = os.path.relpath(rp, root)
                            try: entry["expected"] = read_result(rp, base(rp))
                            except Exception as ex:
                                entry["expected"] = {"kind": "unsupported", "error": f"{type(ex).__name__}"}
                        else:
                            entry["expected"] = {"kind": "unsupported", "error": "no result"}
                        tests.append(entry)
    tests.sort(key=lambda t: t["id"])
    json.dump({"tests": tests}, open(out, "w"), indent=1, sort_keys=True)
    print(len(tests), "tests")

main(sys.argv[1], sys.argv[2])
