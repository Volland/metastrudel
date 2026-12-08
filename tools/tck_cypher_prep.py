#!/usr/bin/env python3
"""Normalise the vendored openCypher TCK features into one JSON corpus (design D10).

Dev-time tool. Usage: tck_cypher_prep.py <vendored dir with features/ and graphs/> <output.json>

A scenario becomes {id, group, name, query, setup, expected, ...}. The setup `CREATE` statements are
parsed into a graph (nodes with labels and properties, relationships with a type and properties); a
statement outside that form, or a graph with a float, list or map property, is recorded in `setup.error`
and the test-only loader of the Rust job never sees it. Expected cells are normalised into
`{"int":n}`, `{"str":s}`, `{"bool":b}`, `{"null":1}`, `{"node":{labels,props}}`, `{"rel":{type,props}}`,
or `{"unsupported":kind}` for floats, lists, maps and paths.
"""
import json, os, re, sys

FEATURES = ["clauses/match", "clauses/match-where", "clauses/return", "clauses/return-orderby",
            "clauses/return-skip-limit", "clauses/union", "expressions/boolean",
            "expressions/comparison", "expressions/null"]


class Unsupported(Exception):
    def __init__(self, kind, detail=""):
        super().__init__(f"{kind}: {detail}")
        self.kind, self.detail = kind, detail


# ---- a tiny scanner shared by the CREATE parser and the expected-cell parser ----

class Sc:
    def __init__(self, s):
        self.s, self.i = s, 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i].isspace():
            self.i += 1

    def peek(self, t):
        self.ws()
        return self.s.startswith(t, self.i)

    def eat(self, t):
        if self.peek(t):
            self.i += len(t)
            return True
        return False

    def need(self, t):
        if not self.eat(t):
            raise Unsupported("syntax", f"expected {t!r} at {self.s[self.i:self.i+20]!r}")

    def ident(self):
        self.ws()
        m = re.compile(r"`([^`]*)`|([A-Za-z_][A-Za-z_0-9]*)").match(self.s, self.i)
        if not m:
            return None
        self.i = m.end()
        return m.group(1) if m.group(1) is not None else m.group(2)

    def end(self):
        self.ws()
        return self.i >= len(self.s)


def scalar(sc):
    """A property or result scalar: int, string, bool, null; float, list and map are unsupported."""
    sc.ws()
    s, i = sc.s, sc.i
    if s.startswith(("'", '"'), i):
        q = s[i]
        j, out = i + 1, ""
        while j < len(s) and s[j] != q:
            if s[j] == "\\" and j + 1 < len(s):
                out += {"n": "\n", "t": "\t"}.get(s[j + 1], s[j + 1])
                j += 2
            else:
                out += s[j]
                j += 1
        sc.i = j + 1
        return {"str": out}
    m = re.compile(r"-?\d+(\.\d+)?([eE][-+]?\d+)?").match(s, i)
    if m:
        sc.i = m.end()
        if m.group(1) or m.group(2):
            return {"unsupported": "float"}
        return {"int": int(m.group(0))}
    for word, val in (("true", {"bool": True}), ("false", {"bool": False}), ("null", {"null": 1})):
        if re.compile(word + r"\b", re.I).match(s, i):
            sc.i = i + len(word)
            return val
    if s.startswith("[", i) or s.startswith("{", i):
        depth, j = 0, i
        while j < len(s):
            if s[j] in "[{":
                depth += 1
            elif s[j] in "]}":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        sc.i = j + 1
        return {"unsupported": "list" if s[i] == "[" else "map"}
    if re.compile(r"[-+]?(NaN|Inf)", re.I).match(s, i):
        sc.i = re.compile(r"[-+]?(NaN|Inf)\w*", re.I).match(s, i).end()
        return {"unsupported": "float"}
    raise Unsupported("syntax", f"scalar at {s[i:i+20]!r}")


def props(sc):
    out = {}
    if sc.eat("{"):
        if not sc.eat("}"):
            while True:
                k = sc.ident()
                if k is None:
                    raise Unsupported("syntax", "property key")
                sc.need(":")
                out[k] = scalar(sc)
                if sc.eat("}"):
                    break
                sc.need(",")
    return out


def node_pat(sc):
    sc.need("(")
    var = sc.ident()
    labels = []
    while sc.eat(":"):
        labels.append(sc.ident())
    p = props(sc)
    sc.need(")")
    return var, labels, p


def rel_pat(sc):
    incoming = sc.eat("<-")
    if not incoming:
        sc.need("-")
    sc.need("[")
    var = sc.ident()
    ty = None
    if sc.eat(":"):
        ty = sc.ident()
    p = props(sc)
    sc.need("]")
    if incoming:
        sc.need("-")
        return var, ty, p, "<-"
    sc.need("-")
    return var, ty, p, "->" if sc.eat(">") else "--"


# ---- setup: CREATE statements to a graph ----

def parse_create(text, g, env):
    sc = Sc(text.strip().rstrip(";"))
    if not re.match(r"\s*CREATE\b", text, re.I):
        raise Unsupported("setup", "statement is not CREATE")
    while not sc.end():
        if not re.compile(r"CREATE\b", re.I).match(sc.s, (sc.ws(), sc.i)[1]):
            raise Unsupported("setup", f"clause {sc.s[sc.i:sc.i+12]!r}")
        sc.i += len("CREATE")
        while True:
            def node():
                var, labels, p = node_pat(sc)
                if var and var in env and not labels and not p:
                    return env[var]
                if var and var in env:
                    raise Unsupported("setup", "variable redefined")
                n = {"id": len(g["nodes"]), "labels": labels, "props": p}
                g["nodes"].append(n)
                if var:
                    env[var] = n["id"]
                return n["id"]
            prev = node()
            while sc.peek("-") or sc.peek("<-"):
                var, ty, p, d = rel_pat(sc)
                nxt = node()
                if d == "--" or ty is None:
                    raise Unsupported("setup", "undirected or untyped relationship in CREATE")
                a, b = (prev, nxt) if d == "->" else (nxt, prev)
                g["rels"].append({"id": len(g["rels"]), "type": ty, "from": a, "to": b, "props": p})
                prev = nxt
            if not sc.eat(","):
                break
    return g


def finish(g):
    for n in g["nodes"]:
        for v in n["props"].values():
            if "unsupported" in v:
                raise Unsupported("literal", v["unsupported"])
    for r in g["rels"]:
        for v in r["props"].values():
            if "unsupported" in v:
                raise Unsupported("literal", v["unsupported"])
    # a null property is no property
    for x in g["nodes"] + g["rels"]:
        x["props"] = {k: v for k, v in x["props"].items() if "null" not in v}
    return g


def build_setup(statements):
    g, env = {"nodes": [], "rels": []}, {}
    try:
        for s in statements:
            parse_create(s, g, env)
        return {"graph": finish(g)}
    except Unsupported as e:
        return {"error": {"kind": e.kind, "detail": e.detail}}


# ---- expected cells ----

def cell(sc):
    sc.ws()
    if sc.peek("("):
        var, labels, p = node_pat(sc)
        for v in p.values():
            if "unsupported" in v:
                return {"unsupported": v["unsupported"]}
        return {"node": {"labels": sorted(labels), "props": {k: v for k, v in p.items()}}}
    if sc.peek("[:") or (sc.peek("[") and re.match(r"\[\s*:\w", sc.s[sc.i:])):
        sc.need("[")
        sc.need(":")
        ty = sc.ident()
        p = props(sc)
        sc.need("]")
        return {"rel": {"type": ty, "props": p}}
    if sc.peek("<"):
        j = sc.s.index(">", sc.i) if ">" in sc.s[sc.i:] else len(sc.s)
        sc.i = j + 1
        return {"unsupported": "path"}
    return scalar(sc)


def parse_cell(text):
    sc = Sc(text)
    try:
        c = cell(sc)
        if not sc.end():
            return {"unsupported": "expression"}
        return c
    except Unsupported:
        return {"unsupported": "expression"}


def split_row(line):
    parts = re.split(r"(?<!\\)\|", line.strip())[1:-1]
    return [p.strip().replace("\\|", "|") for p in parts]


# ---- Gherkin ----

def parse_feature(path, graphs):
    lines = open(path, encoding="utf-8").read().splitlines()
    feature = next((l.split(":", 1)[1].strip().split(" - ")[0].strip() for l in lines if l.startswith("Feature:")), "")
    scenarios, cur, i = [], None, 0
    while i < len(lines):
        raw = lines[i]
        l = raw.strip()
        i += 1
        if l.startswith("Scenario"):
            cur = {"title": l.split(":", 1)[1].strip(), "outline": l.startswith("Scenario Outline"),
                   "steps": [], "examples": []}
            scenarios.append(cur)
        elif cur is not None and l.startswith(("Given ", "When ", "Then ", "And ")):
            step = {"text": l.split(" ", 1)[1], "doc": None, "table": None}
            if i < len(lines) and lines[i].strip() == '"""':
                i += 1
                doc = []
                while lines[i].strip() != '"""':
                    doc.append(lines[i].strip() and lines[i].strip() or "")
                    i += 1
                i += 1
                step["doc"] = "\n".join(doc)
            elif i < len(lines) and lines[i].strip().startswith("|"):
                tb = []
                while i < len(lines) and lines[i].strip().startswith("|"):
                    tb.append(split_row(lines[i]))
                    i += 1
                step["table"] = tb
            cur["steps"].append(step)
        elif cur is not None and l.startswith("Examples"):
            tb = []
            while i < len(lines) and (lines[i].strip().startswith("|") or not lines[i].strip()):
                if lines[i].strip():
                    tb.append(split_row(lines[i]))
                i += 1
            cur["examples"].append(tb)
    return feature, scenarios


def expand(sc):
    if not sc["outline"]:
        return [(sc["title"], sc["steps"], "")]
    out = []
    n = 0
    for tb in sc["examples"]:
        hdr = tb[0]
        for row in tb[1:]:
            n += 1
            sub = lambda t: re.sub(r"<(\w+)>", lambda m: row[hdr.index(m.group(1))] if m.group(1) in hdr else m.group(0), t)
            steps = [{"text": sub(s["text"]), "doc": sub(s["doc"]) if s["doc"] else None,
                      "table": [[sub(c) for c in r] for r in s["table"]] if s["table"] else None}
                     for s in sc["steps"]]
            out.append((sc["title"], steps, f".{n}"))
    return out


def main(root, out):
    graphs = {}
    gdir = os.path.join(root, "graphs")
    for name in os.listdir(gdir):
        f = os.path.join(gdir, name, name + ".cypher")
        if os.path.exists(f):
            graphs[name] = open(f).read()
    tests = []
    for group in FEATURES:
        d = os.path.join(root, "features", group)
        for fn in sorted(os.listdir(d)):
            if not fn.endswith(".feature"):
                continue
            feature, scs = parse_feature(os.path.join(d, fn), graphs)
            for sc in scs:
                num = re.match(r"\[(\d+)\]", sc["title"])
                for title, steps, suffix in expand(sc):
                    statements, query, exp = [], None, {"kind": "none"}
                    params, effects, graph_name = False, False, None
                    for s in steps:
                        t = s["text"]
                        if t.startswith("having executed"):
                            statements.append(s["doc"])
                        elif re.match(r"the (\S+) graph$", t):
                            graph_name = re.match(r"the (\S+) graph$", t).group(1)
                            statements.append(graphs.get(graph_name, ""))
                        elif t.startswith("parameters are"):
                            params = True
                        elif t.startswith("executing query"):
                            query = s["doc"]
                        elif t.startswith("the result should be empty"):
                            exp = {"kind": "rows", "ordered": False, "columns": [], "rows": []}
                        elif t.startswith("the result should be"):
                            tb = s["table"] or [[]]
                            rows = [[parse_cell(c) for c in r] for r in tb[1:]]
                            exp = {"kind": "rows", "ordered": "in order" in t and "any order" not in t,
                                   "columns": tb[0], "rows": rows}
                        elif re.match(r"a (\w+) should be raised at (compile|run) ?time", t):
                            m = re.match(r"a (\w+) should be raised at (compile|run) ?time:? ?(\w*)", t)
                            exp = {"kind": "error", "type": m.group(1), "phase": m.group(2), "detail": m.group(3)}
                        elif t.startswith("the side effects should be"):
                            effects = True
                        elif t.startswith(("no side effects", "an empty graph", "any graph")):
                            pass
                    tid = f"{group}/{fn[:-8]}#{num.group(1) if num else sc['title']}{suffix}"
                    setup = build_setup(statements)
                    tests.append({"id": tid, "group": group, "feature": fn[:-8], "name": sc["title"],
                                  "query": query, "setup": setup, "expected": exp, "params": params,
                                  "writes": effects, "namedGraph": graph_name})
    json.dump({"tests": tests}, open(out, "w"), indent=1, sort_keys=True)
    print(len(tests), "scenarios")


main(*sys.argv[1:3])
