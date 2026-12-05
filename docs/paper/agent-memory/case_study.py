#!/usr/bin/env python3
"""Case study for "Type-checked agent memory": a multi-agent team memory.

Builds one request for the executable Lean reference (`metastrudel-ref serve`),
runs it, and prints a readable transcript of every commit verdict and query
answer. Nothing here calls an LLM: the "agent writes" are fixed deltas, some
well typed and some malformed in the ways agent-written memory updates are.

Usage (from the repository root, after `cd lean && lake build metastrudel-ref`):

    python3 docs/paper/agent-memory/case_study.py            # transcript
    python3 docs/paper/agent-memory/case_study.py --json     # raw request and reply
"""
import base64
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
REF = ROOT / "lean/.lake/build/bin/metastrudel-ref"

# --- prelude ids (testvectors/v1/prelude.json) ---------------------------
P = dict(Root=1, Type=2, LinkType=3, Signature=4, Parameter=5, Role=6, Attribute=7,
         Node=8, Edge=9, Context=10, Membership=11, sub_of=12, refines=13, domain=14,
         range=15, card=16, key=17, conforms_to=18, extends=19, Str=24, Dec=23,
         min_value=29, max_value=30, one_of=31)

NAMES = {v: k for k, v in P.items()}
_next = [80000]


def new(name):
    """A fresh client id with a name for the transcript."""
    _next[0] += 1
    NAMES[_next[0]] = name
    return _next[0]


def hx(i):
    return "%032x" % i


def s(text):
    return {"val": {"str": base64.b64encode(text.encode()).decode()}}


def dec(m, scale):
    return {"val": {"dec": {"m": str(m), "s": scale}}}


def ref(i):
    return {"ref": hx(i)}


def atom(i, home, ty):
    return {"assert": {"id": hx(i), "home": hx(home), "type": hx(ty), "link": None, "valid": None}}


def link(i, home, ty, subj, obj):
    obj = ref(obj) if isinstance(obj, int) else obj
    return {"assert": {"id": hx(i), "home": hx(home), "type": hx(ty),
                       "link": {"subject": hx(subj), "object": obj}, "valid": None}}


def retract(i):
    return {"retract": hx(i)}


def var(n):
    return {"var": n}


def const(i):
    return {"term": ref(i)}


def match(**slots):
    return {"match": slots}


def scoped(ctx, *body):
    return {"scoped": {"scope": const(ctx), "body": list(body)}}


def neg(local_vars, *body):
    return {"not": {"locals": local_vars, "body": list(body)}}


def query(name, answer, *body, tx="last"):
    return {"name": name, "asOf": {"tx": tx if tx == "last" else str(tx)},
            "query": {"answer": answer, "body": list(body)}}


def typed(name, ctx, elem, ty):
    return {"name": name, "context": hx(ctx), "term": ref(elem), "type": hx(ty)}


# --- vocabulary -----------------------------------------------------------
SIG = new("TeamMemory")
Person, Bot, Task = new("Person"), new("Bot"), new("Task")
Agent = new("Agent")                       # the signature's parameter
assignee, status = new("assignee"), new("status")
confidence, claimed_by = new("confidence"), new("claimed_by")
Status, Confidence = new("Status"), new("Confidence")

team = new("team")                         # where the shared entities live
humans, planner, coder = new("humans"), new("planner"), new("coder")
whatif = new("whatif")
alice, planner_bot, coder_bot = new("alice"), new("planner_bot"), new("coder_bot")
t1, t2, t3 = new("t1"), new("t2"), new("t3")
ghost = new("ghost")                       # never asserted

steps = []                                 # (title, note, commit object)


def step(title, delta, note="", **extra):
    tx = 100 * (len(steps) + 1)
    steps.append((title, note, {"tx": str(tx), "delta": delta, **extra}))
    return tx


def rule(home, ty, subj, obj, name):
    return link(new(name), home, ty, subj, obj)


# 1. The schema: a signature stored as data ----------------------------------
step("schema: signature TeamMemory<Agent>", [
    atom(SIG, P["Root"], P["Signature"]),
    atom(Person, SIG, P["Type"]), atom(Bot, SIG, P["Type"]), atom(Task, SIG, P["Type"]),
    atom(Agent, SIG, P["Parameter"]),
    # value types: refinements of primitives
    atom(Status, SIG, P["Type"]),
    rule(SIG, P["refines"], Status, P["Str"], "Status refines Str"),
    rule(SIG, P["one_of"], Status, s("open"), "Status one_of open"),
    rule(SIG, P["one_of"], Status, s("doing"), "Status one_of doing"),
    rule(SIG, P["one_of"], Status, s("done"), "Status one_of done"),
    atom(Confidence, SIG, P["Type"]),
    rule(SIG, P["refines"], Confidence, P["Dec"], "Confidence refines Dec"),
    rule(SIG, P["min_value"], Confidence, dec(0, 0), "Confidence >= 0"),
    rule(SIG, P["max_value"], Confidence, dec(1, 0), "Confidence <= 1"),
    # assignee: Task -> Agent, at most one per task
    atom(assignee, SIG, P["Role"]),
    rule(SIG, P["domain"], assignee, Task, "assignee domain Task"),
    rule(SIG, P["range"], assignee, Agent, "assignee range Agent"),
    rule(SIG, P["card"], assignee, s("0..1"), "assignee card 0..1"),
    # status: Task -> Status
    atom(status, SIG, P["Attribute"]),
    rule(SIG, P["domain"], status, Task, "status domain Task"),
    rule(SIG, P["range"], status, Status, "status range Status"),
    rule(SIG, P["card"], status, s("0..1"), "status card 0..1"),
    # statements about statements: links whose subject is an assignee link
    atom(confidence, SIG, P["Attribute"]),
    rule(SIG, P["domain"], confidence, assignee, "confidence domain assignee"),
    rule(SIG, P["range"], confidence, Confidence, "confidence range Confidence"),
    rule(SIG, P["card"], confidence, s("0..1"), "confidence card 0..1"),
    atom(claimed_by, SIG, P["Role"]),
    rule(SIG, P["domain"], claimed_by, assignee, "claimed_by domain assignee"),
    rule(SIG, P["range"], claimed_by, Agent, "claimed_by range Agent"),
])

# 2. The world: shared entities, and one memory context per agent ------------
def close(ctx, binding, tag):
    c = new(f"{tag} conforms_to TeamMemory")
    return [atom(ctx, P["Root"], P["Context"]),
            link(c, ctx, P["conforms_to"], ctx, SIG),
            link(new(f"{tag}: Agent := {NAMES[binding]}"), ctx, Agent, c, binding)]


step("world: entities and three closed memory contexts", [
    atom(team, P["Root"], P["Context"]),
    atom(alice, team, Person), atom(planner_bot, team, Bot), atom(coder_bot, team, Bot),
    atom(t1, team, Task), atom(t2, team, Task), atom(t3, team, Task),
    *close(humans, Person, "humans"),
    *close(planner, Bot, "planner"),
    *close(coder, Bot, "coder"),
], typed=[
    typed("planner |- coder_bot : Agent", planner, coder_bot, Agent),
    typed("planner |- alice : Agent", planner, alice, Agent),
    typed("humans |- alice : Agent", humans, alice, Agent),
    typed("humans |- coder_bot : Agent", humans, coder_bot, Agent),
])

# 3. A well-typed belief, with a statement about it ---------------------------
a1 = new("planner: assignee t1 coder_bot")
a1_conf = new("planner: confidence(a1) 0.9")
a1_src = new("planner: claimed_by(a1) planner_bot")
tx_belief = step("planner remembers: t1 is assigned to coder_bot (confidence 0.9)", [
    link(a1, planner, assignee, t1, coder_bot),
    link(a1_conf, planner, confidence, a1, dec(9, 1)),
    link(a1_src, planner, claimed_by, a1, planner_bot),
    link(new("planner: status t1 doing"), planner, status, t1, s("doing")),
])

# 4. Malformed writes: each is one rejected commit ----------------------------
step("REJECT wrong kind: assignee t2 -> t1 (a task is not an agent)",
     [link(new("bad: assignee t2 t1"), planner, assignee, t2, t1)])
step("REJECT hallucinated entity: assignee t2 -> ghost (no such element)",
     [link(new("bad: assignee t2 ghost"), planner, assignee, t2, ghost)])
step("REJECT value outside the enumeration: status t2 = \"finished\"",
     [link(new("bad: status t2 finished"), planner, status, t2, s("finished"))])
step("REJECT out-of-range confidence: confidence(a1) = 1.7",
     [retract(a1_conf), link(new("bad: confidence(a1) 1.7"), planner, confidence, a1, dec(17, 1))])
step("REJECT contradiction: a second assignee for t1 in the same memory",
     [link(new("bad: assignee t1 planner_bot"), planner, assignee, t1, planner_bot)])
step("REJECT statement about the wrong kind of thing: confidence on a task",
     [link(new("bad: confidence(t2) 0.5"), planner, confidence, t2, dec(5, 1))])
step("REJECT in planner (Agent := Bot): assignee t2 -> alice",
     [link(new("bad: planner assignee t2 alice"), planner, assignee, t2, alice)])
h1 = new("humans: assignee t2 alice")
step("ACCEPT the same statement in humans (Agent := Person)",
     [link(h1, humans, assignee, t2, alice)])

# 5. Two agents disagree; both memories stay consistent -----------------------
c1 = new("coder: assignee t1 planner_bot")
who = lambda ctx: scoped(ctx, match(type=const(assignee), subject=const(t1), object=var(0)))
step("coder disagrees: in its memory, t1 is assigned to planner_bot", [
    link(c1, coder, assignee, t1, planner_bot),
    link(new("coder: claimed_by(c1) coder_bot"), coder, claimed_by, c1, coder_bot),
], queries=[
    query("planner |- assignee t1 X", [0], who(planner)),
    query("coder |- assignee t1 X", [0], who(coder)),
    query("All: assignee t1 X, said in context H", [0, 1],
          match(type=const(assignee), subject=const(t1), object=var(0), home=var(1))),
    # a statement about a statement: who claimed it, and how sure
    query("planner |- assignee t1 X with confidence C claimed by B", [0, 1, 2],
          scoped(planner,
                 match(id=var(3), type=const(assignee), subject=const(t1), object=var(0)),
                 match(type=const(confidence), subject=var(3), object=var(1)),
                 match(type=const(claimed_by), subject=var(3), object=var(2)))),
])

# 6. Belief revision: retract and re-assert; the past stays queryable ---------
a2 = new("planner: assignee t1 planner_bot (revised)")
step("planner revises its belief about t1 (retract, then assert)", [
    retract(a1),
    link(a2, planner, assignee, t1, planner_bot),
    link(new("planner: confidence(a2) 0.6"), planner, confidence, a2, dec(6, 1)),
], queries=[
    query("planner |- assignee t1 X (now)", [0], who(planner)),
    query(f"planner |- assignee t1 X (as of tx {tx_belief})", [0], who(planner), tx=tx_belief),
    query("planner |- confidence on any assignee link (now)", [0, 1],
          scoped(planner, match(type=const(confidence), subject=var(0), object=var(1)))),
])

# 7. What-if: a hypothesis is a context ---------------------------------------
def member(ctx, x, tag):
    return link(new(f"{tag} has member {NAMES[x]}"), ctx, P["Membership"], ctx, x)


step("REJECT inconsistent plan: whatif = planner's belief + \"t1 goes to coder_bot\"", [
    *close(whatif, Bot, "whatif"),
    member(whatif, a2, "whatif"),
    link(new("whatif: assignee t1 coder_bot"), whatif, assignee, t1, coder_bot),
])
w3 = new("whatif: assignee t3 coder_bot")
unassigned = lambda ctx: [
    match(type=const(Task), id=var(0)),
    scoped(ctx, neg([1], match(type=const(assignee), subject=var(0), object=var(1)))),
]
step("ACCEPT consistent plan: whatif = planner's belief + \"t3 goes to coder_bot\"", [
    *close(whatif, Bot, "whatif"),
    member(whatif, a2, "whatif"),
    link(w3, whatif, assignee, t3, coder_bot),
], queries=[
    query("whatif |- assignee T X", [0, 1],
          scoped(whatif, match(type=const(assignee), subject=var(0), object=var(1)))),
    query("tasks with no assignee in whatif", [0], *unassigned(whatif)),
    query("tasks with no assignee in planner", [0], *unassigned(planner)),
])

request = {"format": 2, "hash": "blake3", "checker": "fast",
           "commits": [c for _, _, c in steps]}


# --- run and print ------------------------------------------------------------
def name(h):
    i = int(h, 16)
    return NAMES.get(i, f"#{i}")


def show_term(t):
    if "ref" in t:
        return name(t["ref"])
    v = t["val"]
    if "str" in v:
        return json.dumps(base64.b64decode(v["str"]).decode())
    if "dec" in v:
        m, sc = int(v["dec"]["m"]), v["dec"]["s"]
        return str(m / 10 ** sc) if sc else str(m)
    return json.dumps(v)


def main():
    if not REF.exists():
        sys.exit(f"missing {REF}: run `lake build metastrudel-ref` in lean/")
    out = subprocess.run([str(REF), "serve"], input=json.dumps(request) + "\n",
                         capture_output=True, text=True, check=True).stdout
    reply = json.loads(out)
    if "--json" in sys.argv:
        print(json.dumps({"request": request, "reply": reply}, indent=1))
        return
    if "error" in reply:
        sys.exit(reply["error"])
    for (title, _, commit), res in zip(steps, reply["commits"]):
        r = res["result"]
        print(f"\n[tx {commit['tx']}] {title}")
        if "ok" in r:
            ok = r["ok"]
            print(f"  accepted: {len(ok['asserted'])} asserted, {len(ok['retracted'])} retracted")
        else:
            print("  rejected:")
            for v in r["err"]:
                src = v["source"] if isinstance(v["source"], str) else "checker " + v["source"]["checker"]
                ctx = f" in {name(v['context'])}" if v.get("context") else ""
                print(f"    {v['rule']} ({src}){ctx}: " + "; ".join(name(e) for e in v["elements"]))
        for k, v in sorted(res.get("typed", {}).items()):
            print(f"  {k}  =>  {str(v).lower()}")
        for q in commit.get("queries", []):
            ans = res.get("queries", {}).get(q["name"], {})
            if "answers" not in ans:
                print(f"  ?- {q['name']}  =>  {json.dumps(ans)}")
                continue
            rows = sorted(", ".join(show_term(t) for _, t in row) for row in ans["answers"])
            print(f"  ?- {q['name']}  =>  " + ("{" + " | ".join(rows) + "}" if rows else "{}"))


if __name__ == "__main__":
    main()
