#!/usr/bin/env python3
"""Check that the shipped q: vocabulary only grows (append-only ids).

ADR 0032 and the query-codec requirement "Shipped ids are append-only": an id
once in `testvectors/v1/q-vocab.json` is never reused or reassigned. This
compares the current file with the version at a git ref (default: the
merge base with origin/main, else HEAD~1) and fails if any id of the old file
is missing or has changed fields (home, type, link, intervals, name, or
builtin spelling).

Usage: scripts/check-vocab-append-only.py [GIT_REF]
Exit status 0 when the vocabulary only grew (or the old file does not exist).
"""
# @tg: implements:: [[openspec:query-codec#Shipped ids are append-only]]
# @tg: verifies:: [[openspec:query-codec#Shipped ids are append-only#Vocabulary ids are append-only]] {level: unit}
import json
import pathlib
import subprocess
import sys

PATH = "testvectors/v1/q-vocab.json"
root = pathlib.Path(__file__).resolve().parent.parent


def git(*args):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)


def default_ref():
    mb = git("merge-base", "HEAD", "origin/main")
    head = git("rev-parse", "HEAD").stdout.strip()
    if mb.returncode == 0 and mb.stdout.strip() and mb.stdout.strip() != head:
        return mb.stdout.strip()
    return "HEAD~1"


def index(doc):
    """id -> (element fields, name, spelling)"""
    names = {n["id"]: n["name"] for n in doc.get("names", [])}
    spell = {b["id"]: b["spelling"] for b in doc.get("builtins", [])}
    out = {}
    for e in doc["elements"]:
        i = e["id"]
        if i in out:
            sys.exit(f"duplicate id {i} in {PATH}")
        out[i] = (json.dumps(e, sort_keys=True), names.get(i), spell.get(i))
    return out


def main():
    ref = sys.argv[1] if len(sys.argv) > 1 else default_ref()
    new = index(json.loads((root / PATH).read_text()))
    old_text = git("show", f"{ref}:{PATH}")
    if old_text.returncode != 0:
        print(f"{PATH} not present at {ref}: nothing to compare ({len(new)} ids now)")
        return 0
    old = index(json.loads(old_text.stdout))
    bad = []
    for i, v in old.items():
        if i not in new:
            bad.append(f"id {i} was removed")
        elif new[i] != v:
            bad.append(f"id {i} changed: {v} -> {new[i]}")
    if bad:
        print(f"{PATH} is not append-only against {ref}:")
        print("\n".join("  " + b for b in bad))
        return 1
    print(f"{PATH} is append-only against {ref}: {len(old)} ids kept, {len(new) - len(old)} added")
    return 0


if __name__ == "__main__":
    sys.exit(main())
