#!/usr/bin/env python3
"""Flag two open OpenSpec changes that MODIFY the same requirement without a merge note.

ADR 0073 (tg.md/adr/0073-test-vector-format-registry.md): when two open changes
MODIFY the same requirement, the second to land writes the union of both texts,
and this check flags such a pair unless the later change's proposal carries a
merge note (a line with "Merge note:") that names the other change and the
requirement.

For every open change (openspec/changes/*, except archive/) it lists the
`### Requirement:` headings under `## MODIFIED Requirements` in each
`specs/<capability>/spec.md`. Changes are ordered by their milestone
("Milestone **Mn" in proposal.md) in the landing order M0, M1, M2, M3, M5,
M4, M6; a change without a milestone sorts last, by name.

Usage: scripts/check-modified-requirements.py [CHANGES_DIR]
Exit status 0 when every collision has its merge note, 1 otherwise.
"""
import pathlib
import re
import sys
from itertools import combinations

LANDING_ORDER = ["M0", "M1", "M2", "M3", "M5", "M4", "M6"]


def modified_requirements(spec: pathlib.Path):
    """The requirement names under `## MODIFIED Requirements` of one spec delta."""
    names, inside = [], False
    for line in spec.read_text(encoding="utf-8").splitlines():
        if line.startswith("## "):
            inside = line.strip() == "## MODIFIED Requirements"
        elif inside and line.startswith("### Requirement:"):
            names.append(line[len("### Requirement:"):].strip())
    return names


def milestone_rank(change: pathlib.Path):
    proposal = change / "proposal.md"
    text = proposal.read_text(encoding="utf-8") if proposal.exists() else ""
    m = re.search(r"Milestone \*\*(M\d+)", text)
    rank = LANDING_ORDER.index(m.group(1)) if m and m.group(1) in LANDING_ORDER else len(LANDING_ORDER)
    return (rank, change.name)


def merge_notes(change: pathlib.Path):
    """Every text after "Merge note:" in the proposal, to the end of its line."""
    proposal = change / "proposal.md"
    if not proposal.exists():
        return []
    return [line.split("Merge note:", 1)[1] for line in proposal.read_text(encoding="utf-8").splitlines()
            if "Merge note:" in line]


def main(argv):
    root = pathlib.Path(__file__).resolve().parent.parent
    changes_dir = pathlib.Path(argv[1]) if len(argv) > 1 else root / "openspec" / "changes"
    changes = sorted((c for c in changes_dir.iterdir() if c.is_dir() and c.name != "archive"), key=milestone_rank)
    modified = {}  # (capability, requirement) -> [change, ...] in landing order
    for change in changes:
        for spec in sorted((change / "specs").glob("*/spec.md")):
            for req in modified_requirements(spec):
                modified.setdefault((spec.parent.name, req), []).append(change)
    failures, noted = [], 0
    for (cap, req), owners in sorted(modified.items()):
        for earlier, later in combinations(owners, 2):
            if any(earlier.name in note and req in note for note in merge_notes(later)):
                noted += 1
                continue
            failures.append(f"{cap} \"{req}\": MODIFIED by {earlier.name} and {later.name}; "
                            f"{later.name}/proposal.md has no \"Merge note:\" naming {earlier.name} and the requirement")
    total = sum(len(v) for v in modified.values())
    print(f"{len(changes)} open changes, {total} MODIFIED requirements, {noted} collisions with a merge note")
    for f in failures:
        print(f"error: {f}", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
