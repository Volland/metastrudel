#!/usr/bin/env python3
"""Append missing ADR entries to tg.md/adr/adr.md, using each ADR's title."""
import pathlib, re
d = pathlib.Path(__file__).resolve().parent.parent / "tg.md" / "adr"
idx = d / "adr.md"
text = idx.read_text()
added = []
for p in sorted(d.glob("[0-9][0-9][0-9][0-9]-*.md")):
    if f"[[{p.stem}]]" in text:
        continue
    m = re.search(r"^# (.+)$", p.read_text(), re.M)
    added.append(f"- [[{p.stem}]] — {m.group(1).strip() if m else p.stem}")
if added:
    idx.write_text(text.rstrip("\n") + "\n" + "\n".join(added) + "\n")
print(f"{len(added)} entries added")
