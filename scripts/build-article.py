#!/usr/bin/env python3
"""Render docs/articles/type-checked-agent-memory.md as site/agent-memory.html.

Needs the `markdown` package. Run from the repository root:
    python3 scripts/build-article.py
"""
import re
from pathlib import Path

import markdown

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "docs/articles/type-checked-agent-memory.md"
OUT = ROOT / "site/agent-memory.html"
REPO = "https://github.com/Volland/metastrudel/blob/main/"

text = SRC.read_text()
title = re.match(r"# (.+)\n", text).group(1)
byline = re.search(r"^\*(.+)\*$", text, re.M).group(1)
body = text.split("\n", 3)[3]                     # drop the title and the byline
# repository paths become links on the site
body = body.replace("`docs/paper/`", f"[`docs/paper/`]({REPO}docs/paper/agent-memory.pdf)")
html = markdown.markdown(body, extensions=["fenced_code", "tables"])
html = html.replace("<table>", '<div class="scroll"><table>').replace("</table>", "</table></div>")

OUT.write_text(f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · Metastrudel</title>
<meta name="description" content="Treat the agent as an untrusted database client: reject malformed memories at commit time with a type system. A worked multi-agent example on Metastrudel.">
<link rel="icon" type="image/svg+xml" href="logo.svg">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Bricolage+Grotesque:opsz,wght@12..96,500;12..96,700&family=Instrument+Sans:wght@400;500;600&family=JetBrains+Mono:wght@400;600&display=swap">
<link rel="stylesheet" href="style.css">
</head>
<body>

<header class="wrap top">
  <a class="brand" href="./"><img src="logo.svg" alt="">Metastrudel</a>
  <nav class="nav" aria-label="Sections">
    <a href="./">Home</a>
    <a href="paper.html">Paper</a>
    <a href="https://github.com/Volland/metastrudel">GitHub</a>
  </nav>
</header>

<main>
<div class="wrap"><div class="paper-hero">
  <p class="sub" style="margin:0">Article</p>
  <h1>{title}</h1>
  <p class="meta">{byline}</p>
</div></div>

<div class="wrap">
<article class="article">
{html}
</article>

  <footer>
    <span>Metastrudel, a typed metagraph database. Design by Volodymyr Pavlyshyn.</span>
    <a href="https://github.com/Volland/metastrudel">github.com/Volland/metastrudel</a>
  </footer>
</div>
</main>
</body>
</html>
""")
print(f"wrote {OUT.relative_to(ROOT)}")
