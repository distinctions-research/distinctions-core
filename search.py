#!/usr/bin/env python3
"""Offline search for the continuation papers, guides and Lean proofs.

Try "How does a vacancy build a surface?" or "Vacancy.orbit".
Use --core for the earlier edition in distinctions-research/. Results are
one per prose file or Lean declaration, with one-based source lines.
Run with --json for paths, private flags and indexed proof dependencies.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import re
import subprocess
import sys
import unicodedata
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CORE = Path("distinctions-research/tools/find.py")
STOP = set("""
a an and are as at be by can could did do does for from has have how if in into is it its
me of on or our show that the their then there these this to was we what when where which
who why will with without would you your self
""".split())

# Everyday descriptions and terms used in the papers. Matched words carry
# more weight than expansions. These are aids to retrieval, not claims of equivalence.
ALIASES = {
    "quantum shuffle": "long cycles separation thousand cards",
    "greedy code": "lexicode jorgensen",
    "fixed rates": "defect variance turnover",
    "missing witness": "bell last subset single hit",
    "work while": "surface forms charge comparisons",
    "self clock": "work time timing",
    "replaced parts": "turnover recipient",
    "blackout": "carry past ages cut",
    "two hops": "duplicate honeycomb",
    "energy barrier": "duplicate half filling",
    "headline": "geometry phase operational service",
    "self organization": "formation population maintenance",
    "self organisation": "formation population maintenance",
    "self maintenance": "formation repair population",
    "self repair": "repair maintenance replacement",
    "replacement parts": "turnover population",
    "arrow of time": "directional record repair clock",
    "vacancy": "empty claimant winding",
    "empty slot": "vacancy claimant",
    "surface": "honeycomb sheet",
    "same speed": "common cone velocity",
    "light cone": "characteristic speed",
    "purification": "staggered partner",
    "without purification": "copy free staggered",
    "no copy": "copy free staggered",
    "common cone": "speed velocity",
    "renewal": "witness turnover",
    "clock": "date timing",
    "waiting": "availability receiver",
    "boundary": "edge cost",
    "compression wave": "collision propagation",
    "quarter turn": "d4 sharing",
    "d4": "quarter turn lifted lattice",
    "self sustaining": "maintenance population",
}

CAMEL = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
WORD = re.compile(r"[^\W_]+")
SPACE = re.compile(r"\s+")


def tokens(text):
    text = unicodedata.normalize("NFKC", text)
    return WORD.findall(CAMEL.sub(" ", text).casefold())


def stem(w):
    if len(w) > 5 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) > 4 and w.endswith("s") and not w.endswith(("ss", "is", "us")):
        return w[:-1]
    return w


def terms(text):
    return [stem(w) for w in tokens(text) if w not in STOP]


def question(query):
    direct = set(terms(query)) or set(tokens(query))
    extra = set()
    phrase = " " + " ".join(stem(w) for w in tokens(query)) + " "
    for key, related in ALIASES.items():
        if " " + " ".join(stem(w) for w in key.split()) + " " in phrase:
            extra.update(terms(related))
    return direct, extra - direct


def trim(text, n=205):
    line = SPACE.sub(" ", text).strip()
    return line if len(line) <= n else line[:n].rsplit(" ", 1)[0] + "…"


# The theorem index supplies the official names. Read source namespaces too
# for Collision, private declarations and files added since the last audit.
DECL = re.compile(r"^\s*(?:@\[[^]]+\]\s*)*(private\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)")
COMMAND = re.compile(r"^\s*(namespace|section|end)(?:\s+(\S+))?\s*$")
COMMENT = re.compile(r'/-|-/|--|"(?:[^"\\]|\\.)*"')


def unmask(lines):
    """Hide nested Lean comments without changing the source line count."""
    depth = 0
    for line in lines:
        code, start = "", 0
        for match in COMMENT.finditer(line):
            marker = match.group()
            if not depth:
                if marker == "--":
                    line = line[:match.start()]
                    break
                if marker == "/-":
                    code += line[start:match.start()] + " "
                    depth += 1
            elif marker == "/-":
                depth += 1
            elif marker == "-/":
                depth -= 1
                start = match.end()
        yield code if depth else code + line[start:]


def declarations(path):
    lines = path.read_text(encoding="utf-8").split("\n")
    scope = []
    for i, line in enumerate(unmask(lines)):
        command = COMMAND.match(line)
        if command:
            op, name = command.groups()
            if op == "end":
                if scope:
                    scope.pop()
            else:
                scope.append(name if op == "namespace" else "")
            continue
        match = DECL.match(line)
        if match:
            private, name = match.groups()
            full = ".".join(part for part in [*scope, name] if part)
            # A bounded source preview. It is not the elaborated type.
            preview = []
            for text in lines[i:i+8]:
                if preview and text and not text[0].isspace():
                    break
                preview.append(text)
                if re.search(r":=\s*(by|fun|rfl)\b", text):
                    break
            yield full, name, i+1, bool(private), trim(" ".join(preview))


def replace_proof_rows(lines, project, rows):
    """Refresh one project's block in proofs.tsv without moving later projects."""
    prefix = project + "\t"
    if not rows or any(not row.startswith(prefix) for row in rows):
        raise ValueError(f"Invalid proof rows for {project}")
    positions = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    if not positions:
        return lines + rows
    start, stop = positions[0], positions[-1] + 1
    if stop - start != len(positions):
        raise ValueError(f"Noncontiguous proof rows for {project}")
    return lines[:start] + rows + lines[stop:]


def proofs(root):
    audit = defaultdict(dict)
    table = root / "Renewal/THEOREMS.tsv"
    if table.is_file():
        with table.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                audit[row["file"]][row["declaration"]] = row["dependencies"]
    selection = root / "Formation/Selection/SELECTED.tsv"
    if selection.is_file():
        with selection.open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                audit[row["file"]][row["declaration"]] = row["dependencies"]
    combined = root / "proofs.tsv"
    if combined.is_file():
        with combined.open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                if row["project"] in ("Literature", "QuantumWalk", "Spacetime"):
                    audit[row["file"]][row["declaration"]] = row["dependencies"]
    for group in ("Renewal", "Collision", "Formation", "Literature", "QuantumWalk", "Spacetime"):
        sources = (root / group).glob("*.lean") if group == "QuantumWalk" else (root / group).rglob("*.lean")
        if group == "Spacetime":
            sources = (root / group / "Spacetime").glob("*.lean")
        for path in sorted(sources):
            if path.name in {"Replay.lean", "Footprint.lean"}:
                continue
            key = path.relative_to(root).as_posix() if group in ("Literature", "QuantumWalk", "Spacetime") else path.name
            names = audit[key] if group != "Collision" else {}
            for full, name, line, private, snippet in declarations(path):
                if full not in names:
                    matches = [n for n in names if n == name or n.endswith("." + name)]
                    if len(matches) == 1:
                        full = matches[0]
                hit = dict(kind="proof", title=full, path=path.relative_to(root).as_posix(),
                           line=line, private=private, snippet=snippet)
                if full in names:
                    hit["dependencies"] = names[full]
                yield hit


def passages(path, root, kind):
    # Retain real line numbers even when a text extraction includes form feeds.
    lines = path.read_text(encoding="utf-8-sig", errors="replace").split("\n")
    label = path.stem.replace("_", " ")
    title = next((s.lstrip("# ").strip() for s in lines[:25] if s.startswith("# ") and path.suffix == ".md"), label)
    relative = path.relative_to(root).as_posix()
    section = ""
    block, size = [], 0
    for no, raw in enumerate(lines + ["# "], 1):
        line = raw.strip()
        heading = line.startswith("#") or line == "==="
        if block and (heading or size >= 650 or (not line and size > 300)):
            row = dict(kind=kind, title=trim(title, 115), path=relative)
            if section and section != title:
                row["section"] = trim(section, 100)
            yield row, block
            block, size = [], 0
        if heading:
            section = line.lstrip("# ").strip() if line.startswith("#") else ""
        if line:
            block.append((no, line))
            size += len(line)


def sources(root, kind):
    if kind in (None, "guide"):
        paths = list(root.glob("*.md"))
        paths.extend((root / "QuantumWalk").glob("*.md"))
        paths.extend((root / "Spacetime").glob("*.md"))
        for group in ("Renewal", "Collision", "Witness", "Formation", "Paper", "Literature"):
            paths.extend((root / group).rglob("*.md"))
        for path in sorted(paths):
            yield from passages(path, root, "guide")
    if kind in (None, "paper"):
        headline = root / "Paper/Geometry_Phase_and_Operational_Time.txt"
        if headline.is_file():
            yield from passages(headline, root, "paper")
        for path in sorted((root / "Papers").rglob("*")):
            if "WorkReplay" in path.parts:
                continue
            if path.is_file() and path.suffix.lower() in {".txt", ".md"}:
                yield from passages(path, root, "paper")
    if kind in (None, "proof"):
        for row in proofs(root):
            yield row, [(row["line"], row["snippet"])]


def excerpt(lines, direct, extra):
    # Prefer an actual occurrence over a title-only match. Keep the precise
    # line in the file even if an entire paragraph was stored on one line.
    def weight(text):
        found = set(terms(text))
        return 4*len(found & direct) + len(found & extra)

    no, text = max(lines, key=lambda part: weight(part[1]))
    if len(text) > 225:
        pieces = [text[i:i+220] for i in range(0, len(text), 165)]
        best = max(pieces, key=weight)
        start = text.index(best)
        if start:
            text = "…" + text[max(start-20, text.rfind(" ", 0, start)+1):]
    return no, trim(text)


def search(root, query, kind=None, limit=None):
    # Fully qualified names bypass paper tokenization. Unrecognized spellings
    # still get the same ranked suggestions as natural-language queries.
    if kind in (None, "proof") and re.fullmatch(r"[\w']+(?:\.[\w']+)+", query):
        matches = [dict(r, score=1000) for r in proofs(root)
                   if r["title"].casefold() == query.casefold()]
        if matches:
            return len(matches), matches[:limit]
    direct, extra = question(query)
    if not direct:
        return 0, []
    sought = direct | extra
    phrase = " ".join(tokens(query))
    records, freq = [], Counter()
    needle = query.casefold()
    many = len(tokens(query)) > 1
    total = 0
    for row, lines in sources(root, kind):
        total += 1
        label = " ".join((row["title"], Path(row["path"]).stem, row.get("section", "")))
        title = set(terms(label)) & sought
        body = " ".join(text for _, text in lines)
        counts = Counter(w for w in terms(body) if w in sought)
        found = counts.keys() | title
        proof = row["kind"] == "proof"
        exact = 0
        if proof:
            name = row["title"].casefold()
            if name == needle:
                exact = 1000
            elif name.endswith("." + needle):
                exact = 500
        if not found and not exact:
            continue
        freq.update(found)
        consecutive = many and phrase in " ".join(tokens(label + " " + body))
        records.append((row, lines, title, counts, found, exact, consecutive))

    # IDF weights plus a saturating frequency factor. Requiring all terms
    # would exclude good matches for questions with unfamiliar wording.
    idf = {w: math.log(1 + (total+1)/(freq[w]+1)) for w in sought}
    best = {}
    for row, lines, title, counts, found, exact, consecutive in records:
        score = sum(idf[w] * (1 if w in direct else 0.24)
                    * (2*counts[w]/(1+counts[w]) + (1.65 if w in title else 0))
                    for w in sorted(found))
        coverage = len(found & direct) / max(1, len(direct))
        score *= .55 + coverage
        if consecutive:
            score += 10
        if row["kind"] == "proof":
            score = exact + score*.72
            key = (row["path"], row["line"])
        else:
            key = (row["path"],)
        # One best passage per paper or guide. Every proof remains addressable.
        if key not in best or best[key][0] < score:
            best[key] = score, row, lines
    results = []
    ranked = sorted(best.values(), key=lambda r: (-r[0], r[1]["path"], r[2][0][0]))
    for score, row, lines in ranked[:limit]:
        if row["kind"] != "proof":
            row["line"], row["snippet"] = excerpt(lines, direct, extra)
        results.append(dict(row, score=round(score, 3)))
    return len(ranked), results


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("words", nargs="+", help="question or Lean declaration name")
    p.add_argument("--limit", type=int, default=10, help="maximum results, default 10")
    p.add_argument("--json", action="store_true", help="emit one UTF-8 JSON object")
    p.add_argument("--kind", choices=("guide", "paper", "proof"), help="restrict results")
    p.add_argument("--core", action="store_true", help=f"forward to {CORE}, paths relative to that edition")
    args = p.parse_args(argv)
    query = " ".join(args.words).strip()
    if not query:
        p.error("supply a question or identifier")
    if args.limit < 1:
        p.error("--limit must be positive")
    if args.core:
        if not (ROOT / CORE).is_file():
            p.error(f"the earlier edition is absent at {CORE}")
        cmd = [sys.executable, "-B", str(ROOT / CORE), "--limit", str(args.limit)]
        if args.json:
            cmd.append("--json")
        if args.kind:
            cmd.extend(["--kind", args.kind])
        return subprocess.call([*cmd, "--", query], cwd=ROOT / CORE.parts[0])
    total, results = search(ROOT, query, args.kind, args.limit)
    if args.json:
        print(json.dumps(dict(query=query, total=total, limit=args.limit, results=results,
                              core_finder=CORE.as_posix()), ensure_ascii=False))
    else:
        if not results:
            print("No matches in the continuation. Try fewer terms or use --core.")
        for r in results:
            detail = " · " + r["section"] if r.get("section") else ""
            private = " (private)" if r.get("private") else ""
            print(f"{r['title']}{private}{detail}  [{r['kind']}]")
            print(f"  {r['path']}:{r['line']}  {r['snippet']}")
        print(f"\nEarlier papers and proofs · add --core or use {CORE}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
