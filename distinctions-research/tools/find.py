#!/usr/bin/env python3
"""Search the checked-out edition. All file and line references are relative to its root."""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import subprocess
import sys
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

if __package__:
    from . import retrieval, paper_text
    from . import index_lean as lean
    from .explore import QUESTIONS
else:
    sys.dont_write_bytecode = True
    import retrieval, paper_text
    import index_lean as lean
    from explore import QUESTIONS

ROOT = lean.ROOT
SHARED = "distinctions-lean"
PROJECTS = (SHARED, "Lean", "Certified", "Planar/Lean")
KINDS = ("proof", "definition", "paper", "book", "section", "guide", "result", "open", "page")
BOOKS = {
    "Books/What_a_World_Must_Remember.md": ("monograph", "What a World Must Remember"),
    "Books/How_the_Question_Changed.md": ("journey", "How the Question Changed"),
}


@dataclass
class Item:
    id: str
    kind: str
    title: str
    path: str
    line: int | None = None
    end_line: int | None = None
    page: int | None = None
    project: str | None = None
    summary: str = ""
    source: str = ""
    details: dict = field(default_factory=dict)

    def record(self, full=False):
        out = {k: v for k, v in vars(self).items() if k not in ("source", "details") and v is not None}
        if self.kind in ("book","paper","page"):
            out["text_path"] = str(Path(self.path).with_suffix(".txt"))
        if self.kind == "paper" and self.details.get("page"):
            out["evidence_page"] = self.details["page"]
        if full:
            out.update(self.details)
            if self.source:
                out["source"] = self.source
        return out


def rows(path):
    with (ROOT / path).open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t" if path.endswith(".tsv") else ",")


def short(text, size=166):
    line = " ".join(text.split())
    return line if len(line) <= size else line[:size].rsplit(" ", 1)[0] + "…"


def files():
    # Avoid descending into package trees, build outputs or local scratch directories.
    for parent, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in {"__pycache__", "build", "Reader", "Theorems"}
                         and not (Path(parent) / d).is_symlink())
        for name in sorted(names):
            path = Path(parent) / name
            if path.suffix in {".md", ".pdf", ".tex", ".lean"} and not path.is_symlink():
                yield path.relative_to(ROOT).as_posix()


# This extracts the written header, not the elaborated type. Some theorem statements
# contain a named argument or a let binding before the assignment to the proof.
TOKEN = re.compile(r"[(\[{⟨]|[)\]}⟩]|\blet\b|:=")


def header(source):
    depth = bindings = 0
    for m in TOKEN.finditer(source):
        t = m.group()
        if t in "([{⟨":
            depth += 1
        elif t in ")]}⟩":
            depth -= 1
        elif depth == 0:
            if t == "let":
                bindings += 1
            elif bindings:
                bindings -= 1
            else:
                return source[:m.start()].rstrip()
    return source


def lean_block(lines, first, stop):
    # Preserve interior blank lines in a proof. A new unindented command ends the block.
    i = first
    while i < stop and (not lines[i].strip() or lines[i][0].isspace() or lines[i].startswith("|")
                        or lines[i].strip() == "where"):
        i += 1
    while i > first and not lines[i-1].strip():
        i -= 1
    return i, "\n".join(lines[first-1:i])


def documentation(lines, first):
    i = first - 2
    if i < 0 or not lines[i].endswith("-/"):
        return ""
    start = i
    while start > 0 and "/-" not in lines[start]:
        start -= 1
    return "\n".join(lines[start:i+1])[3:-2].strip() if lines[start].startswith("/--") else ""


def declarations(paths):
    table = ROOT / "maps/lean/theorems.tsv"
    footprints = {(r['project'], r['name']): (r['axioms'].split(',') if r['axioms'] else [])
                  for r in rows("maps/lean/theorems.tsv")} if table.is_file() else {}
    methods = {r["name"]: r for r in rows("maps/lean/methods.tsv")}
    old = {(r["source_file"], int(r["line"])): r["source_name"] for r in rows("Guide/Theorems.csv")}
    modules = {r["module"]: r["path"] for r in rows("maps/lean/modules.tsv")}
    source_set = {p for p in paths if p == SHARED + "/Distinctions.lean"
                  or p.startswith(SHARED + "/Distinctions/") and p.endswith(".lean")}
    if source_set != set(modules.values()):
        raise ValueError("Module inventory changed. Refresh the index as described in Guide/Formalization.md.")
    graph = json.loads((ROOT / "maps/lean/proofs.json").read_text(encoding="utf-8"))
    if graph["inputs_sha256"] != lean.fingerprint(modules):
        raise ValueError("Shared proof map is stale. Rebuild it with the commands in Guide/Formalization.md.")
    refs = graph["theorems"]
    users = defaultdict(lambda: {"direct": [], "via_helpers": []})
    for src, kinds in refs.items():
        for rel, targets in kinds.items():
            for name in targets:
                users[name][rel].append(src)

    assigned = {}
    for module, path in modules.items():
        assigned[path] = (SHARED, module)
    for path in paths:
        for project in PROJECTS[1:]:
            if path.startswith(project + "/") and path.endswith(".lean") and not path.endswith("/lakefile.lean"):
                assigned[path] = (project, path[len(project)+1:-5].replace("/", "."))

    for path, (project, module) in sorted(assigned.items()):
        text = (ROOT / path).read_text(encoding="utf-8")
        lines = text.splitlines()
        docs = re.search(r"/-!(.*?)\-/", text, re.S)
        intro = docs[1].strip() if docs else ""
        _, decls = lean.scan(module, text)
        for i, d in enumerate(decls):
            key = d.name if project == SHARED else f"{project}:{d.name}"
            is_proof = d.kind in {"lemma", "theorem"}
            stop = decls[i+1].line - 1 if i+1 < len(decls) else len(lines)
            end, source = lean_block(lines, d.line, stop)
            statement = header(source)
            doc = documentation(lines, d.line)
            detail = dict(symbol=d.name, module=module, declaration=d.kind, access=d.access,
                          signature=statement, doc=doc, module_doc=intro)
            if project == SHARED and is_proof:
                detail.update(uses=refs[d.name], used_by=users[d.name])
            elif is_proof:
                if not ("." + d.name).endswith("." + old.pop((path, d.line), "")):
                    raise ValueError(f"Stale earlier theorem at {path}:{d.line}. Check Guide/Theorems.csv.")
            if is_proof and (project, d.name) in footprints:
                detail["transitive_axioms"] = footprints[project, d.name]
            if key in methods:
                detail.update({k: methods[key][k] for k in ("question", "technique")})
            summary = detail.get("question") or doc or intro.partition("\n")[0].lstrip("# ") or statement
            yield Item(key, "proof" if is_proof else "definition", d.name, path, d.line, end,
                       project=project, summary=short(summary), source=source, details=detail)
    if old:
        raise ValueError(f"Missing theorem in {next(iter(old))[0]}. Check Guide/Theorems.csv.")


def clean(row):
    return {k: v for k, v in row.items() if v not in ("-", "")}


def publications(paths):
    sections, connections = defaultdict(list), defaultdict(list)
    for s in rows("Guide/Sections.csv"):
        sections[s["id"]].append({"page": int(s["page"]), "heading": s["heading"]})
    for d in rows("Guide/Dependencies.csv"):
        for side in ("from", "to"):
            connections[d[side]].append(d)
    indexed = set()
    for r in rows("Guide/Papers.csv"):
        num = r["id"]
        indexed.add(r["pdf"])
        detail = dict(clean(r), sections=sections[num], dependencies=connections[num])
        detail.pop("id")
        yield Item("paper:" + num, "paper", r["title"], r["pdf"],
                   summary=short(r["theme"] + " · Lean coverage · " + r["checked_scope"]), details=detail)
    questions = {row[0]: row[1:] for row in QUESTIONS}
    for r in rows("maps/systems.tsv"):
        indexed.add(r["pdf"])
        detail = clean(r)
        detail.pop("id")
        detail["page"] = int(detail["page"])
        yield Item("system:" + r["id"], "paper", r["title"], r["pdf"],
                   summary=r["question_or_result"], page=int(r["page"]), details=detail)
        if r["id"] in questions:
            title, technique, scope = questions[r["id"]]
            yield Item("open:system:" + r["id"], "open", title, r["pdf"], summary=technique, page=24 if r["id"]=="replacement" else None,
                       details=dict(technique=technique, scope=scope, context="system:" + r["id"]))
    for md, (key, title) in BOOKS.items():
        pdf = md[:-3] + ".pdf"
        indexed.add(pdf)
        yield Item("book:" + key, "book", title, pdf, summary=md, details={"editable_source": md})
    for path in paths:
        if path.endswith(".pdf") and path not in indexed:
            yield Item("pdf:" + path, "paper", Path(path).stem.replace("_", " "), path)
    for r in rows("maps/foundations.tsv"):
        kind = "open" if r["status"] == "open" else "result"
        detail = clean(r)
        detail.pop("id")
        detail.pop("source")
        yield Item("result:" + r["id"], kind, r["statement"], r["source"],
                   summary=short(r["technique"] + " · " + r["scope"]), details=detail)


def slug(name):
    return re.sub(r"[\W_]+", "-", name.casefold()).strip("-") or "start"


MARKDOWN = re.compile(r"^(#{1,6})\s+(.+)$")
TEX = re.compile(r"^\\(?:pg\{[^}]*\}\{[^}]*\}|(?:sub)?section\*?|sub)\{(.+)\}$")


def headings(lines, markdown):
    fence = ""
    for i, line in enumerate(lines):
        if markdown:
            if fence:
                if line.startswith(fence):
                    fence = ""
            elif line.startswith(("~~~", chr(96) * 3)):
                fence = line[:3]
            elif m := MARKDOWN.match(line):
                yield i, len(m[1]), m[2].strip()
        elif m := TEX.match(line):
            yield i, (2 if line.startswith("\\sub") else 1), m[1]


def writings(paths):
    for path in paths:
        if not path.endswith((".md", ".tex")):
            continue
        lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
        marks = list(headings(lines, path.endswith(".md")))
        if not marks or (marks[0][0] and any(x.strip() for x in lines[:marks[0][0]])):
            marks.insert(0, (0, 0, Path(path).stem.replace("_", " ")))
        guide = (path in ("THEORY.md", "ATTRIBUTION.md") or path.endswith("README.md") or path.startswith(("Guide/", "maps/", "distinctions-lean/"))
                 or (path.startswith("Books/") and path not in BOOKS and path.endswith(".md")))
        seen = Counter()
        chapter = -1
        for pos, (i, level, title) in enumerate(marks):
            stop = marks[pos+1][0] if pos+1 < len(marks) else len(lines)
            source = "\n".join(lines[i:stop])
            extra = {}
            if path in BOOKS:
                if level == 1:
                    chapter += 1
                book, name = BOOKS[path]
                extra.update(book="book:" + book, volume=name, chapter=chapter)
            entry = f"text:{path}#{slug(title)}"
            seen[entry] += 1
            if seen[entry] > 1:
                entry += f"~{seen[entry]}"
            intro = re.sub(r"<!--.*?-->", "", "\n".join(lines[i+bool(level):stop]), flags=re.S)
            kind = "guide" if guide else "section"
            if path.startswith(SHARED + "/") and (("proof obligations" in title.lower())
                    or ("remains open" in title.lower()) or (path.endswith("/FOLLOW_UPS.md") and level == 2)):
                kind = "open"
            yield Item(entry, kind, title, path, i+1, stop, summary=short(intro), source=source, details=extra)
            if path == "maps/PROBLEMS.md" and "open" in title.lower():
                for n in range(i+1, stop):
                    if m := re.match(r"- \*\*(.+?)\*\*\s*(.*)", lines[n]):
                        key = "open:" + slug(m[1])
                        yield Item(key, "open", m[1], path, n+1, n+1,
                                   summary=short(m[2]), source=lines[n])


def pdf_pages(paths, exact=None):
    for path in paths:
        if not path.endswith(".pdf"):
            continue
        prefix = f"page:{path}:"
        if exact and not exact.startswith(prefix):
            continue
        text_path = ROOT / Path(path).with_suffix(".txt")
        for page, source in enumerate(paper_text.pages(text_path), 1):
            key = prefix + str(page)
            if not exact or exact == key:
                yield Item(key, "page", f"{Path(path).stem.replace('_', ' ')} · {page}",
                           path, page=page, summary=short(source), source=source)


def connect(items):
    """Index only explicit editorial links. Keep them separate from proof dependencies."""
    targets = defaultdict(dict)
    for r in items.values():
        if r.project:
            targets[r.path][r.title.split(".")[-1]] = r.id
    for r in items.values():
        d = r.details
        if r.id.startswith("system:") and "declaration" in d:
            names = [d["declaration"]]
        elif r.id.startswith("result:") and "declarations" in d:
            names = [targets[d["lean_file"]][name] for name in d["declarations"].split()]
        else:
            continue
        for name in names:
            d.setdefault("related_lean", []).append(name)
            items[name].details.setdefault("catalog_entries", []).append(r.id)


def catalog(kinds=(), path="", project="", pdf=False, show=None):
    include = set(kinds or KINDS)
    prefix = path.casefold()
    inventory = list(files())

    def candidates():
        if include & {"proof", "definition"} or show:
            yield from declarations(inventory)
        if project and not show:
            return
        if include & {"book", "result", "paper", "open"} or show:
            yield from publications(inventory)
        if include & {"section", "guide", "open"}:
            yield from writings(inventory)
        if (pdf and "page" in include) or "page" in kinds or (show and show.startswith("page:")):
            yield from pdf_pages([p for p in inventory if p.casefold().startswith(prefix)], show)

    result = {}
    for r in candidates():
        if r.id in result:
            raise ValueError(f"Duplicate ID {r.id}. Check source headings or declaration names.")
        result[r.id] = r
    if show or ({"proof", "definition", "paper", "result"} <= include and not project):
        connect(result)
    return {r.id: r for r in result.values() if r.kind in include
            and (not project or r.project == project) and r.path.casefold().startswith(prefix)}


# Search aliases are hints, never stored as statements or proof dependencies.
ALIASES = {
    "Distinctions.Observer.ReturnPath.opposing": "golden ratio opposite launches readers fair tape agreement",
    "Distinctions.Observer.ReturnArrow.alignment": "shared thermodynamic arrow of time endpoint costs common direction",
    "Distinctions.Observer.ReturnArrow.endpoint": "classical information cost relative entropy report preference",
    "Distinctions.Observer.ReturnArrow.tie": "sharp preparation threshold zero error equality",
    "Distinctions.Observer.ReturnErase.direct": "reversible erasure reach radius clearing bit dirty register",
    "Distinctions.Observer.ReturnHome.read_again": "two visit echo relay return crossed records",
    "Distinctions.Observer.ReturnHome.Defect.cannot_heal": "self repair disagreement recovery mismatch healing",
    "Distinctions.Observer.ReturnHome.Orbit.one_probe": "one local two bit comparison global state recurrence",
    "Distinctions.Observer.ReturnHome.Orbit.sharp": "ring cycle exact period recurrence single bit defect even odd",
    "Distinctions.Observer.ReturnEcho.minimum_packets": "echo calendar minimum export packet count storage",
    "Distinctions.Observer.ReturnRoom.Mask.forty_eight": "recycle two records without reset 48 updates",
    "Distinctions.Observer.ReturnCarrier.seven": "seven timings quantum gate three qubit swap",
    "Distinctions.Observer.ReturnCarrier.two_ways": "six pulses interrupted exchange restoration",
    "Distinctions.Observer.EncounterRecoil.balanced": "integer recoil bounded ends",
    "Distinctions.Observer.EncounterEntropy.balance": "correlated finite entropy balance",
    "Distinctions.Observer.EncounterEntropy.finite_comparison": "finite controller Gibbs reservoir energy",
    "Distinctions.Observer.EncounterDefect.trace_square": "repeated contraction Gram loss",
    "Distinctions.Observer.EncounterTurn.signed_sharp": "signed directional gains common decoder",
    "Distinctions.Observer.Encounter.sixteenth": "five visits permanent readiness one sixteenth",
    "Distinctions.Observer.Encounter.floor_of_zero": "conditional spectral rounding zero history floor",
    "Distinctions.Observer.Encounter.different_arms": "unequal independent arms trace disk",
    "Distinctions.Observer.EncounterCycle.comparison": "six visits sixteen spins wrong order",
    "Distinctions.Observer.EncounterAngular.least": "angular modes triplet minimum dimension",
    "Distinctions.Observer.EncounterLoan.reciprocal": "reciprocal loans occupied lenders",
    "Distinctions.Observer.EncounterPartner.optimum": "fresh distributed bisector compromise",
    "Distinctions.Observer.EncounterTraffic.sharp": "lifetime new core opposing job",
    "Distinctions.Observer.Renewal.Sweep.every_cycle": "five old cores freshness stale jobs guard flanks renewal obstruction",
    "Distinctions.Observer.Renewal.Sweep.cycle": "moving shell deadlines three stroke renewal packet cycle autonomous preparation gap",
    "Distinctions.Observer.Renewal.Sweep.snapshot_gap": "frozen snapshots late reader missed crossing",
    "Distinctions.Observer.AccessVisit.criterion": "two copy access bound qubit receiver conserved control",
    "Distinctions.Observer.Borrow.packet_criterion": "borrowed packet exchange criterion antisymmetric",
    "Distinctions.Observer.Borrow.Stock.minimum": "exchange closure width three four",
    "Distinctions.Observer.RenewalCut.coherent_iff": "pending strings stock capacity cut",
    "Distinctions.Observer.WriterOmission.minimum_arc": "writer phase angle minimum spectral radius",
    "Distinctions.Observer.WriterOmission.repeated": "missing middle operation omission fidelity writer",
    "Distinctions.Observer.Refill.optimum_fidelity": "hidden port process fidelity trine",
    "Distinctions.Observer.Refill.report_optimum": "reported pair fixed port partition",
    "Distinctions.Observer.MotionRank.exact_support": "singlet distinct ranks preparation weight",
    "Distinctions.Observer.RenewalParity.fair_mixture": "parity grid path fair signs joint novelty",
    "Distinctions.Observer.MatchingRate.entropy_iff_cover": "hidden Bell pairings Hamming balls permutation addresses entropy",
    "Distinctions.Observer.MatchingRate.entropy_iff_collision": "uniform subfamilies inverse purity spectral entropy",
    "Distinctions.Observer.NoiseWord.three_qubit": "noise word three Kraus qubit operations contraction",
    "Distinctions.Observer.NoiseWord.Example.shortest_contraction": "Hadamard dephasing shortest contraction",
    "Distinctions.Observer.ResetRank.one_order": "ordered reset tests rank 14",
    "Distinctions.Observer.ResetRank.both_orders": "ordered reset tests rank 16",
    "Distinctions.Observer.FirstRows.Supports.dimension": "coherent first fault memory dimension first replacement converse returning register golden angle",
    "Distinctions.Observer.FirstRows.Supports.perfect": "zero error perfect repair signed pulse history",
    "Distinctions.Observer.FirstCorner.price": "last diagonal three products matrix unit correction",
    "Distinctions.Observer.Deadline.separation": "one bit recoding binary channel catch up two flag packet missed deadlines oracle helper cap six jobs",
    "Distinctions.Observer.Deadline.three_fresh": "current flags only three missed deadlines six visits separation catch up packet necessary",
    "Distinctions.Observer.Deadline.unknown": "isolated missed reports unknown launch deadlines appointment timing",
    "Distinctions.Observer.Deadline.asymmetric": "unequal budgets missed contacts known start",
    "Distinctions.Observer.Deadline.fresh_unknown": "two missed flags without catch up single bit restart",
    "Distinctions.Observer.ProbeScale.cutoff": "square root probe schedule block length regression integer rounding",
    "Distinctions.Observer.ProbeScale.run_rate": "adaptive probe cost switching path mistakes repair upper bound",
    "Distinctions.Observer.Transfer.optimum": "occupied carrier Bell fidelity new bit transfer accuracy tradeoff when every cell is taken",
    "Distinctions.Observer.Transfer.odd_miss": "odd dimension error occupied carrier",
    "Distinctions.Observer.PartnerChange.selector": "partner change coherence alternating cycles parity selector Choi",
    "Distinctions.Observer.FormationExchange.ResourcePair.optimum": "survivors single parent confidence curve assisted PPT history ancestry shared entanglement formation",
    "Distinctions.Observer.FormationExchange.ResourcePair.decision": "binary ancestry accuracy yes no classification",
    "Distinctions.Observer.FormationExchange.Comparison.maximum": "local exclusion parent labels unassisted",
    "Distinctions.Observer.MemorySwitch.signal": "memory switch cluster connectivity delivered letter lag random cluster",
    "Distinctions.Observer.PersistenceGradient.separation": "persistence gradient entanglement witness trace distance",
    "Distinctions.Observer.LearnerBlocks.minimum": "quantum encoding reduction adaptive dates optimum collision reset laws",
    "Distinctions.Observer.CollisionSchedule.calendar": "unequal mistake budgets fixed dates",
    "Distinctions.Observer.LearnerGate.Spectrum.realization": "learner Hamiltonian reversal gate Schrodinger",
    "Distinctions.Observer.ServiceGate.sharing_gate": "physical gate construction sharing hidden partners cloner",
    "Distinctions.Observer.ServiceGate.Window.scan": "waiting time word trigger window",
    "Distinctions.Observer.MovingCode.circles": "great circle moving code spinors",
    "Distinctions.Observer.Scheduled.minimum": "adaptive encoding schedule mistakes 3m",
    "Distinctions.Observer.MarkedReturn.accounting": "coherent returns phase average identity",
    "Distinctions.Observer.Formation.Fidelity.formation": "observer preparation formation entropy cost recovery",
    "Distinctions.Observer.ColdTime.first_hit": "cold supply correlation time spectral moments",
    "Distinctions.Memory.Registration.geometry": "memory geometry reversible registration ball orbit coverage",
    "Distinctions.Memory.Registration.bit_or_three": "memory dimension interval or three dimensional ball",
    "Distinctions.Memory.Registration.qubit": "single qubit Bloch ball state space directional probabilities",
    "Distinctions.Observer.ThreeRepair.service": "three tests slow repair inverse error ordinary handoff",
    "Distinctions.Observer.RepairLaw.service": "two tests slow repair inverse error delayed handoff",
    "Distinctions.Observer.RawService.exact_limit": "crossed wires connections equal thirds score 2/27",
    "Distinctions.Observer.RawScore.gram_guarantee_iff": "score threshold 1/16 leakage margin",
    "Distinctions.Observer.ForcedClock.width": "hidden clock age memory dimensions",
    "Distinctions.Observer.ToneExchange.detailed_balance_iff": "frequency geometric sign ratios",
    "Distinctions.Blind.order_iff": "joint order invisible local readers",
    "Distinctions.Fifty.expected_prices": "rank 37 sites permutations 64 65 expected parity cost",
    "Planar/Lean:Distinctions.ben_av_conjecture_3_3": "planar frames conjecture critical exponent",
    "Distinctions.Observer.Inverse.two_times": "two times identification action",
    "Distinctions.Observer.Shutter.mixed_zero_wrong_quarter": "dephasing shutter quarter four wires",
    "paper:12b": "adaptive query complexity fixed panel 3921225 792 experiments",
    "book:journey": "history origin how we got here",
    "book:monograph": "book theory introduction",
}
STOP = frozenset("a an and are as at be by can do does for from how in is it of on or the to what when which why with".split())
CAMEL = re.compile(r"(?<=[a-z])(?=[A-Z])")
TOKENS = re.compile(r"[^\W_]+|[∀∃≥≤≠→↔∩∪∑∏∈⊆⊂∇√]")


def fold(s):
    return unicodedata.normalize("NFKC", s).casefold()


def words(s):
    return TOKENS.findall(fold(s))


def snippet(source, terms):
    for line in source.splitlines():
        if terms.intersection(words(line)):
            return short(line)
    return ""


def search(items, query, literal=False):
    if not query:
        return [(r, r.summary) for r in sorted(items.values(), key=lambda r: r.id)]
    phrase = fold(query)
    terms = set(words(query))
    terms = terms - STOP or terms
    hits = retrieval.rank(items, query, literal, ALIASES)
    for r in items.values():
        if r.kind in ("book", "paper"):
            continue
        d = r.details
        primary = (r.title, d.get("question", ""), ALIASES.get(r.id, ""))
        high = " ".join(primary)
        low = " ".join([r.id, r.path, r.summary, d.get("technique", ""), d.get("doc", ""),
                        d.get("volume", ""), d.get("scope", ""), d.get("outside_scope", ""),
                        d.get("module_doc", ""), d.get("lean_scope", "")])
        lookup = fold(" ".join((high, low, r.source)))
        if (literal or not terms) and phrase not in lookup:
            continue
        present = {word for word in terms if word in lookup}
        if terms and not present:
            continue
        if not literal and len(terms) > 1 and len(present) * 3 < len(terms):
            continue
        title_terms = set(words(CAMEL.sub(" ", high)) + words(high))
        hit = len(title_terms & terms)
        meta = len(set(words(CAMEL.sub(" ", low))) & terms)
        score = 20 * hit + 5 * meta
        score += 120 * (fold(r.id) == phrase or fold(r.title) == phrase)
        score += 65 * (fold(r.title).rsplit(".", 1)[-1] == phrase)
        score += 45 * any(phrase in fold(x) for x in primary)
        score += 15 * (phrase in lookup)
        score += 14 * bool(d.get("question"))
        score += 20 * (r.id in ALIASES and terms.issubset(set(words(ALIASES[r.id]))))
        score += 10 * (r.kind in ("result", "open"))
        score += 9 * (r.path in BOOKS)
        if not literal and terms and not terms.issubset(title_terms):
            # Require whole words for body matches, while accepting symbol fragments.
            raw = set(words(lookup)) | title_terms
            whole = {t for t in present if t in raw or
                     (len(t) >= 3 and t in fold(high + " " + r.id))}
            if not whole or (len(terms)>1 and 3*len(whole) < len(terms)):
                continue
            if len(whole) < len(terms):
                score = (score + 2*len(whole)) * (len(whole)/len(terms))**2
        context = r.summary
        if literal and phrase in fold(r.source):
            context = next((short(s) for s in r.source.splitlines() if phrase in fold(s)), r.summary)
        elif hit < len(terms) and not terms.issubset(set(words(r.summary)) | title_terms):
            context = snippet(r.source, terms - title_terms) or context
        hits.append((-score, r.id, r, context))
    return [(r, context) for _, _, r, context in sorted(hits)]


def resolve(items, key):
    if key in items:
        return items[key]
    choices = [r for r in items.values() if r.project and
               (r.title == key or r.title.endswith("." + key))]
    if len(choices) == 1:
        return choices[0]
    if choices:
        names = "\n  ".join(sorted(r.id for r in choices)[:12])
        raise ValueError(f"Ambiguous name {key}. Use a full ID such as\n  {names}")
    raise ValueError(f"No entry for {key}. Search a shorter term and copy the result ID.")


def parse(argv):
    parser = argparse.ArgumentParser(
        description="Search the repository from any directory. See Guide/Search.md for the JSON contract.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Examples from the repository root
  python3 tools/find.py "memory geometry"
  python3 tools/find.py repair --kind proof --limit 5 --json
  python3 tools/find.py --show ThreeRepair.service
  python3 tools/find.py --kind open
  python3 tools/find.py --show paper:12b --json""",
        allow_abbrev=False)
    parser.add_argument("query", nargs="*", help="words, symbol, or identifier")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="ID", help="show one record by ID or unique Lean suffix")
    mode.add_argument("--stats", action="store_true", help="count records in the selected catalog")
    parser.add_argument("--kind", action="append", choices=KINDS, default=[], help="select a kind, repeat for a union")
    parser.add_argument("--path", default="", help="case-insensitive repository path prefix")
    parser.add_argument("--project", choices=PROJECTS, default="", help="only this Lean project")
    parser.add_argument("--limit", type=int, default=10, help="results per page (default 10)")
    parser.add_argument("--offset", type=int, default=0, help="skip this many ranked results")
    parser.add_argument("--literal", action="store_true", help="keep the search terms together, including punctuation")
    parser.add_argument("--json", action="store_true", help="emit one UTF-8 JSON object")
    parser.add_argument("--pdf", action="store_true", help="also return individual pages from the indexed text")
    if not argv:
        parser.print_help()
        raise SystemExit(0)
    a = parser.parse_args(argv)
    a.query = " ".join(a.query).strip()
    if a.literal and not a.query:
        parser.error("--literal needs a search term")
    if a.query and (a.show is not None or a.stats):
        parser.error("use a query, --show or --stats separately")
    if a.limit < 1 or a.offset < 0:
        parser.error("--limit must be positive and --offset cannot be negative")
    if a.project and any(k not in ("proof", "definition") for k in a.kind):
        parser.error("--project selects Lean items only. Use --kind proof or --kind definition.")
    if a.pdf and (a.project or (a.kind and "page" not in a.kind)):
        parser.error("--pdf needs page records. Drop --project or add --kind page.")
    if a.show == "":
        parser.error("--show needs an ID")
    return a


def run(a):
    items = catalog(a.kind, a.path, a.project, a.pdf, a.show)
    if a.stats:
        return {"version": 1, "operation": "stats", "total": len(items),
                "kinds": Counter(r.kind for r in items.values()),
                "projects": {p: Counter(r.kind for r in items.values() if r.project == p)
                             for p in PROJECTS if any(r.project == p for r in items.values())}}
    if a.show is not None:
        r = resolve(items, a.show)
        return {"version": 1, "operation": "show", "total": 1, "results": [r.record(full=True)]}
    hits = search(items, a.query, a.literal)
    results = [dict(r.record(), snippet=context) for r, context in hits[a.offset:a.offset+a.limit]]
    return {"version": 1, "operation": "search", "total": len(hits), "query": a.query,
            "limit": a.limit, "offset": a.offset, "results": results}


def display(data):
    if data["operation"] == "stats":
        print(f"{data['total']} records")
        for k, n in sorted(data["kinds"].items()):
            print(f"  {n:>5}  {k}")
        for p, counts in data["projects"].items():
            if counts:
                print(f"{p} · " + " · ".join(f"{n} {k}" for k, n in counts.items()))
        return
    if not data["total"]:
        print("No matches. Try fewer words or remove a filter.")
        return
    for r in data["results"]:
        loc = r["path"]
        if "line" in r:
            loc += f":{r['line']}"
        if "page" in r:
            loc += f"#page={r['page']}"
        print(f"{r['kind']}  {r['id']}")
        if not r.get("project") and ("source" not in r or "snippet" in r):
            print(f"  {short(r['title']) if 'snippet' in r else r['title']}")
        print(f"  {loc}")
        if r.get("evidence_page") and r["evidence_page"] != r.get("page"):
            print(f"  Catalog evidence · {r['path']}#page={r['evidence_page']}")
        if r.get("text_path") and r["kind"] != "page":
            print("  Text · " + r["text_path"])
        if "snippet" in r:
            if r["snippet"]:
                print("  " + r["snippet"])
        else:
            for key in ("question", "question_or_result", "terms", "technique", "scope", "checked_scope",
                        "outside_scope", "lean_scope", "editable_source", "source_edition", "lean_file",
                        "locator", "context", "volume", "chapter", "module_doc", "doc"):
                if r.get(key) or r.get(key) == 0:
                    print(f"  {key.replace('_', ' ')} · {r[key]}")
            for k in ("catalog_entries", "related_lean"):
                if k in r:
                    print("  " + k.replace("_", " ") + " · " + ", ".join(r[k]))
            for d in r.get("sections", ()):
                print(f"  p. {d['page']}  {d['heading']}")
            if "source" in r:
                print("\n" + r["source"])
            for edge in ("uses", "used_by"):
                for rel, ids in r.get(edge, {}).items():
                    for symbol in ids:
                        print(f"  {edge}  {rel}  {symbol}")
    if data["operation"] == "search":
        end = min(data["total"], data["offset"] + len(data["results"]))
        if not data["results"]:
            print(f"Offset exceeds the {data['total']} matches. Reduce --offset.")
        elif end < data["total"]:
            print(f"{data['total']} matches. Continue with --offset {end}.")


def main(argv):
    a = parse(argv)
    try:
        data = run(a)
        if a.json:
            print(json.dumps(data, ensure_ascii=False, sort_keys=True))
        else:
            display(data)
        return 0 if data["total"] or a.stats else 1
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        print(f"find.py: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    try:
        sys.stdout.reconfigure(encoding="utf-8")
        sys.exit(main(sys.argv[1:]))
    except BrokenPipeError:
        sys.exit(0)
