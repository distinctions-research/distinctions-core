"""Rank papers at document level and return one supporting page per PDF."""
import math
import re
import unicodedata
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from pathlib import Path

if __package__:
    from .paper_text import pages
else:
    from paper_text import pages

ROOT = Path(__file__).resolve().parents[1]
STOP = frozenset("""a about after all an and any are as at be been being by can could did do does
for from get had has have how i if in into is it its me my of on or our paper please show that
the their them there these they this to us want we what when where which who why will with would
you your""".split())
TOKEN = re.compile(r"[^\W_]+")
BREAK = re.compile(r"(?<=[a-z])-\s*\n\s*(?=[a-z])")


@lru_cache(maxsize=65536)
def stem(w):
    if w in {"populations", "population", "groups", "group", "communities", "community"}:
        return "populat"
    if w in {"disagree", "disagreement", "disagrees", "disagreeing", "disagreements"}:
        return "disagree"
    if w in {"itself", "themselves"}:
        return "self"
    if w.endswith("ies") and len(w) > 5:
        return w[:-3] + "y"
    if w.endswith("s") and len(w) > 4 and not w.endswith(("ss", "us", "is")):
        w = w[:-1]
    for ending in ("ing", "ed"):
        if len(w) >= len(ending) + 4 and w.endswith(ending):
            w = w[:-len(ending)]
            break
    if len(w) > 4 and w.endswith("e"):
        w = w[:-1]
    return w


def tokens(s):
    return [stem(x) for x in TOKEN.findall(s) if x not in STOP]


def fold(s):
    return " ".join(unicodedata.normalize("NFKC", s).casefold().split())


# The page frequencies are kept separately from the reading copies.
# Unpacked searches only decode the rows for words in the user's query.
POSTINGS = ROOT / "maps/word_pages.tsv"


def index_text():
    table = {}
    files = []
    for line in (ROOT / "maps/text.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        pdf, text = line.split("\t")[:2]
        number = len(files)
        length = 0
        for n, sheet in enumerate(pages(ROOT / text), 1):
            freq = Counter(tokens(fold(BREAK.sub("", sheet))))
            length += freq.total()
            for term, count in freq.items():
                rows = table.setdefault(term, {})
                rows.setdefault(number, []).append(str(n) if count == 1 else f"{n}:{count}")
        files.append(f"@{number}\t{pdf}\t{length}")
    yield from files
    for term in sorted(table):
        yield term + "\t" + " ".join(f"{i}=" + ",".join(v) for i,v in table[term].items())


@lru_cache(maxsize=1)
def index():
    lengths, entries = [], {}
    for line in POSTINGS.read_text(encoding="utf-8").splitlines():
        token, value = line.split("\t", 1)
        if token.startswith("@"):
            path, length = value.split("\t")
            lengths.append((path,int(length)))
        else:
            entries[token] = value
    return lengths, entries


def query_pages(terms):
    lengths, entries = index()
    data = {p: ({}, Counter(), length) for p,length in lengths}
    for token in sorted(terms):
        for block in entries.get(token, "").split():
            doc, hits = block.split("=")
            page_counts, counts, _ = data[lengths[int(doc)][0]]
            for hit in hits.split(","):
                page, _, count = hit.partition(":")
                freq = int(count or 1)
                page_counts.setdefault(int(page), {})[token] = freq
                counts[token] += freq
    return data


@lru_cache(maxsize=160)
def passages(path):
    return tuple(pages(ROOT / Path(path).with_suffix(".txt")))



def excerpt(text, terms, exact):
    normalized = fold(text)
    pos = normalized.find(exact)
    if pos < 0:
        pos = next((m.start() for m in TOKEN.finditer(normalized)
                    if stem(m[0]) in terms), 0)
    start = max(0, pos - 50)
    if start:
        start = normalized.rfind(" ", 0, start) + 1
    text = " ".join(unicodedata.normalize("NFKC", text).split())
    end = start + 194
    return ("…" if start else "") + text[start:end].strip() + ("…" if len(text) > end else "")


def rank(items, query, literal=False, aliases=None):
    """Use document frequency across the selected papers. One hit per PDF."""
    docs = [r for r in items.values() if r.kind in ("book", "paper")]
    if not docs:
        return []
    phrase = fold(query)
    terms = set(tokens(phrase))
    data = query_pages(terms)
    parsed, df = [], Counter()
    for r in docs:
        d = r.details
        title, names = fold(r.title), fold(d.get("terms", "") or (aliases or {}).get(r.id, ""))
        desc = fold(" ".join([r.id, r.path, r.summary, d.get("question_or_result", ""),
                              d.get("scope", ""), d.get("technique", ""), d.get("outside_scope", ""),
                              " ".join(s["heading"] for s in d.get("sections", ())) ]))
        groups = [set(tokens(t)) for t in (title, names, desc)]
        sheets, counts, length = data[r.path]
        df.update(t for t in terms if counts[t] or any(t in g for g in groups))
        parsed.append((r, title, names, desc, groups, sheets, counts, length))
    avg = max(1, sum(x[-1] for x in parsed) / len(docs))
    idf = {t: 1 + math.log((len(docs)+1) / (df[t]+1)) for t in terms}
    hits = []
    for r, title, names, desc, groups, sheets, counts, length in parsed:
        exact = any(phrase in s for s in (title, names, desc, fold(r.id)))
        if literal or not terms:
            candidates = [n for n,page in enumerate(passages(r.path), 1) if phrase in fold(page)]
            if not exact and not candidates:
                continue
            best = candidates[0] if candidates else None
            score = 65 + 30 * (phrase in title) + 40 * bool(candidates)
        else:
            match = {t for t in terms if counts[t] or any(t in g for g in groups)}
            if not match and not exact:
                continue
            # BM25 length normalization on the paper, plus title, synonyms and synopsis.
            k = 1.2 * (0.25 + 0.75 * length/avg)
            score = sum(idf[t] * (4.2 * counts[t] / (counts[t] + k) +
                        10 * (t in groups[0]) + 10 * (t in groups[1]) +
                        4 * (t in groups[2])) for t in sorted(match))
            score *= 0.35 + 0.65 * len(match)/len(terms)
            score += 25 * (phrase in names) + 33 * (phrase in title)
            if phrase in names.split(", "):
                score += 32

            def relevance(n):
                freq = sheets[n]
                return sum(idf[t] * (1 + min(3, freq[t])/6) for t in sorted(freq))

            best = max(sorted(sheets), key=relevance, default=None)
            if best and phrase in fold(passages(r.path)[best-1]):
                score += 18
            elif r.page and (match <= groups[1] | groups[0] or
                             len(match & groups[1]) >= max(2, len(match) / 2)):
                best = None
        score += 300 * (phrase in {title, fold(r.id)})
        context = excerpt(passages(r.path)[best-1], terms, phrase) if best else r.summary
        hits.append((-score, r.id, replace(r, page=best or r.page), context))
    return hits


if __name__ == "__main__":
    import argparse
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--write", action="store_true", help="rebuild page frequencies")
    data = "\n".join(index_text()) + "\n"
    if arg.parse_args().write:
        POSTINGS.write_text(data, encoding="utf-8")
    elif data != POSTINGS.read_text(encoding="utf-8"):
        raise SystemExit("Stale word index. Run tools/retrieval.py --write.")
    print(f"Indexed {len(index()[0])} papers and books with {len(index()[1]):,} search terms")
