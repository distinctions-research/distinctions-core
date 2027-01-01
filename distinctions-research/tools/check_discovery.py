"""Release regression suite. Use new questions for a blind evaluation."""
from pathlib import Path

if __package__:
    from . import find
else:
    import find

QUESTIONS = [(r["query"], r["paper"]) for r in find.rows("tools/discovery.tsv")]


def check_catalog(items):
    systems = list(find.rows("maps/systems.tsv"))
    pairs = {row["pdf"]: row for row in find.rows("maps/text.tsv")}
    overview = (find.ROOT / "Systems/README.md").read_text(encoding="utf-8")
    assert len({r["id"] for r in systems}) == len(systems) == 60
    assert len({r["pdf"] for r in systems}) == len(systems)
    for row in systems:
        pair = pairs[row["pdf"]]
        assert pair["text"] == row["text"], row["id"]
        assert 1 <= int(row["page"]) <= int(pair["pages"]), row["id"]
        assert len({s.strip() for s in row["terms"].split(",") if s.strip()}) >= 4, row["id"]
        assert row["scope"] and row["question_or_result"], row["id"]
        record = items["system:" + row["id"]].record()
        assert record["text_path"] == pair["text"], row["id"]
        assert record["evidence_page"] == int(row["page"]), row["id"]
        assert f'({Path(row["pdf"]).name}#page={row["page"]})' in overview, row["id"]
        assert f'({Path(row["text"]).name})' in overview, row["id"]
        assert row["question_or_result"] in overview, row["id"]
    assert "open:system:replacement" in items


def main():
    assert len({q for q, _ in QUESTIONS}) == len(QUESTIONS) >= 20
    items = find.catalog()
    check_catalog(items)
    papers = {k: v for k, v in items.items() if v.kind == "paper"}
    misses = []
    for label, catalog in (("all", items), ("papers", papers)):
        ranks = []
        for query, key in QUESTIONS:
            results = [r.id for r, _ in find.search(catalog, query)]
            target = "system:" + key
            rank = results.index(target) + 1 if target in results else None
            ranks.append(rank)
            if rank is None or rank > 10:
                misses.append((label, query, target, rank))
            print(f"{label:6}  {key:14}  {rank}", flush=True)
        hits = sum(1 for rank in ranks if rank and rank <= 10)
        print(f"{label} · {hits}/{len(ranks)} in first ten · {ranks.count(1)} first")
    if misses:
        raise SystemExit(f"Discovery regression: {misses}")


if __name__ == "__main__":
    main()
