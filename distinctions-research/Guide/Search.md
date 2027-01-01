# Find a proof, a paper or a passage

Start with [the theory](../THEORY.md) if you are trying to place a result in the larger argument. For a concrete question, use ordinary words.

~~~sh
python3 -B tools/find.py 'system that repairs itself as parts are replaced'
python3 -B tools/find.py 'self-organization' --kind paper
python3 -B tools/find.py --show system:replacement --json
~~~

The finder searches text from **all 128 PDFs** by default. Each paper appears once. Open the matching page for the passage or the separate catalog evidence page for the main result. The [offline browser](../Explore.html) also indexes all 60 systems papers by page. The [idea map](../maps/systems.tsv) lists common terms, results and restrictions.

In the [offline theorem finder](../Explore.html), try **one machine responds four times**. The book passage takes you to the experiment behind the number. Select *Lean result* to search proofs instead, or clear the search and try **repair**. Use *Uses* to follow a proof to its ingredients and *Used by* to see where the result goes next.

## Trace a repair proof from the terminal

A reliable handoff can force a long wait for repair. Does that conclusion depend on allowing a **delayed** job?

From the repository root, run

~~~sh
python3 tools/find.py 'inverse error' --kind proof --limit 2
~~~

Two theorems named `service` head the list. The version in [RepairLaw](../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L208) uses two protected tests and a delayed job. [ThreeRepair](../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L110) needs a third test and works with ordinary jobs. To read the second proof and identify its ingredients, ask for the qualified name.

~~~sh
python3 tools/find.py --show ThreeRepair.service
~~~

Below the proof, the finder lists three dependencies. Follow `ThreeRepair.finite` for the error estimate and `RepairLaw.from_window` for the conversion to an expected number of attempts. The [worked example](../Books/REPAIR.md) explains which attempts count and why we still need a clock to convert the bound into seconds.

## Find a passage

Python 3.11 or later suffices. The finder reads both books, Markdown and TeX sources, the paper catalogs and all four Lean projects directly from the checkout. It runs offline without a Lean installation.

| Goal | Command |
|---|---|
| Identify the paper behind a number | `python3 tools/find.py '3,921,225' --kind section` |
| See the paper’s contents, proof coverage and limits | `python3 tools/find.py --show paper:12b` |
| Locate the opening of the journey | `python3 tools/find.py 'Before there was an object' --path Books/` |
| Compare definitions of test protection | `python3 tools/find.py 'Protects' --kind definition` |
| Search for an exact fraction | `python3 tools/find.py '2/27' --literal` |
| List the indexed open problems | `python3 tools/find.py --kind open --limit 100` |
| Count entries by project and kind | `python3 tools/find.py --stats` |

Search ignores case and reduces common word endings. A partial match can win if a few informative words identify the right paper. For papers the finder weights rare terms, discounts repetition and document length, then adds credit for titles, common synonyms and the catalog description. Proof searches give extra weight to symbols and curated questions. Use `--literal` for a phrase with punctuation.

Copy a result ID into `--show` to retrieve the same item. A shorter Lean suffix works only when it identifies one entry. Text IDs depend on heading names and the order of repeated headings.

Repeat `--kind` to include several kinds. Choose from `book`, `paper`, `section`, `guide`, `result`, `open`, `proof`, `definition` and `page`. Use `--path` for a path prefix or `--project` for one Lean package. Its name is the directory, such as `Planar/Lean`.

An `open` entry can be a mathematical question, a modeling assumption worth testing or a step awaiting formalization. Check the source for what remains unresolved in this collection.

**PDF pages.** Add `--pdf` to also return individual matching pages, or use `--kind page` to restrict results to pages. Both use the plain text beside each PDF. A line such as `[[page 12]]` marks the twelfth physical page. A normal search needs only Python. These are reading copies, so confirm equations in the PDF.

~~~sh
python3 tools/find.py 'parity' --kind page --path Systems/What_Rank_Misses.pdf
~~~

The [text inventory](../maps/text.tsv) binds each text file to its PDF by hash. Multiple columns, mathematical typesetting and figure labels may read out of order.

## Read the answer as data

Add `--json` to receive a single UTF-8 object. This command prints the three shared-library proofs that the ordinary-job result references directly.

~~~sh
python3 tools/find.py --show Distinctions.Observer.ThreeRepair.service --json |
  python3 -c 'import json, sys
proof = json.load(sys.stdin)["results"][0]
print(*proof["uses"]["direct"], sep="\n")'
~~~

Version 1 always returns `version`, `operation` and `total` on a completed query.

| Operation | Data |
|---|---|
| `search` | `query`, `offset`, `limit`, `results`. The total counts all matches before pagination. By default the first ten appear. Use `--offset 10` for the next ten. |
| `show` | `results` contains one full record, including source text where available. |
| `stats` | `kinds` counts selected records. `projects` groups selected Lean records by package. |

Paper records include `text_path`. A search result can also have `page` for the closest passage and `evidence_page` for the page selected by the editors. On a full systems record, `terms` gives the searchable synonyms.

Each result has `id`, `kind`, `title`, `path` and `summary`. Paths start at the repository root. Source ranges use inclusive, one-based `line` and `end_line`. A page hit gives a one-based `page`. Use the snippet to locate a passage. Check the linked source before quoting it.

- A Lean record includes its `project`, `module`, `symbol`, `declaration`, `access`, `signature`, `source`, `doc` and `module_doc`. The signature reproduces the written header. Check the surrounding variables and definitions in the file for implicit assumptions.
- For each named proof, `transitive_axioms` lists the foundational axioms reached by Lean. An empty list means none. Use the [theorem table](../maps/lean/theorems.tsv) for batch queries. Mathematical hypotheses appear in the source.
- Shared proofs carry `uses` and `used_by`. Both distinguish `direct` from `via_helpers`. The [proof map](../maps/lean/README.md) explains the kernel export. Earlier projects omit these edges.
- A paper may list `related_lean` and a proof may list `catalog_entries`. These are editorial links. For example, `--show result:last` names a checked operator obstruction. The broader communication result remains a paper argument. For numbered papers, read `checked_scope` alongside `outside_scope`.

A successful query exits with code 0. A search with no matches returns an empty results list and exits with code 1. A bad ID, invalid options or a catalog error give code 2 and a diagnostic on standard error. For a stale proof graph follow [the rebuild instructions](Formalization.md).

[Source](../tools/find.py) · [Regression tests](../tools/test_find.py) · [Offline browser](../Explore.html)
