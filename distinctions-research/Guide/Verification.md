# Reproduce the checks

The quickest check answers a practical question. Did this copy arrive intact, with its proofs, figures and data? Extract the archive into an empty folder and run the commands below from the repository root. Use Python 3.11 or later with assertions enabled and a recent Node.js. The numerical examples were tested with Python 3.12.

For a theorem you can compile right away, start with [the short checks](QuickCheck.md). See [the four build jobs](Formalization.md) for toolchain versions and replay coverage.

## Check the distributed files

~~~sh
python3 -B tools/check_release.py
python3 -B tools/verify.py lint
python3 -B tools/flagships.py
python3 -B tools/theorems.py
python3 -B tools/paper_text.py
python3 -B tools/retrieval.py
python3 -B Books/check_journey.py
python3 -B tools/check_discovery.py
python3 -B tools/index_lean.py --check
python3 -B tools/explore.py --check
python3 -B tools/editing.py --report
python3 -B tools/check_edition.py
python3 -B tools/test_find.py
python3 -B tools/check_renewal.py
node tools/check_labs.cjs
node tools/check_sweep.cjs
node tools/check_visits.cjs
node tools/check_arrow.cjs
node tools/check_ring.cjs
node tools/check_bit.cjs
python3 -B tools/check_population.py
node tools/check_population.cjs
python3 -B tools/check_turn.py
node tools/check_sphere.cjs
node tools/check_explorer.cjs
~~~

| Check | What a pass tells you |
|---|---|
| Inventory | Files match [SHA256SUMS](../SHA256SUMS) and the nested packet manifests. Markdown destinations, catalog paths, PNG chunks and data archives pass the [release checks](../tools/check_release.py). |
| Proof index | The saved graph matches the source fingerprint. To check proof terms themselves, [rebuild each relevant Lean project](Formalization.md). |
| Prose and reader | The [editorial rules](Editing.md) pass. The reading room contains all four projects’ Lean sources, the book figures and navigable chapter and line links. |
| Search | The command line and the browser find the expected results. The browser tests compare every shared proof’s forward, reverse and indirect helper references with the graph. |
| Diagrams | The [hidden bit](../Reader/bit.html) is checked before and after dephasing at 101 settings. A half-angle formula checks the sphere display at all 181 settings. An independent geometric series and angle calculation check the [clock](../Books/Clock.html) at 16,800 settings. |

Node runs the controls against a simulated document. For visual review open [index.html](../index.html) with the network disconnected. Check the slider with arrow keys, play and pause the film, enlarge the text, visit a chapter on a narrow screen, then search for `ThreeRepair.service`. The proof should open with line 110 highlighted. Follow the back button to the search.

For the page and film scan, install PyMuPDF and FFmpeg with ffprobe. Run `python3 -B tools/check_release.py --pdf`. This examines extracted text, PDF objects and movie metadata. The scanner makes narrow exceptions for the package addresses in Lean configuration and the SVG namespace. Inspect artwork and attributions by eye as well. A scanned image can contain a name that text search misses.

## Can a new reader find the right paper?

Before release, give a fresh reader or agent only the checkout and a set of everyday questions. Choose questions in advance and keep the expected papers and pages separate. Include questions that never use a title or a term coined in the papers. Ask for a paper, the page that answers the question and a qualification on the answer. Record the first ten results, including misses. Check each answer against the PDF.

Hold the release if an intended paper falls outside the first ten or the cited page does not support the answer. After a fix, repeat the missed case and try new wording. The [20 regression questions](../tools/check_discovery.py) are public and have informed tuning. Use fresh questions for an independent evaluation.

## Repeat the experiments

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r research/requirements.txt
python -B tools/check_series.py --labs
python -B research/repair/check.py
python -B research/replay.py
python -B Interaction/experiments/reproduce.py --labs
python -B Interaction/coefficients.py
~~~

For a short run, select one numbered group with `python -B tools/check_series.py 8` or one paper with `python -B research/replay.py independence`. See the [research guide](../research/README.md) for optional local typesetting and [interaction lab](../Interaction/experiments/README.md) for the scope of its numerical checks. Node tests exercise the calculations and simulated controls. Inspect the offline pages in a browser for layout. The [learning studies](../Studies/README.md) contain reports. The commands do not retrain the learners.

For the five later studies, install the dependencies listed in their guides and run each package separately. Each works on a temporary copy and checks its own manifest.

~~~sh
python3 -B Books/check_review.py
for packet in Contact Gravity Ready Recoil Standard; do
  python3 -B "Books/$packet/reproduce.py" || exit 1
done
~~~

## Refresh after an intentional edit

Keep build outputs and notes outside the distribution. If an edited file belongs to a packet, review its change and refresh that entry in the packet’s own manifest first. Run the affected calculations and [proof export](Formalization.md).

The reader uses Pandoc for MathML and Graphviz for diagrams. The reference build used Pandoc 3.1.11.1, Graphviz 2.42.4 and Liberation Sans. Fonts and versions can change the bytes. When replacing a source PDF, review the crops in [plates.py](../tools/plates.py) and render them with PyMuPDF. The [film notes](../Films/README.md) describe the separate animation checks.

~~~sh
python3 -B tools/reader.py
python3 -B tools/explore.py
python3 -B tools/reader.py --check
python3 -B tools/check_edition.py
python3 -B tools/check_release.py --pdf --manifest
~~~

Review the changed hashes and repeat the checks on a fresh extraction. A checksum detects changes relative to a manifest. It cannot authenticate the author.
