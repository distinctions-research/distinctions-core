# What can I check?

## Start here

In a clean copy run the following from the top level. Use Python 3.11 or later with assertions enabled.

~~~sh
python3 -B verify.py
python3 -B search.py 'partner replacement after reversals' --limit 3
python3 -B search.py Strip.robust --kind proof --json
~~~

The first command checks the file inventory, four nested manifests, local references in the new guides, 70 paper paths, 15,586 declaration names against their indexed source lines, finite examples and search regressions. Generated Git, Lake, Python cache and virtual environment directories are excluded from the top-level file count. Keep extra files outside the checkout. The verifier uses the Python standard library. It does **not** invoke Lean.

The [independent turnover check](check_turnover.py) walks each ring by adjacent exchanges and compares the result with the closed formula. It covers 154,400 signed positions for sizes 4 through 96 in steps of four. A second loop checks 1,523,472 offsets for the prepared strips at integer sizes 8 through 16. Both run inside the first command.

## Match a claim to its evidence

| Claim | What you can inspect | Boundary |
|---|---|---|
| Two reports can certify complete turnover | [Legal moves](Renewal/VacancyOrbit.lean) and [Receiver.sound](Renewal/LocalWitness.lean#L52) | The ring preserves order, has one vacancy and repeats four marks. Compare two unanimous readings with opposite values. |
| A prepared strip retains its partners | [Strip.robust](Renewal/SafeStrip.lean) and [the exact launch conditions in §5](Renewal/Lean_to_Common_World_XXVIII.md) | A bounded range of net edits at either signed window. No guarantee through full turnover. |
| The probability of any wrong parity reading vanishes for a growing sequence of cycles | [Written estimate in §5](Renewal/Lean_to_Common_World_XXVIII.md) and [error composition](Renewal/RenewalAudit.lean) | Requires a prepared real coherent wave, timed injection, prepared registers and access to writable parity. The norm estimate remains analytical. |
| A uniform excitation supports repeated work through changing contacts | [Paper](Paper/main.pdf), [residual identity](Renewal/UniformService.lean) and [audit arithmetic](Renewal/Headline.lean) | The dressed preparation and $h/\kappa=N^{-5/4}$ matter. The dynamical and limiting arguments are written proofs. |
| A connected graph can hide part of a launch from a receiver | [Integer certificate](Renewal/BlockedFile.lean) and [exact rational calculation](Renewal/file_check.py) | For the 42-state bounded-run file the receiving span has dimension 25. The invisible weight is 54/1483 under the specified adjacency dynamics. |
| Losing one location can halve optimal Bell overlap | [Proof and finite checks](Witness/README.md) | The witness costs one bit of entropy deficit, detects every single flip perfectly and has no accessible side information. The two actions are equiprobable. |

## Run the new work

With Lean 4.19.0, use `lake --wfail build` from the root to build 182 Renewal modules, the contact supplement and the Literature project. This checks the source. The fresh kernel replay is a separate step below.

The numerical replay uses NumPy 2.3.5 and SciPy 1.17.0 with Python 3.12. Install the dependencies in an environment outside the checkout. Then run

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B replay.py
~~~

The script computes the finite examples for [the paper](Paper/main.pdf) and compares its report with [the reference](Paper/reference.txt). Add `--verbose` to see numerical values. The [formation controls](Formation/README.md) and [witness checks](Witness/README.md) have separate commands.

The [traffic and collision replays](Papers/WorkReplay/README.md) use the same Python environment and a C++17 compiler. Run `python3 -B Papers/WorkReplay/replay.py` for twenty output comparisons.

## Rebuild the proofs

The [combined index](proofs.tsv) contains named declarations including private lemmas. Related statements can recur across projects. Counts of generated kernel declarations and independent research results have different meanings.

| Project | Named declarations | Instructions |
|---|---:|---|
| [Finite transfer and observation](Spacetime/README.md) | 4,608 | Lean 4.37.1 and Mathlib, 321 source modules |
| [Renewal through XXIX](Renewal/README.md) | 2,709 | Lean 4.19.0 and Std, 182 proof modules |
| [Collision](Collision/README.md) | 133 | Lean 4.19.0 and Std, 12 proof modules |
| [Contact geometry](Formation/Selection/README.md) | 15 | Lean 4.19.0 and Std, one module |
| [QuantumWalk](QuantumWalk/README.md) | 140 | Lean 4.19.0 and Mathlib, 16 modules |
| [Literature](Literature/README.md) | 321 | Lean 4.19.0 and Std, seven modules |
| [Original four projects](distinctions-research/Guide/Formalization.md) | 7,660 | Three use Mathlib with Lean 4.19.0. One uses Lean 4.24.0. |

For [the finite models](Spacetime/README.md), run `python3 -B Spacetime/examples.py` from the root for independent finite calculations. The root checks include the [comparison certificate](Spacetime/traffic_check.py) and [finite transport and moment tests](Spacetime/finite_models.py). For kernel replay, run `lake exe cache get` and then `python3 -B check.py` inside `Spacetime/`. This project has its own Lean pin. A dedicated CI job runs the Spacetime kernel replay. The root Lake build excludes it. The repository verifier also checks the [claim map](Spacetime/claims.tsv), [full bond model and rational mass shells](Spacetime/gravity_check.py). The [cyclic graph sweep](Spacetime/cubic_check.py), [exact third-return margins](Spacetime/Manuscripts/D28/three.py) and [four-site vacancy test](Spacetime/fork_check.py) also run in the root verifier. The [C++ formation experiment](Spacetime/TurnSearch.md#reproduce) runs separately. These finite checks do not establish the physical hypotheses.

For the [quantum walk](QuantumWalk/README.md#reproduce-the-verification), use the dedicated Mathlib project and its checker. A fresh build replays 264 theorem declarations including generated lemmas. The workflow runs it in a separate job.

With Lean 4.19.0 available, the four Std extension checkers build in separate temporary directories, audit dependencies and replay declarations in a fresh kernel environment. The last command runs the earlier Std selection.

~~~sh
python3 -B Renewal/check.py
python3 -B Collision/check.py
python3 -B Formation/Selection/check.py --lean
python3 -B Literature/check.py
python3 -B distinctions-research/tools/verify.py
~~~

For just the recent Renewal modules and prerequisites use `python3 -B Renewal/check.py --new`. For the original full builds, use a clean copy with the [specified dependencies](distinctions-research/Guide/Verification.md) and run each project in its own job. The Mathlib caches require network access on first use.

~~~sh
cd distinctions-research
bash tools/ci.sh distinctions-lean
bash tools/ci.sh Lean
bash tools/ci.sh Certified
bash tools/ci.sh Planar/Lean
~~~

The [root workflow](.github/workflows/verify.yml) defines these four jobs plus the original examples and the combined edition checks. The original workflow inside the collection remains with its source.

## Reading the files

Open [the ring](index.html), [additional labs](Distinctions_Labs.html) or [the original reader](distinctions-research/Read.html) locally with the folder structure intact. The [paper index](Papers/README.md) contains transcriptions. References in papers and historical notes to individual distribution archives describe the original packages. Some of those companion files are separate. Use the [witness instructions](Witness/README.md) for the included NumPy and SciPy replays.

For a correction, include the claim, its assumptions, the smallest example that exposes the problem and the exact source or command. See the [contribution guide](distinctions-research/CONTRIBUTING.md).

## Published questions and related results

[Start with the exact statements](Literature/README.md). The proof of the greedy code properties and the two distinct ordered-edge probabilities can be checked directly. The [full continuous-time shuffle proof](QuantumWalk/QuantumShuffle.lean) checks the signed-character argument, measured probabilities and both limits. The earlier [conditional reduction](Literature/LongCycles.lean) is a separate argument. The [numerical replay](Literature/examples.py) independently computes the table and both ordered-edge probabilities with exact rational arithmetic.

## Fixed couplings

The [fixed-rate supplement](Formation/Fixed/README.md) has a [finite Lean companion](Literature/FixedRates.lean) for port geometry, quadratic identities and the coordinate change. The launch comparison, transport estimates and strict ceiling are written arguments. The 16-cell shuffle check and a small C++ calibration run in the release workflow. Larger scans are optional.
