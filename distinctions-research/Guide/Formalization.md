# Verifying a result in Lean

Suppose two clocks agree at two instants. Is it safe to conclude that they agree forever? A periodic clock shows the danger. Take both samples a whole number of periods apart from the origin and a stopped clock can agree at both.

The choice of times is critical in [Inverse.lean](../distinctions-lean/Distinctions/Observer/Inverse.lean). The theorem `two_times` says that two continuous additive maps from real time into a Hausdorff additive monoid coincide if they agree at two integer-independent times. Their agreement set is closed. A proper closed subgroup of the real line is cyclic, which would make those times dependent. The theorem starts after the two actions have been recovered in the same coordinates. Recovering them is itself an experimental problem.

For three worked examples from the shared library, follow [the hidden partners](Pairings.md), [the fourth visit](Repair.md) or [the cost of preparing the apparatus](Supply.md). Each guide identifies the assumptions still needed to build a physical device.

**For a first check** run `python3 -B tools/verify.py access` from the root. The [short guide](QuickCheck.md) gives the exact scope and the other four commands. The [theorem index](../THEOREM_INDEX.md) includes source headers and transitive dependencies.

## Choose the project

Each directory has its own Lake package. Use the Lean version selected by its `lean-toolchain` file with elan and Git installed. Run each build from the stated directory. The first build needs its pinned dependencies available. With Mathlib, retrieving the cache first saves compilation time.

| Directory | Toolchain | Scope |
|---|---|---|
| [distinctions-lean](../distinctions-lean/README.md) | 4.19.0 | Shared library for finite tests, memory, geometry and measurement |
| [Lean](../Lean/Distinctions.lean) | 4.24.0 | Finite foundations with the standard library |
| [Certified](../Certified/Extensions.lean) | 4.19.0 | Extensions to the numbered series |
| [Planar/Lean](../Planar/README.md) | 4.19.0 | First transition for planar frames |

The [search tool](Search.md) returns the project and source lines for a symbol. When checking the [lamp argument](Lamp.md), for example, select the standard-library project. Its module name alone could suggest the shared package.

## Shared library

From the repository root, run the following in a shell with pipeline failure reporting enabled.

~~~bash
set -eo pipefail
cd distinctions-lean
lake exe cache get
python3 -B -m unittest test_check
python3 -B check.py
lake env lean --run ../tools/LeanProofs.lean | python3 -B ../tools/index_lean.py --kernel --check
lake env lean --run ../tools/Footprint.lean Distinctions | python3 -B ../tools/theorems.py --compare distinctions-lean
~~~

The [driver](../distinctions-lean/check.py) checks import coverage and disallowed proof shortcuts, builds with warnings treated as failures, checks transitive dependencies with [Audit](../distinctions-lean/Audit.lean) and rechecks theorems with [Replay](../distinctions-lean/Replay.lean). The last command separately compares the compiled proof graph to the distributed index.

The shared library has **7,109 named proofs** across 858 modules. Counting private proofs and generated helpers gives 15,978 kernel theorems. The newest 36 modules contribute 432 named proofs and 1,316 kernel theorems.

Start with the [two exact sizes](RingSize.md), the [finite preparation test](BoundedTests.md), [successor histories](Successor.md), [repeated encounters](Recontact.md) or [restored channels](Travelers.md). A separate [guide to the two thresholds](TwoRoutes.md) explains the selection of three axes.

The [footprint exporter](../tools/Footprint.lean) visits types, bodies and constructors, including hidden proofs. It reverses the reference graph, follows each axiom back to all its users and compares the union with Lean's own collector. The proof graph instead follows references between theorem bodies. This difference matters for a theorem that uses a definition containing a choice.

For a population under turnover, start with [the full experiment](Recruitment.md). Follow the [same-draw calculation](../distinctions-lean/Distinctions/Observer/SustainJoint.lean) into the [cohort proof](../distinctions-lean/Distinctions/Observer/SustainCohort.lean). Compare [the price of a second visit](Reunion.md) and [the paired pulse test](Pulse.md).

For the preceding proofs, start with [the synthesis](Synthesis.md), [the four-question theorem](FourQuestions.md), [the exchange test](Resident.md) and [the fourth turn](FourthTurn.md). The [two-axis counterexample](../distinctions-lean/Distinctions/Observer/WitnessBoundary.lean) uses the same operational assumptions as the selection theorem.

For the earlier batch, see [the two endpoint costs](SharedArrow.md), [the return schedule](Echoes.md), [recurrence on a ring](Home.md), [moving records](ReturningRecords.md), [reusing a pair of words](MakingRoom.md) or [seven timings of a quantum gate](InterruptedGate.md).

For an edit, use `python3 -B check.py --sync-root --sources-only` if the module list changed. Run the full check and repeat the graph command without `--check` to refresh the graph. The [index notes](../maps/lean/README.md) describe the edge types.

## Earlier projects

Return to the repository root before running these commands. The three builds are independent. A name such as `Distinctions` can appear in more than one package.

~~~bash
(cd Lean && lake --wfail build)
(cd Certified && lake exe cache get && lake --wfail build)
(cd Planar/Lean && lake exe cache get && lake --wfail build)
~~~

The [earlier index](Theorems.csv) records 551 theorem and lemma entries across these projects. Its [axiom table](Axioms.csv) is a historical report. The four jobs in [the workflow](../.github/workflows/verify.yml) use [the same local driver](../tools/ci.sh) to compare each fresh build with the index. The independent kernel replay covers the shared library only.

For a refresh, follow the shared build above and run the graph command without `--check`. Pipe the same footprint export into `python3 -B ../tools/theorems.py --write` from the shared project. Earlier named proofs take their entries from the historical table, checked against fresh exports by the other three jobs. Regenerate the reading room when the tables change.

[Return to verification](Verification.md)
