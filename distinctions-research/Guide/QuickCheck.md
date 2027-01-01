# Check a theorem before reading the paper

Pick one question. With Python 3.11 or later and Lean 4.19.0 installed, run its command from the repository root. If you use elan, install the pinned toolchain once.

~~~sh
elan toolchain install leanprover/lean4:v4.19.0
python3 -B tools/verify.py access
~~~

The four introductory checks took **17.7 to 33.2 seconds each** in a local run with the toolchain installed. An earlier run of the first check took 62 seconds during other builds. The longer `rings` check took **52.9 seconds** for 415 kernel theorems including helpers. These observations exclude installation and the full Mathlib build. The script prints elapsed time on your machine.

| Run after `python3 -B tools/verify.py` | What Lean checks in this command | Where to look next |
|---|---|---|
| `access` | The sharp counting thresholds, the endpoint arithmetic and the Jordan parity implication. | [Why three axes?](TwoRoutes.md) · [The hidden bit](FourQuestions.md) |
| `carriers` | Separation on branching paths and the fair-side readout under a specified gate on two surviving slots. | [Why half an exchange?](TwoRoutes.md) · [The slot model](Slots.md) |
| `barrier` | Confinement by permanent quiet strips, a seven-letter representation of supplied reversible gates and a finite ring matching all observed dates. | [Three dates](Merger.md) · [The finite test](BoundedTests.md) |
| `echo` | Local inverses, transport of discrepancies and the conditional count that puts failure above 48% in a specified preparation test. | [The full gas argument](RecurrentArrow.md) · [The count inputs](BoundedTests.md) |
| `rings` | The minimum number of sites for arbitrary and reversible local updates, the cost of committing to a launch in advance and the optimal guessing odds for any number of private settings. | [Copy the middle](RingSize.md) · [Run a reversible rule](../Labs/Twin.html) |

Each command creates an empty build directory and restricts imports to the selected sources and Lean’s standard library. It checks coverage by name, including private proofs, and follows proof terms to their axioms. It then runs the corresponding [Python experiment](../tools/flagships.py) and compares the result against [the saved output](../tools/flagships.json). A mismatch prints a diff. The last line of a successful run begins with `PASS`.

## Where the mathematics continues

The two counting thresholds constrain the number of axes in the stated model. Interpreting the axes as complex qubits also requires the representation and preparation argument. The two routes to square-root exchange include written physical reductions. The [minimum pulse proof](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean) uses Mathlib.

In the record gas, the [longer Lean proof](../distinctions-lean/Distinctions/Observer/WitnessGasStart.lean) works directly with sampled histories. The [no-settling theorem](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L122) uses spatial ergodicity and sign exchange at the same dates. The zero-heat interpretation assumes a degenerate energy assignment and a prepared reversible implementation. The cost of preparing the initial correlations remains a separate question.

## From the example to the archive

- Run `python3 -B tools/flagships.py` for the exact finite comparisons alone. The [browser experiments](../Labs/index.html) work from an extracted copy with no server.
- Run `python3 -B tools/verify.py lint` for the repository-wide source scan. It skips comments and strings. Follow [the build instructions](Formalization.md) for proof checking and replay.
- Open the [theorem index](../THEOREM_INDEX.md) for individual assumptions. The three permitted foundational axioms are propositional extensionality, quotient soundness and classical choice. The audit rejects additional postulates.
- The [workflow](../.github/workflows/verify.yml) separates examples from four project builds. Read the result of the run for the commit you are using. An intact [checksum list](../SHA256SUMS) only establishes that your copy matches that list.
