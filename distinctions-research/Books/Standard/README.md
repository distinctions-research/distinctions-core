# How an Observer Builds a Standard

29 December 2026 · [Paper](How_an_Observer_Builds_a_Standard.pdf) · [Offline lab](Internal_Standard_Lab.html)

An excitation splits between two paths through a meter. One path is a cell longer than the other. When they meet, the meter can show a plus, a minus or a blank. Throw away the blanks and you lose the instrument’s own error estimate.

Suppose the probabilities of those three outcomes are $0.60$, $0.30$ and $0.10$. The signed reading is $0.60-0.30=0.30$. Add and subtract the blank probability. The relative energy measured by the one-cell delay lies between **0.20 and 0.40** in the meter’s units. This bound uses ensemble probabilities. For a finite sample of counts, §9 adds a statistical margin.

In the first of four experiments in the [offline lab](Internal_Standard_Lab.html), compare the blank fraction before and after a reflection. The signed reading drifts, yet the interval continues to cover the target. The [47-page paper](How_an_Observer_Builds_a_Standard.pdf) explains how to construct the meter without supplying it with a clock reading or an external phase signal.

## Reading routes

- **Measuring energy.** Sections 2–9 derive the bound at every read time, including after reflections. Section 8 states the conditions on the lengths of the tracks and the region where marks can be read.
- **Identifying a Hamiltonian.** Read §§13–15 and §§18–18D. Theorem 4A uses a fixed detector and scalar basis sources. Theorem 4B covers asynchronous collection during the first outward flight. A returning excitation can produce blanks too, so a few blank readings cannot establish the direction of travel.
- **How fast a record can travel.** Sections 19–21 specify the permitted local controllers and a single mobile token. A second mobile species or a new interaction between addresses calls for a fresh bound.
- **Using phase and energy.** Knowing a matrix entry and being able to carry out a gate are different capabilities. See §§22–27 and the [controller](controller.md) and [standards](standards.md) supplements for the resources each requires.
- **Keeping evidence.** Read §§28–30B. Section 29D permits a running count. In §§29E–F the question comes later. Count how much evidence must already be available at the causal cut. The interval calculation uses the continuum coefficients cited in §34.

## Assumptions worth testing

The design starts with an ordered preparation, reproducible interactions, addressable levels, a common real hopping convention, local junctions and a way to count blanks. Passive reconstruction also needs a usable spectral band. Without a suitable simple mode the reconstruction can fail. To intervene, the observer needs a program or a local coupling it can select.

Why measure *relative* energy? Multiply every interaction by the same positive factor and divide every duration by it. All record probabilities stay the same. Absolute calibration, formation from a generic stationary system and the dynamics of spacetime remain open here.

## Supplements and calculations

| Files | Scope |
| --- | --- |
| [passive.py](passive.py), [ellipse.py](ellipse.py) | Forward models, two junctions, pivot inversion, phase ambiguity and rank-one alignment |
| [latch.py](latch.py), [guards.py](guards.py) | Copies at three times, all 27 record sectors, Chebyshev bounds and cover data |
| [statistics_test.py](statistics_test.py), [fit.py](fit.py) | Multinomial inversion and constrained fitting with stronger prior information |
| [Capture](capture.md) and [capture.py](capture.py) | Unknown entrance couplings, irreversible detection and optical calculations |
| [Controller](controller.md) and [controller.py](controller.py) | Active clocks, timing costs, converse bounds and readout |
| [Standards](standards.md) and [standards.py](standards.py) | Shared charge stock, orientation, joint reuse and real controls |
| [orders.py](orders.py), [cut_budget.py](cut_budget.py) | Repeated loss of order, noisy marks, curvature coefficients and delayed binary tests |
| [Afterword](afterword.md) and [recoil.py](recoil.py) | Recoil of a local canonical controller in a return experiment |

These scripts test specific inputs and identities. The analytic theorems require the written arguments. Constructing an autonomous device that meets all the assumptions is a further problem.

## Reproduce the checks

Run these commands in this folder. The tested environment uses Python 3.12, NumPy 2.3.5 and SciPy 1.17.0.

```sh
python -m pip install -r requirements.txt
python -B reproduce.py
```

The 12 Python programs run in a temporary copy after the runner checks the files against `SHA256SUMS`. The originals remain untouched. The examples use deterministic inputs and a single numerical thread. Last digits can differ across platforms.

To check just the lab calculations and controls, run `node lab_test.js`. The full runner includes this test when it finds Node.js. It uses a minimal document model. For the layout, open the HTML file in a browser with JavaScript enabled.
