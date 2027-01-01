# The Cost of Measuring Geometry

29 December 2026 · [Reading copy](The_Cost_of_Measuring_Geometry.pdf) · [Interactive lab](Gravity_Cost_Lab.html)

Three events share a set of message ports. Each event can send once and receive once without needing another receipt. A second claim in either direction costs an extra record. If the two designated partners cannot reach one another, the machine also keeps one pending item. Choose the primary pair uniformly and count the extra records.

| Possible messages among three events | Mean extra records |
|---|---:|
| No links | $1$ |
| One link | $2/3$ |
| One sender reaching two recipients, or the reverse | $4/3$ |
| A chain, counting every reachable pair | $2$ |

On a chain, the first event sends twice and the last receives twice. Every pair can communicate. The two crowded ports account for the full charge.

Sample the events in a small causal interval. Under equal exposure, this count picks up scalar curvature. At first order in curvature the dependence on observer motion cancels in **four spacetime dimensions**. For this service rule, no other dimension of three or more has that property. A second question takes much of the paper. If storing the records has a cost, what makes the geometry respond to it?

The 44-page [paper](The_Cost_of_Measuring_Geometry.pdf) numbers sections separately from pages. The cover is page 1. The lab works offline with JavaScript enabled.

## Short paths through the results

- **Does minimum repair cost determine the response to a load?** Sections 15–17 construct optimally repaired observers that respond differently. In §§40–42 the observer must also retain relations through repeated, unseen changes in the order of updates. In a repeatable experiment this stronger requirement implies the synchronization test.
- **Where the curvature term comes from.** Sections 2–10 derive Theorem 2 for the handoff and spare receipts above, with uniformly sampled events and equal exposure. Sections 38–39 check the result by independent integration in a spatially curved metric and examine what happens if two claims share one receipt.
- **Which cost does the experiment measure?** Sections 11–14 distinguish energy spent on construction, dissipated power, the stock of records and a conservative force. The [repair model](repair/Repair.md) covers the common error budget, optimal allocation and a finite Markov example.
- **What forces the momentum terms.** Sections 17–25 and the [clock argument](dynamics/Clock_dynamics.md) give the local canonical classification. An observer can infer the displacement from three independent scalar records. Section 34 gives a competing scalar-tensor model just beyond the derivative assumptions.
- **A joint test.** Vary the conservative price in §§26–27. Compare the change in the static curvature coefficient with the inertia of a volume-preserving shear. Both must respond through a common generator. Varying cooling power alone would miss this test.
- **Two further tests.** Sections 29–32 and the [induction supplement](induced/Induction.md) address the large volume term and a quantum comparison by Gaussian restoring mechanisms. Section 33 solves a homogeneous model in internal clock time.

## How to read the claims

The minimum-power repair model, the conservative register, the canonical reference fields and the Gaussian quantum system are four different constructions. The arguments give conditional theorems, counterexamples and proposed experiments. Building one autonomous microscopic model that meets all four sets of assumptions remains open.

The numerical programs check examples and identities. The paper claims neither experimental verification nor Lean certification and makes no priority claim. The reading copy omits two internal draft references.

## Reproduction

Install NumPy, SciPy and SymPy, then run the following command from this folder with Python assertions enabled.

```sh
python -B reproduce.py
```

The runner verifies the manifest and runs seven Python programs in a temporary copy. If it finds Node.js it also tests the equations and event handlers of the lab on a minimal document model. Inspect the rendered layout in a browser.

| Program | Test |
| --- | --- |
| [core/orders.py](core/orders.py) | Exact beta integrals in arbitrary dimension, recurrence, exhaustive charge classification, null perturbation |
| [core/spheres.py](core/spheres.py) | Direct constant-curvature intersection volumes by symbolic expansion and quadrature at both signs of curvature |
| [core/bridge.py](core/bridge.py) | Flat score frequencies, optimal weights, conservative rotor and flag, internal-clock solution and kinetic coefficients |
| [core/echo.py](core/echo.py) | Chain discount, order-mixture volume contraction, binomial bounds and nonlinear reading |
| [repair/check.py](repair/check.py) | Unresolved response, minimum power, pooled service, finite reservoirs and mechanical alternatives |
| [dynamics/check.py](dynamics/check.py) | Curvature symbol, adjoint, cofactor integrability, Legendre transform, shift and nonlinear clock |
| [induced/check.py](induced/check.py) | Mixed work, spectral bounds, scalar and spinor harmonics |
| [core/lab.js](core/lab.js) | Formula tests and interactions in the self-contained lab |
