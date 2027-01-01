# What One Bit Forces

29 December 2026 · [Paper](What_One_Bit_Forces.pdf) · [Interactive lab](Reaction_Lab.html)

Hide a single qubit in a generic interacting network. Can you read one classical bit perfectly from the remaining sites throughout an interval of time? In the model of §§2–6, you cannot. Allow a small error and the answer changes dramatically. With 100 qubits the construction carries **50 classical bits** with worst-case error below $1.43\times10^{-12}$. The decoder knows which site is missing and can use all the others for one read at any chosen time.

Now give the reader access to every qubit. Switch an extra interaction on and off during storage and hide the timing. Take a connected network of at least seven qubits with generic one-site and pair terms. If a bit survives perfectly over an open range of timings, a pairwise contact $C$ must have the form

$$
C=aG+bI,
$$

where $G$ generates the network’s ordinary motion. Every term in $G$ receives the same gain. The conclusion allows $a=0$, so showing that a recorder actually responds takes another test.

The [interactive lab](Reaction_Lab.html) works offline with JavaScript enabled. Vary a network link, run the powered recorder, change a local field or restrict the accessible qubits.

## Reading paths

- **What can the recorder miss?** Try the recorder and local test in the lab alongside §§1, 7–10 and 31–33. The [machine supplement](machines/Machine.md) shows how a change at one port can expose a missing part of the dynamics.
- **How much error can a reader tolerate?** Compare the exact and approximate results in §§2–6, 22–23 and 40–42. The [service supplement](quantum/Service.md) follows the complementary energy and examines what changes when the reader chooses a different stopping time.
- **Why seven sites?** Read §§11–17 with the [spectral cut audit](fields/Cut_review.md) and [alternative proof](quantum/Oneshot.md). Both proofs start from the same finite certificates. They recover four missing columns in different ways.
- **Where does momentum go?** Sections 36–38 and 43 and the [local field supplement](fields/Locality.md) account for momentum stored in a region and momentum flowing across its boundary. The expanding example takes the Einstein equation as an independent assumption.

References use section numbers in the 46-page paper, counting the cover as page 1. Section 44 gives a checklist for the main claims.

## Replay

Use Python 3.10 or newer with NumPy, SciPy and SymPy. From this folder, run

```sh
python -B reproduce.py
```

Keep Python assertions enabled. The runner verifies the SHA-256 manifest, then uses a fresh temporary copy for all calculations. If Node.js is available it also checks the lab equations and controls. Numerical libraries can give slightly different last digits.

To inspect just the main exact certificates, run `python -B core/seven.py` and `python -B quantum/oneshot.py`. These programs need only Python and NumPy. They use integer arithmetic modulo 1009. The paper explains the passage to characteristic zero and the extension to larger networks.

| Program | Checks |
| --- | --- |
| [core/seven.py](core/seven.py) | Rank 44 and single-line tests on all eleven seven-site trees using [witnesses.txt](core/witnesses.txt) |
| [quantum/oneshot.py](quantum/oneshot.py) | Square-free characteristic polynomials, directed equations, rank 209 and interval coverage for the 67 certificates in [double_stars.json](quantum/double_stars.json) |
| [core/six.py](core/six.py) | Six-site tests using modular linear combinations of rows and [witnesses6.txt](core/witnesses6.txt) |
| [core/access.py](core/access.py) | Static readout, frequencies and invariant groups |
| [core/pulse.py](core/pulse.py) | A hidden pulse, uniform interpolation and mesh inequalities |
| [core/costs.py](core/costs.py) | Known cuts, entropy, internal translation and anisotropic networks |
| [machines/machine.py](machines/machine.py) | Powered recorder, parity and a change confined to one port |
| [quantum/check.py](quantum/check.py) | Complementary energy, stopping times and recurring service |
| [fields/check.py](fields/check.py) | Relational readings, local densities, internal reaction and the expanding example |
| [core/lab.js](core/lab.js) | Embedded lab calculations, SVG coordinates and controls |
