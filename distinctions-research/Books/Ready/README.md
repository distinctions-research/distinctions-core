# The Cost of Returning Ready

29 December 2026 · [Paper](The_Cost_of_Returning_Ready.pdf) · [Offline lab](Return_Lab.html)

Turn one control and watch the other. Now exchange their roles. If the two responses differ, how accurately can the machine return both controls to their starting conditions? The [paper](The_Cost_of_Returning_Ready.pdf) bounds how closely both controls can return for a given difference in response. For a regular, calibrated return the two responses agree to leading order.

A second experiment lets the apparatus keep working while you discard its output and inspect only the system it touches. Under what conditions can you still read one bit perfectly? The answer on page 53 depends on a feature shared by the system’s ordinary motion and its interaction with the apparatus.

The 67-page paper has bookmarks for each section. In the first of six experiments in the [offline lab](Return_Lab.html), vary how much evidence the environment keeps about the route a signal followed.

## Short routes into the paper

- **Can one bit survive?** Choose the stationary apparatus first. For almost every design in the family of §§32N–Q (page 53), Theorem 18 works for every pair of Hermitian generators and every positive observation time. A bit survives exactly when the two generators share a nontrivial reducing sector, a subspace that both preserve along with its orthogonal complement. Sections 32R–T discuss conditioning and the extra assumption needed to constrain the contact. Page 58 gives a numerical qubit example.
- **A first arrival.** Pages 60–62, §§32U–W, give the terminal loss bound and a discrete walk with an exact first arrival. The specified interaction graph controls the cursor’s motion. Implementing a physical contact with distributed matter remains open.
- **What survives a known erasure?** A classical label can survive when its internal phase is lost. Compare the clock and service bounds in §§32H–I (pages 47–48) and §§32X–Y (pages 63–64). Both use a pointer sampled at an exponentially distributed time.
- **How do we use the equipment again?** Start with preparation and reuse in §§2–13 and the cross responses of two controls in §§14–21. The gravitational application in §§22–32G includes a counterexample with reciprocal feedback.

## Scope

The response experiment needs four separable mixtures or eight pure product settings to isolate the general coefficient. The stationary apparatus poses a different verification problem. A finite calculation can test a particular design at selected times. The claim covering all generators and times simultaneously rests on the analytic proof.

The model assumes access to specified sectors and operations. An ambient metric, an initial state of the universe and gravitational field equations would require further assumptions.

## Supplements and calculations

| Files | Scope |
| --- | --- |
| [Factory](factory.md) and [factory.py](factory.py) | Working stock, hidden phase marks and finite preparation |
| [Compression](compression.md) and [compression.py](compression.py) | Readiness, physical reports and signs arriving over time |
| [Return](return.md) and [return.py](return.py) | Releasing a latch while preserving a sharp logical answer |
| [correlated.py](correlated.py), [handles.py](handles.py) | Correlated tags, two occupied supports, cross response and internal support |
| [calibration.py](calibration.py) | Passive calibration, impulse and pointer checks |
| [survival.py](survival.py) | Port replacement, a dark state and service loss |
| [clock.py](clock.py) | Sharp convex envelope, 459 attaining clocks and 3,600 random cases |
| [finite.py](finite.py) | Exchange energy and finite collisions |
| [autonomous.py](autonomous.py) | One fixed 18-path apparatus for a live qubit |
| [front.py](front.py) | First arrival, terminal Kraus matrices and the inverse filter |

## Reproduce the checks

Run these commands in this folder. The tested environment uses Python 3.12, NumPy 2.3.5 and SciPy 1.17.0.

```sh
python -m pip install -r requirements.txt
python -B reproduce.py
```

The runner compares the files with `SHA256SUMS` and runs 11 Python programs in a temporary copy, leaving the originals untouched. It uses deterministic inputs and one numerical thread. The last digits can vary by platform.

With Node.js installed, the runner also exercises the lab calculations and controls on a minimal document model. Use `node lab_test.js` for that test alone. To inspect the layout, open the HTML file in a browser with JavaScript enabled.
