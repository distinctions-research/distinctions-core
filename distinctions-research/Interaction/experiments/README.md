# Can a packet beat the speed at a crossing?

Open [Interaction Lab](Interaction_Lab.html) in a browser with JavaScript enabled. It runs offline. In the first panel, the crossing is at momentum zero. The other values on the graph are the speeds available to packets launched at different momenta.

1. Press **Reset**. Leave the phase slider alone.
2. Select **Find fastest packet**. Compare the peak with the speed at zero.
3. Select **1, 3 and 5** and try again. This changes both the available hops and their strengths. To isolate the effect of phase, stay within one family and move the slider.

| Hops at the initial phase setting | Speed at zero | Fastest of 8,193 samples | Advantage |
|---|---:|---:|---:|
| 1 and 3 | 0.7350 | 1.0933 | 48.75% |
| 1, 3 and 5 | 1.2785 | 1.2785 | 0.00% |

In the second panel, adjust the interference pattern and watch the travel time change. In the third, the two models agree on travel times but disagree about clocks. The vacuum prediction needs an additional assumption about dynamics.

## Repeat the checks

Run from this directory with Python, NumPy, SciPy and SymPy. The nine calculations run in a temporary copy with assertions enabled. Include `--labs` for a tenth check that exercises the interactive controls with Node.js and a minimal document model.

```sh
python3 -B reproduce.py --labs
```

Tested with Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and Node.js 24.24.0.

| Question | Calculation |
|---|---|
| Can the observer calibrate the apparatus? | [Energy and interference](core/maintenance.py) and [signed work and recoil](core/signals.py) |
| How much can a receiver infer without timestamps? | [Destination probabilities](core/capture.py) and [inverse reconstruction](core/finite_inverse.py) |
| Which packets can arrive early? | [Velocity and free propagation](core/front.py) and [finite travel times](speed/verify_speed.py) |
| How reliably can locations be addressed? | [Reference readings and flow energy](dimension/reference_checks.py) |
| What else would clocks measure? | [Curvature](core/geometry.py) and [relay networks and stationary metrics](atlas/verify.py) |
| Do the controls reproduce the formulas? | [Lab equations and control tests](core/lab.js) |

## What the numbers mean

The reconstruction uses a $14^3$ lattice, 28 unknown intensities and one common detector rate. It recovers a rate of 18 from modeled probabilities. Truncation and floating-point error determine the precision here. Finite counts would introduce sampling error as well.

The oblique packet test uses one transverse momentum sector. It compares a finite propagator with an approximate Gaussian envelope. For the hypotheses behind the limiting result, see [the paper guide](../README.md).
