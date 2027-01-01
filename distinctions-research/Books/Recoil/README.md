# What the Clock Gives Back

29 December 2026 · [Paper](What_the_Clock_Gives_Back.pdf) · [Interactive lab](Clock_Recoil_Lab.html)

Set a control, run a pulse and clear the latch. There are two ways to clear it. You can release the kick from the pulse before undoing the setting, or hold on to the kick until afterwards. The latch ends up blank either way. The clock can tell which order you used.

In §2 the clock sets $n(P)=e^P$, where $P$ is its momentum. The pulse has strength $s$ and load $C=P^2/2+b$. Releasing the kick late adds $s e^P C$ to the clock reading. Set $P=1$ and $b=-1/2$. The load vanishes. Both readings now show the same clock advance, $s e$.

For a version that needs no clearing, start with §§38–41 of the [paper](What_the_Clock_Gives_Back.pdf). The logical fields return to their starting values each cycle while an oscillator accumulates the impulse. In experiment 5 of the [interactive lab](Clock_Recoil_Lab.html), two loads cancel at every instant. The oscillator feels only one of them. Open the lab locally with JavaScript enabled.

## Reading paths

- **How much history fits in a clock?** Sections 2–9 count how many past alternatives a finite record can preserve through feedback and reset. Sections 34–35 examine the limits of a fixed step and a clock that never returns.
- **Which field laws pass the test?** The controller in §§10–16 couples to the complete local generator and tests four densities. Under the regularity, coverage and derivative assumptions in §§17–21, persistent cancellation implies Einstein dynamics. Allowing an additional scalar Hessian admits the scalar-tensor family in §§22–26. Section 27 adds a static calibration. Compare the [field audit](fields/Field_audit.md) with the [earlier clock argument](previous/Clock_dynamics.md).
- **Does a working switch have to feel the whole load?** The two machines in §§28–30 and the [switch analysis](mechanical/Mechanical.md) have indistinguishable latched histories. One spring is stable and the other unstable. The field argument depends on which forces actually reach the controller.
- **What the detector can resolve.** Sections 31–33 and the [quantum supplement](quantum/Quantum.md) examine the cost of a sharp reset. Sections 36–44 develop the phase-space and oscillator tests. Section 48 gives finite tolerances.
- **A finite quantum flag.** Sections 45–47 distinguish a long-time average from capture at the hopping rate. In the affected sector the long-time average is $1/2$. Capture at the hopping rate gives only $10/51$. The [single-bit test](core/Native_contact.md) gives a second construction with a linear coupling and a random internal read.

The paper runs to 50 pages with the cover counted as page 1. Section 49 lists the background and checks.

## Replay

Use Python 3.11 or newer with NumPy, SciPy and SymPy. From this folder, run

```sh
python -B reproduce.py
```

Keep Python assertions enabled. The runner verifies the SHA-256 manifest and checks a temporary copy offline. If Node.js is available, it also exercises the embedded lab scripts on a minimal document model.

| Program | Checks |
| --- | --- |
| [core/recoil.py](core/recoil.py) | Symplectic gates, conditional information, offsets, ranks and scalar-tensor identities |
| [core/rotor.py](core/rotor.py) | Closed Hamiltonian and detuning compared with the exact trajectory |
| [core/ring.py](core/ring.py) | Fourier average, exact capture probability and independent finite Hamiltonians |
| [core/contact.py](core/contact.py) | The single-bit contact test and the order of the first nonzero response |
| [fields/check.py](fields/check.py) | Feedback controller, preparation requirements and pulse corrections |
| [mechanical/switch.py](mechanical/switch.py) | Energy accounts, susceptibilities and spring stability |
| [quantum/check.py](quantum/check.py) | Autonomous channel, transported errors, internal graph and sharp-blank obstruction |
| [previous/check.py](previous/check.py) | Tensor identities for the earlier clock argument |
| [core/lab.js](core/lab.js) | Slider, preset, SVG, entropy and energy tests |
