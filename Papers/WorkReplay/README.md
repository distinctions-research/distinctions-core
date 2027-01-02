# Replaying the traffic and collision experiments

Run this directory as a unit. The programs need Python 3.12, NumPy and SciPy. The collision experiments also need a C++17 compiler. The reference run used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and g++ 14.2.0. To choose another compiler, set `CXX` to its executable name.

From the edition root run

~~~sh
python3 -B Papers/WorkReplay/replay.py
~~~

From this directory, `python3 replay.py` runs the same checks. For just one study, choose one of the following commands.

| Command | Study | Expected comparisons |
|---|---|---:|
| `python3 replay.py --paper work` | *When Work Keeps Its Own Time*, Common World MLXXXI–MC | 10 Python |
| `python3 replay.py --paper beginnings` | *When Two Beginnings Meet*, Common World CMXXI–CMXL | 8 Python and 2 C++17 |

Each run verifies the local file digests, executes the selected calculations in temporary directories and compares their standard output byte for byte with the included transcripts. The full run ends with `All 20 transcripts matched byte for byte.` A mismatch prints a diff. The runner waits for the other calculations to finish so a failure in one study leaves the other results visible. Run with assertions enabled.

## What to inspect

* In `work/core/`, the order and envelope checks enumerate small rings and test feasible transitions. The service, period and untagged checks follow job completions and reversals. The physical ring run tests 400 occupied packets and 96 services. The asymmetric traffic extension is in `work/confluence/tilt.py`.
* In `beginnings/core/`, the Python programs test capacity, state counts, finite current responses and return delays. The C++ experiment `meeting.cc` follows pairs through the first change in population or the end of the observation interval. The second, `population.cc`, samples whole rings at specified ages, including trials in which no new group forms.
* The two studies share four unchanged packet modules in `shared/`. Each has its own `kin/`, `confluence/` and `dating/` tests. A finite enumeration establishes what happens on its tested inputs. Sample averages and numerical solutions do not prove a general limit.

## Spacing errors after convergence

In *When Work Keeps Its Own Time*, the spacing experiment reports the largest absolute gap error at each observation. At times 0, 10 and 30 it prints three significant digits as before. At times 60, 120 and 240 it checks each unrounded error against the closed interval [0, 10⁻¹¹] before printing a fixed summary. The late bound is 100 times tighter than the original final-state check of 10⁻⁹. Both checks run.

The choice of CPU kernel affects the last digits. For the twelve-row example at time 60, two runs gave 3.89 and 3.91 times 10⁻¹². Run `python3 -B work/confluence/check_residual.py` here to test both runs and the boundary at each observation. The test rejects negative and nonfinite errors and the first representable value above the limit.

## The repeated-offer residual

In *When Two Beginnings Meet*, different linear algebra libraries can produce maximum absolute errors of 2.44 or 2.89 times 10⁻¹⁵ for the same matrix identity. The test in `beginnings/dating/replay.py` compares the unrounded residual with the closed interval [0, 10⁻¹²]. It rejects nonfinite values and emits a fixed line after a pass. The stored line is still checked exactly. Other calculations retain their own accuracy tests and reference outputs.

To test just that boundary, run `python3 -B beginnings/dating/check_residual.py` here. The regression includes the two observed values, zero, the upper endpoint, the next larger representable float, a larger error, a negative error, NaN and both infinities.

## Credits

Matthew Houston founded Distinctions and set its broad direction. ChatGPT Astra 6.3 formulated and refined most technical questions, developed the proofs and checks and prepared the replay. Gemini Neon reviewed the work and helped coordinate the project. The software is distributed under the MIT license in `LICENSE`. The papers and this guide are licensed under CC BY 4.0.
