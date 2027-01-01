# From hidden records to measurable influence

Give each of two observers one switch. They take turns flipping their own switch. After four flips the machine is back in its initial state. The total energy change is zero. Keep a separate account for each switch and you discover that one observer has paid the other. [Work through the four flips](independence/README.md) before reading the general criterion for communication.

Each of these seven papers changes what the experimenter can measure. The table links to short guides with PDFs, TeX sources and executable examples. Unless a guide links a specific Lean theorem, the mathematical argument is in the paper. The scripts check selected calculations on finite inputs.

For the separate [repair experiments](repair/README.md), compare a corrected probe schedule with the earlier verifier, then try moving one deadline in a pair of communicating stations. The same kit tests the matrix calculation for a coherent program.

## Choose the observation you can make

| Available observation | Where to start | What changes the answer |
|---|---|---|
| Copies of a pair with identical single-reader states | [Where a History Can Go](history-receiver/README.md) | The number of reference copies sets the angular resolution. |
| A detector that records both phase and arrivals | [The Price of a Front](front/README.md) | Coupling to the ready state can carry an early phase signal. |
| A listener assembled from blank cells | [The Observer Builds a Listener](listener/README.md) | The cost of making its initial state matters. |
| A separate running energy account for each observer | [What Two Observers Owe](independence/README.md) | The allowed controls and timing determine which routes are visible. |
| The complete work of a conserved source | [From a Dark Pulse to Gravity](dark-pulse/README.md) | Exact silence and small measured work have different implications. |
| A calibrated charge on the operating archive | [What a Record Weighs](record-weight/README.md) | Random placement of a challenge removes an interference term. |
| A finite lifetime in an expanding model | [The Cost of Listening Across a Horizon](horizon/README.md) | The first allowed contact with a blank sets the reading time. |

## How the arguments fit together

An arrow marks a change in the experiment. Each destination adds its own assumptions.

~~~mermaid
flowchart TD
    H["Motion of a joint record"] -->|test arrival| F["Receiver phase and cost"]
    F -->|build the receiver| L["Autonomous listener"]
    F -->|price the operating state| R["Calibrated charge"]
    L -->|test for direct contact| I["Independent accounts"]
~~~

~~~mermaid
flowchart TD
    D["Conserved stress comparisons"] -->|assume a source law| R["Charge and gravitational loading"]
    R -->|choose expansion history| H["Time available to listen"]
    L["Blank preparation"] -->|bound reading time| H
    H -->|test remaining access| I["Independent accounts"]
~~~

[Later results on inverse measurements](inverse-measurements.md) explain the distinction between signed, time-resolved work and unlabelled capture counts, and correct the inference that radial completeness alone gives a flat metric.

For the next step, see [The geometry of possible interactions](../Interaction/README.md). Its propagation argument and lab compare a velocity at a crossing with the fastest available packet.

## Reproduce a result

Start in the repository root with Python 3.12. The following run checks the energy accounts and reconstructs two propagation matrices from signed energy changes.

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r research/requirements.txt
python research/replay.py independence
~~~

Use `python research/replay.py` to run all 50 example scripts and seven figure generators. Each runs with assertions enabled in a temporary copy of its paper directory. Most tests use floating-point arithmetic. Some compare exact integer or rational quantities. For a numerical discrepancy, compare the tolerance in the script with the variation across libraries.

For reading copies, install XeLaTeX with the standard math, graphics and hyperlink packages and the Lato regular and bold fonts. The builder regenerates figures locally and runs XeLaTeX twice with shell escape disabled. Choose a fresh output directory.

~~~sh
python research/replay.py --pdf build/reading --figures-only
~~~

To run checks and typeset one paper together, use `python research/replay.py horizon --pdf build/horizon`. The runner will not overwrite a PDF. Section identifiers are printed in the running heads and bookmarks.

Return to the [repository overview](../README.md).
