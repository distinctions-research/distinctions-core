# 06 · How many outputs reveal a computation?

[Read the PDF](Distinctions_Observation_Thresholds.pdf) · [Source text](Distinctions_Observation_Thresholds.md) · [Interactive lab](Distinctions_Threshold_Lab.html)

For parity computations with disjoint private inputs, inspecting **four** output rows at a time can certify whether a one-bit broadcast will work. Three rows can leave the answer undecided. Here an inspection sees the truth table of the chosen outputs, up to a fresh relabelling of the inputs.

## A proof you can follow in the source

1. [Recover the one-bit structure](../../Lean/Distinctions/Thresholds.lean#L47) from a successful protocol.
2. [Transfer it by four-row tests](../../Lean/Distinctions/Thresholds.lean#L154).
3. For the obstruction, compare [all triples](../../Lean/Distinctions/Thresholds.lean#L312). The tasks admit [a one-bit protocol](../../Lean/Distinctions/Thresholds.lean#L320) on one side and [no such protocol](../../Lean/Distinctions/Thresholds.lean#L327) on the other. [Two bits suffice](../../Lean/Distinctions/Thresholds.lean#L610) on that side.

The formal results in §§1–4 also include fan-out and quartic estimates. The paper handles the full quantitative threshold, asymptotic corrections, rigidity, stability and geometric certificates. [Paper 07](../07-Blocks/README.md) settles the leading coefficient for triple inspections with a fixed easy budget of at least two bits.

[Communication](../../Certified/Extensions/Communication.lean) · [Thresholds](../../Lean/Distinctions/Thresholds.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 6` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
