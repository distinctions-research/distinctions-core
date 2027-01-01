# 08 · The last bit of a shared computation

[Read the PDF](Distinctions_The_Last_Bit.pdf) · [Source text](Distinctions_The_Last_Bit.md) · [Interactive lab](Distinctions_Composition_Lab.html)

At a price of $117n+1$ bits for $n$ repetitions, how much is the last bit worth?

| Repetitions | Bits for perfect recovery | Bits per repetition |
|---:|---:|---:|
| 1 | 118 | 118 |
| 10 | 1,171 | 117.1 |
| 1,000 | 117,001 | 117.001 |

For the 201-reader task in §16, spending exactly $117n$ bits forces failure on at least one quarter of all inputs at **every** positive length, even when the decoders can be nonlinear. Averaging the price over a long batch hides a cost with a measurable consequence.

The [addition argument](../../Lean/Distinctions/Batch.lean#L15) explains one constraint on the set of successful lengths. If two batches meet a linear lower bound, concatenating them meets it again.

The Lean coverage of §§3, 13–14, 16 and 19 includes counting, equality under addition, free-input additivity, an operator obstruction and arithmetic for mixed batches. The full conversion into tasks, rank-defect construction, pooling bounds, stability, undecidability, matrix linkage and pairing require the paper. [Paper 09](../09-Entropy/README.md) asks whether each output can use only three inputs.

[Communication](../../Certified/Extensions/Communication.lean) · [Batch](../../Lean/Distinctions/Batch.lean) · [Operators](../../Lean/Distinctions/Operators.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 8` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
