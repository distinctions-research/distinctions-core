# 07 · Computing together, observing separately

[Read the PDF](Distinctions_Computation_in_Blocks.pdf) · [Source text](Distinctions_Computation_in_Blocks.md) · [Interactive lab](Distinctions_Blocks_Lab.html)

Four readers can solve one instance of the opening parity task with three public bits. Running that solution twice would cost six bits. Let readers use both private inputs together and **four public bits** solve the two instances. Section 1 gives the encoding and asks what happens to the odd instance left over in a larger batch.

Section 5 turns decoding into a cover problem. Fix one possible message and count the inputs on which every reader could be correct. Families of compatible sets that cover all inputs give encoders. This is a useful starting point for the Lean work on §§3–7, which includes the criterion for one message, covers, counting and consequences of subadditivity.

The paper also treats ordered decoding, distortion, interval realizations and stability. For the harder question of how often a batch can attain its limiting price, continue to [The last bit](../08-LastBit/README.md).

[Communication](../../Certified/Extensions/Communication.lean) · [Batch](../../Lean/Distinctions/Batch.lean) · [MessageRate](../../Certified/Extensions/MessageRate.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 7` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
