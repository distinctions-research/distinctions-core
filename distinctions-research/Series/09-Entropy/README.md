# 09 · Composition and the entropy cone

[Read the PDF](Distinctions_Composition_and_Entropy.pdf) · [Source text](Distinctions_Composition_and_Entropy.md) · [Calculation](composition5.py)

Draw three arrows in a cycle. Each arrow represents one person asking for a bit held by the next. Sending the three bits separately costs three. Sending the XOR of the first two and the XOR of the last two costs two. Each person already has one bit and can recover the other two.

In this example the saving becomes visible with three requests. The paper constructs a family in which every mixture of up to a thousand different task types still costs one bit per instance. The limiting price across the full family escapes every description as a maximum of finitely many linear functions.

## Two problems to follow

Section 12.1 asks whether a single line of mixtures can already have a nonalgebraic price, and whether repetition can erase the failure probability of a sparse task. Both have answers in [10, §§4–6](../10-Interactions/README.md).

For formal checks of §§2 and 7–10, see the counting argument, the cover by translates with explicit overhead and the operator algebra below. The graph embedding, numerical constants, typical sequences and conversion to a task with row and column weight at most three are developed in the paper.

[Communication](../../Certified/Extensions/Communication.lean) · [MessageRate](../../Certified/Extensions/MessageRate.lean) · [Translates](../../Certified/Extensions/Translates.lean) · [Operators](../../Lean/Distinctions/Operators.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 9` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
