# 10 · What interactions reveal

[Read the PDF](Distinctions_What_Interactions_Reveal.pdf) · [Source text](Distinctions_What_Interactions_Reveal.md) · [Calculation](probe6.py)

Five readers have two kinds of jobs, $A$ and $B$, differing in one entry of the request table. Either job alone costs three public bits. One of each costs five. The reason is that two readers know opposite halves of a pair of missing bits, so broadcasting one sum serves both.

For $p$ jobs of type $A$ and $q$ of type $B$, the [exact price](../../Certified/Extensions/FiveReaders.lean#L130) in bits is

$$
3(p+q)-\min(p,q).
$$

The shorter list limits the saving. If you could ask only about batches of one type, you would never see it.

Sections 1–1.2 lead to Lean proofs of the five-reader code, the direct sum across blocks, the imbalance formula, exact fixed probes and the parity obstruction. The Bernstein limit and four-reader classification, duality, nonalgebraicity, sparse constructions and transport arguments remain in the manuscript.

For the two questions carried over from [09](../09-Entropy/README.md), read §4 for the one-dimensional price curve and §§5–6 for the failure probability. The later [capacity studies](../11-Capacity/README.md) sharpen both results.

[FiveReaders](../../Certified/Extensions/FiveReaders.lean) · [Identification](../../Lean/Distinctions/Identification.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 10` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
