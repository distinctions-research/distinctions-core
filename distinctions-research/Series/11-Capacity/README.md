# 11 · Capacity and feedback

When every answer is due immediately, even unlimited memory can leave the long-run price unchanged. Give a reader one tick to wait and a single bit of memory can halve the message length. [11c](Memory_and_Deadlines.pdf) is the shortest route into the timing problem.

For experiments that hide differences between systems, read **11a** for imprecise measurements and **11b** for missing combinations of sites. For the two problems raised in [09](../09-Entropy/README.md), **11d** reduces the number of readers in the entropy construction and **11e** strengthens the bound on success.

## 11a · The price of precision

A measurement accurate to $1/n$ per column sounds promising for experiments with up to $n$ names. Even with unlimited such experiments, two systems compatible with those readings can disagree on a larger workload by order $1/\sqrt{n\log n}$. Matching the $1/n$ precision available with exact measurements requires exponentially fine precision.

Lean supplies the finite price formula of §1 before normalization. The approximation estimates, duality, constants and asymptotic transition are in the paper. [12b](../12-Identification/How_Many_Experiments.pdf) switches to errors per instance across the whole table.

[PDF](The_Price_of_Precision.pdf) · [Source text](The_Price_of_Precision.md) · [Calculation](precision7.py) · [FiveReaders](../../Certified/Extensions/FiveReaders.lean)

## 11b · How many exchanges reveal a network?

On a directed tree, tests with two pairs of bits determine every exchange cost. On general directed acyclic networks, no fixed number of pairs suffices. The shared link in [10, §12](../10-Interactions/Distinctions_What_Interactions_Reveal.pdf) illustrates how routes can cooperate.

The formal argument for §§1–3 covers transcript rectangles, cuts, shared slots, grouping and ambiguity under the stated network assumptions. The paper gives the reduction from general networks, the flow theorem, tree reconstruction, extremal ambiguity and traversal-depth results.

[PDF](How_Many_Exchanges.pdf) · [Source text](How_Many_Exchanges.md) · [Calculation](trees7.py) · [Exchange](../../Lean/Distinctions/Exchange.lean)

## 11c · When does remembering a bit help?

Require answers as soon as the inputs arrive. On a successful run, fixing a prefix of inputs fixes everything carried in memory into the next step. This bounds how many continuations can succeed on one public message. Let the reader defer its answer a single tick and this argument can lose a factor of two in price.

The branching bound in §1 has a Lean proof for abstract trees. Look in the paper for the causal protocol reduction, estimates under deferral and shortest paths with changing sender and reader storage budgets.

[PDF](Memory_and_Deadlines.pdf) · [Source text](Memory_and_Deadlines.md) · [Calculation](memory7.py) · [Timing](../../Lean/Distinctions/Timing.lean)

## 11d · Small networks and the entropy cone

The price of mixing two batches can escape description by finitely many polynomial inequalities. The earlier example used 102 readers. This one uses 30. [12g](../12-Identification/The_Entropy_Boundary.pdf) varies two parameters of the same example independently.

The proof in Lean checks the rounding and aggregation step of §3.1 given score inequalities and a denominator condition. The information inequalities, graph construction, limits of frequencies and approximation bounds enter separately.

[PDF](Small_Networks_and_Entropy.pdf) · [Source text](Small_Networks_and_Entropy.md) · [Calculation](entropy7.py) · [Boundary](../../Certified/Extensions/Boundary.lean)

## 11e · The success probability of a sparse broadcast

At the counting budget of 5,467 bits per repetition, the 9,111-reader example has success probability at most 0.99 for every positive number of repetitions. All answers must be right together on uniform independent inputs. The proof reduces the problem to three words regardless of the number of readers.

The formal pieces below concern algebraic inconsistency and counting. The reduction to three words, approximate linearity and the 0.99 bound belong to the written proof. For two copies [12h](../12-Identification/Sparse_Error_Thresholds.pdf) sharpens the bound to five eighths.

[PDF](Sparse_Stability.pdf) · [Source text](Sparse_Stability.md) · [Calculation](sparse7.py) · [Operators](../../Lean/Distinctions/Operators.lean) · [Communication](../../Certified/Extensions/Communication.lean)

## Reproduce the calculations

From the repository root, run `python3 -B tools/check_series.py --labs 11`. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
