# 12 · Identification and collective computation

[The five-page guide](Research_Connections.pdf) compares eight problems. In 12a both candidate tables lie open on the desk. In 12b you know only the dimensions of a hidden table and have to measure its prices. In 12c, even an experiment with no size limit can leave most candidates indistinguishable.

For a short puzzle, try [three readers with one bit each](Three_Readers_One_Bit.pdf). For an open problem with a concrete target, jump to [33 successes out of 64](Sparse_Error_Thresholds.pdf).

## 12a · Finding a distinguishing experiment

Given both sign tables, you can find a test using the fewest names in polynomial time. Change the objective to detecting a price gap above a threshold and the decision problem is NP-complete.

The Lean work on §§1–3 includes finite prices and integer probes, compression to a basis, tagging, the shortest even word and diagonal products. The representation changes, bit cost of elimination, clique reduction and approximation algorithm are in the paper.

[PDF](Finding_a_Distinguishing_Experiment.pdf) · [Source text](Finding_a_Distinguishing_Experiment.md) · [Calculation](finding8.py) · [FiveReaders](../../Certified/Extensions/FiveReaders.lean) · [Identification](../../Lean/Distinctions/Identification.lean) · [Witness](../../Certified/Extensions/Witness.lean)

## 12b · How many experiments are enough?

Each row names a type of job. Each column specifies which of two five-reader tasks to use for each job. A measurement gives the price of a mixture you choose. With 100 names, eight columns and at most four names per test, a fixed list needs at least $\binom{100}{4}=3{,}921{,}225$ measurements. Choosing each test in light of earlier answers brings that figure down to at most $8(100-1)=792$. A fixed list has to hit every possible hidden four-set.

Lean covers moment recovery, uniform identification, parity examples, round arithmetic and finite adaptive bounds under the hypotheses in §§1–5. The paper supplies the full adversary, adaptive reconstruction, sampling, approximation and matching asymptotics.

[PDF](How_Many_Experiments.pdf) · [Source text](How_Many_Experiments.md) · [Calculation](queries8.py) · [Identification](../../Lean/Distinctions/Identification.lean) · [Rounds](../../Lean/Distinctions/Rounds.lean) · [Precision](../../Lean/Distinctions/Precision.lean)

## 12c · Identifying collective exchange costs

Among 16 labels, one coalition of eight may have lost access to its best route. There are 12,870 candidates. A query can rule out at most nine along the transcript of the intact network. This gives a lower bound of 1,430 queries, attained by a fixed design. Feedback cannot help in this worst case.

The formal results in §§4–5.1 start with incidence hypotheses and cover the baseline transcript, clique structure, covering criterion and separation. The physical reduction, complexity classification, explicit optimal covers and relay depth require the manuscript.

[PDF](Collective_Computation.pdf) · [Source text](Collective_Computation.md) · [Calculation](collective8.py) · [Collective](../../Lean/Distinctions/Collective.lean)

## 12d · Six readers need groups of nine

At six readers, packing cycles can miss the best saving from a shared message. Adding one nine-edge graph yields the exact asymptotic saving for weighted directed graphs on six readers. A group limit of eight jobs can cost a quarter of the saving.

The formal materials for §§1–2 include local dependencies, counting bounds for graphs $B$ and $H$, parity and cycle constructions. The full classification involves 93 directions, an incidence enumeration and encoder extraction. The Networks file covers the event family used in 12f.

[PDF](Six_Reader_Networks.pdf) · [Source text](Six_Reader_Networks.md) · [Calculation](readers8.py) · [Timing](../../Lean/Distinctions/Timing.lean) · [Networks](../../Lean/Distinctions/Networks.lean)

## 12e · When deadlines defeat cycle packing

Eight bits circulate among four readers. An integral cycle scheme saves one bit, while fractional packing saves at most one and a half. A sender with two bits of storage can save two. Track when each reader has to commit to see where cycle accounting loses information.

Lean checks the eight-job identities, transcript and packing bounds and backward information count from §§1 and 3. The paper treats selectable answer times, reduction to events and product covers.

[PDF](Irreversible_Decisions.pdf) · [Source text](Irreversible_Decisions.md) · [Calculation](commitment8.py) · [Timing](../../Lean/Distinctions/Timing.lean)

## 12f · What should three readers remember?

Three people each have two private bits to send, one to each of the others. Each remembers whether those bits differ, their parity. The sender posts the parity of each person’s incoming pair, then one more parity covering one chosen bit from each pair.

Think of your two outgoing bits. Whenever yours is the unchosen bit of a pair, add the public parity of that pair to your memory, modulo two. Each addition swaps an unchosen bit for a chosen one in the sum. You now have the parity of the other two people’s chosen bits. The fourth public bit lets you recover yours. Your incoming parity gives the other.

[Lean checks the four-versus-five separation](../../Lean/Distinctions/Memory.lean#L693) and the two-tick formula for arbitrary integer budgets using 15 cut inequalities, a construction and a converse. The raw-bit choice is fixed before seeing the values. Adaptive selection, other schedules and the general six-reader classification are outside that proof.

[PDF](Three_Readers_One_Bit.pdf) · [Source text](Three_Readers_One_Bit.md) · [Calculation](bridge8.py) · [Networks](../../Lean/Distinctions/Networks.lean) · [Memory](../../Lean/Distinctions/Memory.lean)

## 12g · A flat boundary in the entropy cone

In a family of tasks on 30 readers, write the public price as $210+29z+38x$ plus a nonnegative excess. For $0\le z\le1$ and $x\ge0$, the excess vanishes exactly when $x\ge2z$, for every group limit of at least 360 and for unlimited groups. The paper leaves open whether 360 is necessary.

Lean proves the geometric implication from endpoint codes, convexity, monotonicity and a lower bound in §§1–2. Endpoint and ray constructions, nonalgebraicity, rates and the corner equivalence remain separate arguments.

[PDF](The_Entropy_Boundary.pdf) · [Source text](The_Entropy_Boundary.md) · [Calculation](boundary8.py) · [Boundary](../../Certified/Extensions/Boundary.lean)

## 12h · A five-eighths bound for two repetitions

Take two copies of the [sparse task in 11e](../11-Capacity/Sparse_Stability.pdf) and allow 10,934 public bits. Affine readers can succeed on 32 of the 64 triples in the reduced problem. No reader strategy succeeds on 41. **Can any nonlinear strategy reach 33?**

The formal results in §§3–5 cover cube, star and marked-pair counts, deletion estimates, the 10-of-16 agreement bound and the common shift. Inconsistency has a separate algebraic proof. Extracting one consistent assignment across all gates from 41 triples is the further step needed for the five-eighths bound.

[PDF](Sparse_Error_Thresholds.pdf) · [Source text](Sparse_Error_Thresholds.md) · [Calculation](stability8.py) · [Sparse](../../Lean/Distinctions/Sparse.lean) · [Operators](../../Lean/Distinctions/Operators.lean)

## 12i · What does an experiment identify?

Use this guide to compare the permitted experiments, what the observer knows in advance, and the resource each paper minimizes. The eight notes above contain the proofs and their respective Lean references.

[PDF](Research_Connections.pdf) · [Source text](Research_Connections.md) · [Interactive lab](Identification_Lab.html)

## Reproduce the calculations

From the repository root, run `python3 -B tools/check_series.py --labs 12`. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
