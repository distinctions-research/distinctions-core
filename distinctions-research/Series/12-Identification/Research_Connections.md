<!-- part READING GUIDE    /    EIGHT RESEARCH NOTES -->

# What does an experiment identify?

Start with a laboratory that can ask for the exact cost of a workload. A natural goal is to recover the price of every future workload. Four choices matter before any theorem applies.

| Choice | Why it matters |
|---|---|
| Known descriptions or hidden systems | Determines whether algebra can replace queries |
| Smallest test or largest gap | Changes the computational problem |
| One price or all future prices | Changes how many probes can be shared |
| When private information expires | Changes which codes are feasible |

### Start with three papers

**1. Finding a distinguishing experiment.** Given two lists of binary computations, finding a shortest witness takes polynomial time. Optimizing the strength of the signal is NP-hard. See §§2–3 for the algorithm and §§4–4.1 for the reduction.

**2. How many experiments are enough?** Now the list is hidden. For fixed width $K$, bounded test order at least the universal minimum, and deterministic exact identification, $K$ rounds are both necessary and sufficient for linear query count. Sections 4–5 ask what survives noisy measurements at arbitrary width.

**3. Identifying collective exchange costs.** Change from binary lists to directed networks with hidden relays. Even with explicit lists of maximal feasible sets, deciding whether there is a short witness becomes NP-complete. With one hidden deletion, adaptation can lose its entire advantage. Sections 4–6 give the exact test count.

*Notes.* This guide is a map of dependencies and limits. Each paper states its own assumptions. The results are research drafts with reproducible calculations, pending external review. No general equivalence of the models is assumed.

<!-- page -->

## 1. Two laboratories with different round costs

In the sign table model take 100 named tasks and eight columns, each implemented by five readers. Tests may include at most four names. A deterministic panel needs at least $3,921,225$ tests. Up to eight adaptive rounds suffice with at most $792$ tests in total. Both conclusions hold for exact readings. The procedure also works with per-instance error strictly below $1/4$ bit.

Why the change? Pair prices supply inner products. Each newly located independent row allows the observer to infer the positions of many other rows. Only the independent rows need further joint testing to locate them in the sign cube.

### The network with a missing coalition

For the network family use 16 labels and all groups of up to eight labels. One group of eight may have lost its ability to share all transmissions. There are 12,870 candidates plus the intact network. Any scalar price can expose at most nine candidates against that baseline. The candidate sets attainable in one query are exactly the cliques of a Johnson graph.

A deterministic strategy therefore needs at least 1,430 queries even with unlimited order. An explicit partition and suitable weights attain 1,430 with a fixed panel. This result counts prices. A large workload can be necessary to distinguish several deletions with one scalar reading. The family also uses many hidden relays.

### A shared lower-bound method

Both proofs find many alternatives compatible with previous answers. In the table calculation, the adversary preserves rows on which a future choice of signs will stay hidden. The matching upper bound learns a partition of columns while compressing the surviving rows. Each refinement consumes enough columns to limit what can stay hidden. In the network calculation a single baseline already limits every possible next query, regardless of order. Summing those limits on the baseline transcript gives the full answer.

*Notes.* Chan's clique count is prior work. The network paper gives a proof for the particular greedy lexicode conjectured by Jørgensen, as well as the realization by scalar price queries. The graph problem for general even half-size remains separate.

<!-- page -->

## 2. The link between memory and group size

**4. Six readers need groups of nine.** Read the two graphs in Figure 1. The first shows why fractional cycles can leave savings unused. The second shows why the best ordering bound can overestimate savings. The proof uses 93 rays in one region of the linear ordering problem, two entropy certificates, and a finite verification of the incidence relations.

**5. When deadlines defeat cycle packing.** The eight-job example in §1.1 defeats fractional packing under nested deadlines. Section 2 replaces readers by events and storage by arcs. Fixed answer times, selectable answer times and limited sender storage have different converses. Section 3 studies private memory across successive groups.

**6. What should three readers remember?** This four-page paper uses both results above. Three readers at two ticks give six events. A retained bit becomes one directed edge per reader. The six job directions complete precisely the nine-edge pattern in paper 4. Keeping one parity rather than one fixed individual observation saves one additional public bit.

### Why the finite conclusion is stronger

The general six-reader result is asymptotic. For three readers with two fixed ticks, any integer data admit a finite optimal code described by a six-variable program. The proof checks that every nonintegral vertex has a nonintegral objective, whereas the support of the event graph forces an integer optimum value. The integer code thus follows from two different facts. Integrality of the value alone would leave a gap.

### How to read an arrow

In these three papers an elementary job $ij$ is **owned by $j$ and requested by $i$**. At a fixed message, outgoing words are functions of incoming words. This is why a memory edge goes from the event that writes it to the event that reads it. In the private relay problem of paper 3, a directed edge instead represents a physical transmission. Swapping those conventions gives incorrect conclusions.

<!-- page -->

## 3. Boundary behavior and success probabilities

**7. A flat boundary in the entropy cone.** The six-reader formula rules out nonalgebraic prices at that size. At 30 readers there is a full two-dimensional region where a uniform finite group size suffices. Just across its boundary the relative error in the excess grows without bound for each fixed large group size. The unrestricted price has a flat tangent along the crossing. The paper also gives a single quantitative information inequality equivalent in exponent to the remaining corner problem.

**8. A five-eighths bound for two repetitions.** In the 9,111-reader example the public budget is fixed to the counting bound. The goal is now to maximize the fraction of inputs decoded correctly. At length two the nonlinear optimum belongs to

$$
\{32,33,\ldots,40\}/64 .
$$

The upper endpoint was previously 48. The lower endpoint is attainable and is optimal for affine readers. The remaining question is whether one nonlinear choice can beat it.

### Logical dependencies

| Claim | Required argument or earlier text |
|---|---|
| Table equivalence and shortest test | Sign expansion, proved in paper 1 |
| Exact rounds | Reconstruction and adversary in paper 2 |
| Approximate panel exponent | Earlier precision bounds plus paper 2, §4 |
| Collective costs | Flow reduction, repeated in paper 3 |
| Six-reader classification | Paper 4 and its exact enumeration |
| Two-tick finite formula | Papers 4 and 5, then minors in paper 6 |
| Thirty-reader boundary | Earlier entropy graph and tilted estimate |
| Two-copy nonlinear bound | Three-root representation in paper 8 |

The archive contains the earlier Markdown proofs in the previous directory. Background results from outside the series are cited inside the papers. The problem numbers below are local to this guide.

<!-- page -->

## 4. Open problems after this round

**I. Adaptive prediction under noise.** With target error $\delta$ per block and noise a sufficiently small constant fraction of it, the fixed-panel exponent in $m$ is of order $\delta^{-2}$. For adaptive queries the proved lower exponent is of order $\delta^{-2/3}$. Can an adaptive observer exploit the structure of the remaining distributions, or can a common transcript conceal a larger family? This is the largest gap in the identification results.

**II. Randomized rounds.** At four columns the deterministic exponents for one through four rounds are $3,4/3,8/7,1$. Sections 3.3–3.6 of paper 2 determine them for all fixed widths. Can a strategy allowed to err with probability $1/3$ beat these exponents? The independent-set adversary adapts to the actual tests and does not directly give a distributional lower bound.

**III. Description size.** Can polynomially many hidden relays force exponentially many price measurements? Can unit link costs and polynomial query workloads realize the optimal count at depth eleven? The present examples establish different subsets of these requirements.

**IV. Storage.** For adaptive private answer times and limited reader storage, the fixed-time two-bit criterion is unresolved. For repeated immediate groups, a growing advantage over memoryless readers is reduced to a product covering problem. The exact small message counts include rounding effects.

**V. Entropy.** The minimum number of readers for a non-semialgebraic line of elementary jobs lies between seven and thirty. A seven-reader search must handle extra ordering directions. On the original 30-reader diagonal the exponent question is equivalent to the growth of the penalty constants in paper 7, §4.1.

**VI. Reliability.** Can any set of 33 out of the 64 root triples satisfy the two-copy sparse task? A search should enforce simultaneous consistency of the unary functions across all gates. The existing upper proof rules out 41 or more.

*Notes.* All exponents fix the other parameters as specified in the corresponding theorems. The unresolved leading approximation constant of the earlier precision paper and the exact minimum relay depth also remain outside the results here.
