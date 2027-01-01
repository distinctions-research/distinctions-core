# What the proofs establish

[One-page comparison](Relation_to_Existing_Literature.pdf) · [Survey by field](Open_Problem_Audit.md) · [Verified walk proof](../QuantumWalk/Quantum_Shuffle.pdf) · [Alternate proof and discrete walks](Long_Cycles.pdf) · [Verification](../VERIFICATION.md)

[Gerhardt and Watrous (2003)](https://arxiv.org/pdf/quant-ph/0305182#page=8) established nonuniformity for the transposition walk by counting full cycles. The [Lean extension](../QuantumWalk/README.md) gives total variation distance tending to one for arbitrary real cycle-type weights. It uses signed characters of subset stabilizers. The older reduction in this directory isolates the role of irreducible characters in a different proof.

| Question | Check in Lean | What remains in the written argument |
|---|---|---|
| How far from uniform is the limiting time average? [Gerhardt–Watrous, §4](https://arxiv.org/pdf/quant-ph/0305182#page=13) | [Hamiltonian, representation theory, time average, best time, parity comparison and 1,000-card bound](../QuantumWalk/QuantumShuffle.lean) | The alternative [Young-diagram argument](Long_Cycles.pdf) uses outside representation theory. The verified continuous-time theorem is independent of that argument. |
| Can we ignore the outgoing transposition? [Banerjee, arXiv §5.3](https://arxiv.org/pdf/2311.02843#page=22) | [Five cards, two steps, two different probabilities](EdgeWalk.lean#L338), with [normalization for all steps](EdgeWalk.lean#L290) | The general discrete-time formula and both marginal bounds. The example concerns an individual edge in the cited preprint. Its Theorem 1 concerns a coherent overlap. |
| Does the greedy code have half the Catalan number of words, all pairwise intersecting? [Jørgensen, Conjecture 4.15](https://arxiv.org/pdf/2502.15019#page=10) | [Both properties for every power of two greater than one](Lexicode.lean#L1243) | [The clique partition](../distinctions-research/Series/12-Identification/Collective_Computation.md#L211). [Chan](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7674638) already obtained the clique count. |
| When do repeated directions cease to minimize planar frame potential? [Ben-Av et al., Conjecture 3.3](https://arxiv.org/pdf/2212.04444#page=12) | [Strict increase and limit](../distinctions-research/Planar/Lean/Conjecture.lean#L26) and [first-order correction](../distinctions-research/Planar/Lean/Rate.lean#L16), in the existing Planar project | The question concerns the first transition for odd cardinalities. Later transitions lie outside this result. |
| How many points certify membership in the two-core? [Bárány–Kalai, Problem 7.4](https://arxiv.org/pdf/2108.08804#page=32) | [Exact $f(d,2)$ for $d\ge1$](https://github.com/distinctions-research/distinctions-core/blob/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai/BKChallenge.lean), with [Bai’s theorem integrated](https://github.com/distinctions-research/distinctions-core/blob/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai/BKSolution.lean) | The second question asks for $f(3,k)$ for arbitrary $k$. The manuscript gives bounds for that question. |
| Can any proper subset of a minimal witness reveal the action? | [Purity and orthogonality imply the support equations](Witness.lean#L495), then [every proper marginal is scalar](Witness.lean#L436) | [Entropy, discrimination and Bell recovery](../Witness/README.md) |
| What does a single missing contact cost? | [Exact defect](FixedRates.lean#L704), [one edit](FixedRates.lean#L929) and [complete turnover](FixedRates.lean#L1043) | [Fixed-rate dynamics, threshold and converse](../Formation/Fixed/fixed.pdf) |
| Do adaptive capacities converge when optimizers are nonunique? [Bonifaci et al., §11](https://arxiv.org/pdf/2009.01498#page=20) | [Finite network inequality](Physarum.lean#L333), endpoint laws and rational powers under exact representability | [Proposed convergence proof](Open_Problem_Audit.md#flow-convergence) for exponents from 1 to 2. General increasing responses remain open here. |

## Why one cycle can reveal the shuffle

Follow a card to its destination, then follow the card originally there. Repeat on unvisited cards. At 1,000 cards a cycle longer than 190 has uniform probability at least 0.999824905. For the [point-start walk](../QuantumWalk/Quantum_Shuffle.pdf) the probability is at most $10^{-20}$. The same test works at every time. Consequently averaging over times preserves the separation.

The [alternative paper](Long_Cycles.pdf) uses the hook-length formula to bound the weight of exceptional diagrams and the exact recurrence for a uniform permutation. It gives a bound tending to one exponentially in the square root of the deck size. [He et al., Fig. 6](https://arxiv.org/pdf/2609.13387#page=15) also study the two-cycle Hamiltonian numerically. Their comparison involving dissipation in Eq. (72) concerns a different evolution.

### An alternative proof with explicit hypotheses

The [earlier Std reduction](LongCycles.lean#L301) and [certificate](Shuffle.lean#L125) have the following dictionary. These modules leave the irreducible characters and Robinson–Schensted correspondence to the written argument. For the complete proof with stabilizer characters use the [separate Mathlib project](../QuantumWalk/README.md).

1. **Counting.** List every permutation once and put $N=n!$. The modes are Young diagrams $\\lambda$ of size $n$. The packet of a mode consists of the permutations of that Robinson–Schensted shape. It has $d_\\lambda^2$ members, where $d_\\lambda$ is the dimension of the irreducible representation. The first row and column lengths are the lengths of the longest increasing and decreasing subsequences. See [Schensted, Theorem 3](https://sites.math.washington.edu/~billey/classes/561.fall.2019/past.articles/Schensted.1961.pdf) and [Etingof et al., chapter 4](https://arxiv.org/pdf/0901.0827).
2. **Two orders on each window.** For each set of $m$ positions test both increasing and decreasing order. Each test accepts $N/m!$ permutations when $m\\le n$. The union covers the packets of width or height at least $m$. Thus their weight is at most $2\\binom{n}{m}/m!$. For the uniform comparison, the cycle of letter 1 has each length from 1 through $n$ equally often. The field `mark` stores this length minus one.
3. **Spectrum.** At a fixed time let $v_\\lambda(g)=d_\\lambda z_\\lambda\\chi_\\lambda(g)/N$ for phases $|z_\\lambda|=1$. Class convolution acts by these phases after exponentiation. Define $E(u)=\\lceil N\\sum_g|u(g)|^2\\rceil$. Restriction only decreases $E$. By orthogonality the scaled energy of a sum over any sublist is exactly the sum of its packet sizes. Rounding has no effect there. On a restricted event, dividing the rounded value by $N$ gives an upper bound on probability.
4. **Support.** In the [Frobenius formula](Long_Cycles.pdf#page=2), each cycle puts its whole exponent on one variable. A contributing monomial gives the bins, row lengths, shifts and nonnegative exponents in `Fits`. Lean derives that a cycle longer than $2m$ rules out every retained mode. The surviving squared norm is bounded by the discarded weight.
5. **Separation.** For any positive integer $r$ and every sufficiently large $n$, Lean gives a single $m$ such that the two error counts sum to at most $N/r$ for every admitted spectrum. For this asymptotic argument it uses $m=4\\lfloor n/(16r)\\rfloor$ and bounds the uniform error by $2m/n$ using one marked letter. Apply the event definition of total variation to get at least $1-1/r$. This route gives a weaker rate than the paper.
6. **Finite certificate.** Write $p_j$ for the uniform probability of no cycle longer than 190 on $j$ letters. Exposing the cycle of the first letter gives $jp_j=\\sum_{i=1}^{\\min(j,190)}p_{j-i}$, with $p_0=1$. At $n=1000$, use integer prefix sums $F(j)=N\\sum_{i<j}p_i$ in `PrefixCounts`. The recurrence, identification of the last count and exact number of windows are hypotheses. Lean checks every inequality in a table rounded upward, giving $p_{1000}\\le0.000175095$ and a walk error at most $2\\times10^{-13}$. The hook-length sum in the paper gives the slightly looser $2.07\\times10^{-13}$. Both imply a TV lower bound of **0.99982**.

### The five-card calculation stands on its own

The two reflections act on ordered edges. At the five-cycle $(1\\,2\\,3\\,4\\,5)$ after two steps, cutting with $(1\\,2)$ gives probability $0.0016384$. Cutting with $(1\\,3)$ gives $0.0005184$. [EdgeWalk.lean](EdgeWalk.lean) works with scaled integers and exact ratios. [examples.py](examples.py) independently applies the reflections to all 1,200 edge coordinates. The scope is [the cited arXiv version](https://arxiv.org/pdf/2311.02843#page=22). The [journal version](https://doi.org/10.1016/j.laa.2026.04.006) was not checked in full.

## Which hypotheses matter in the other files?

- **Greedy code.** [Lexicode.lean](Lexicode.lean) represents a subset by a decision tree on the bits of the labels. Only the order of adjacent sets matters. `earlier_iff` identifies a smaller single replacement. `greedy_rule` and `greedy_unique` specify precisely the first-fit scan. `greedy_iff` proves its correspondence with a zero class without assuming a theorem about Welter’s game. `classSize_catalan` and `intersect` also work for the other correction masks. The file uses $k=2^{n+1}$.
- **Witness.** [Witness.lean](Witness.lean) represents $\\sigma=A/(2^n k)$ with integer real and imaginary parts of $A$. Orthogonality means $\\sigma X_i\\sigma X_i=0$ for every site. At one bit of deficit the equally weighted mixture with a perfectly distinguishable flip has entropy $n$ and hence is maximally mixed. This supplies the purity bound $\\operatorname{tr}\\sigma^2\\le 2/2^n$. The formal calculation derives the projector identities and all proper partial traces, even after any finite sequence of flips. It includes a non-diagonal family and a Pauli expansion.
- **Fixed rates.** [FixedRates.lean](FixedRates.lean) proves the port variance identity with rational complex coordinates after clearing denominators, the two missing inputs, integer relabeling, and the criterion for turnover at signed table indices. The analytic result concerns a known receipt, a dressed single excitation and checks at every fastest half-cycle. For the middle-half sine packet the threshold $\\kappa T/N=1/8$ includes equality and concerns the probability of missing any check. Complete turnover is an additional final event.
- **Adaptive flows.** [Physarum.lean](Physarum.lean) derives the work identity from the transpose and equal-demand equations and bounds the algebraic drift. `network_powers` uses a rational exponent per edge and exact rational witnesses for the roots and responses. The continuum argument uses convexity and concavity for real exponents, integration and lower semicontinuity.

## Reproduce the checks

From the repository root with the pinned Lean 4.19.0 toolchain and Python 3, run

~~~sh
lake --wfail build
python3 -B Literature/check.py
python3 -B Literature/examples.py
python3 -B Literature/examples.py --repo .
python3 -B search.py Lexicode.jorgensen_4_15 --kind proof --json
~~~

For the seven modules here, the checker compiles with warnings as errors in a fresh directory, runs the [transitive dependency audit](../Renewal/Footprint.lean), [replays the kernel declarations](../Renewal/Replay.lean) and compares the named proofs with [proofs.tsv](../proofs.tsv). The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. Use `--write-index` only to update the named rows. The [full walk proof](../QuantumWalk/README.md#reproduce-the-verification) has its own checker.

[Walk proof source](../QuantumWalk/Quantum_Shuffle.tex) · [Alternative proof source](Long_Cycles.tex) · [One-page guide source](Relation_to_Existing_Literature.tex) · [Full edition checks](../VERIFICATION.md)
