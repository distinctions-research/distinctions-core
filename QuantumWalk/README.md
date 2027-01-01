# Long cycles separate quantum shuffles from uniform

[Four-page proof](Quantum_Shuffle.pdf) · [Lean statements](QuantumShuffle.lean) · [Original question, §4](https://arxiv.org/pdf/quant-ph/0305182#page=13) · [TeX](Quantum_Shuffle.tex)

**Can waiting longer make a quantum shuffle look random?** [Gerhardt and Watrous (2003)](https://arxiv.org/pdf/quant-ph/0305182#page=8) showed that the transposition walk assigns exponentially little probability to a cycle covering the whole deck. A uniform permutation has such a cycle with probability $1/n$. Even a complete absence of these cycles would therefore reveal a deficit of only $1/n$.

Their [§4](https://arxiv.org/pdf/quant-ph/0305182#page=13) asks whether the limiting time average stays a constant distance from uniform. This Lean-verified extension tests for a long cycle on **any subset** of the deck. The total variation distance tends to one, both in the limiting time average and at the best measurement time. The proof works for arbitrary real cycle-type weights and starts from the matrix exponential.

On 1,000 cards, follow each card to its destination until it returns. Repeat with unvisited cards. Ask whether any cycle visits **more than 190** cards.

| Law, starting the walk at the identity | Probability of a cycle longer than 190 |
|---|---:|
| Uniform on all permutations | At least 0.999824905 |
| Quantum walk, any measurement time | At most $10^{-20}$ |
| Quantum walk, any positive averaging horizon or the limiting average | At most $10^{-20}$ |

[`thousand_errors` and `thousand_cards`](QuantumShuffle.lean) prove these bounds and $d_{\rm TV}>0.999824904$. Lean verifies the integer inequalities in [UniformTable.lean](UniformTable.lean) and derives the counting bound for actual permutations.

## Precise scope

On $S_n$, put $H_{x,y}=f_n(\operatorname{type}(x^{-1}y))$ and $U_t=\exp(itH)$. The weights $f_n$ are real. At fixed $n$ the multiset of nontrivial cycle lengths determines the conjugacy class, including the number of fixed points. Begin at the identity, set $P_t(g)=|U_t(g,1)|^2$ and average **probabilities** over $[0,T]$. Write $\overline P_\infty$ for the limit as $T\to\infty$ at fixed $n$. Total variation is half the sum of absolute differences.

All names in the table belong to `ShuffleWalk`. The first theorem takes only a family of weights.

| Statement in [QuantumShuffle.lean](QuantumShuffle.lean) | Quantifiers and conclusion |
|---|---|
| `gerhardt_watrous` | The time average converges. As $n\to\infty$, $\overline P_\infty$ has TV distance tending to one against both uniform on $S_n$ and uniform on $A_n$ extended by zero. |
| `class_adjacency` and `conjugacy_class_walk` | The matrix for the class of any representative is its adjacency matrix. Both limits hold for any sequence of conjugacy classes. |
| `best_time` and `every_time` | For any sequence of point starts, the infimum over real times tends to one against uniform on $S_n$. The same holds for every chosen sequence of times. |
| `every_horizon` | The averaging horizons $T_n>0$ can depend on $n$. |
| `six_sqrt` | If $K^2\ge36n$, the TV deficit against uniform on $S_n$ is at most $\tfrac74(K+7)(e^2/9)^{K+1}+1/\lfloor n/K\rfloor!$. |

[`separation`](Separation.lean) also gives TV at least $1-1/r$ for integers $r\ge1$ and $n\ge1600r^2$, for any comparison law bounded pointwise by $2/n!$. This includes both parity classes. Arbitrary initial superpositions, noncentral generators, decoherence and discrete-time dynamics require separate arguments.

## The representation theory in the proof

1. [Evolution](Evolution.lean) proves unitarity, conjugacy invariance and orthogonality of translates for the matrix exponential. The finite Hermitian spectral theorem gives a finite sum of frequencies. Integrating them proves convergence, including coincident eigenvalues.
2. [Indicator](Indicator.lean) constructs the sign character of the action on a stabilized subset $B$. Mark $a$ in a nonempty set $S$. For a permutation $p$ of $S$ the full-cycle indicator is
   $$\mathbf1_{\{p\text{ is one cycle on }S\}}=\sum_{\substack{B\subseteq S\setminus\{a\}\\pB=B}}(-1)^{|B|}\operatorname{sgn}(p|_B).$$
   If an orbit misses $a$, toggling that orbit pairs terms with opposite signs. If there is just one orbit, only the empty subset contributes.
3. [Projection](Projection.lean) proves a bound for any unitary one-dimensional character in the regular representation. For disjoint translates $Hq$, the squared norms of $\sum_{h\in H}\chi(h)\psi(hq)$ sum to at most one over $q$. [CycleBound](CycleBound.lean) combines the $2^{k-1}$ possible subsets to bound the squared full-cycle sum by $4^{k-1}$.
4. [Packets](Packets.lean) and [WalkMass](WalkMass.lean) embed permutations of the marked support and its complement. The $(k-1)!$ full cycles on a fixed support have equal amplitudes for each complement permutation. Thus the probability that this support is an orbit is at most $4^{k-1}/(k-1)!$. Sum over supports and $k>K$ to bound the chance of any long cycle.
5. [UniformCount](UniformCount.lean) and [Factorial](Factorial.lean) count permutations from a marked cycle, bounding the uniform probability of no long cycle by $1/\lfloor n/K\rfloor!$. [Comparison](Comparison.lean), [Alternating](Alternating.lean), [Tail](Tail.lean) and [Sharp](Sharp.lean) turn these bounds into a single test for every observation.

The [fixed-site calculation](../Papers/recursion/Recursion_LXI_When_Encounters_Resist_Reversal.txt#L705), [Young-diagram proof](../Literature/Long_Cycles.pdf) and [conditional Std reduction](../Literature/LongCycles.lean) are separate arguments. The Lean proof above constructs the stabilizer characters and proves the projection estimate. It takes no character table or cycle count as a hypothesis.

## Reproduce the verification

The [Lean 4.37.1 Comparator project](https://github.com/distinctions-research/distinctions-core/tree/436b3a8dc70fc2502cd7260f37d4e5c60d920e5b/QuantumWalk) selects the limiting average, best measurement time and arbitrary positive averaging horizons. Its [standalone statement](https://github.com/distinctions-research/distinctions-core/blob/436b3a8dc70fc2502cd7260f37d4e5c60d920e5b/QuantumWalk/Challenge.lean) gives all three quantifier orders. The commands below check the full project in this edition.

From the repository root with Elan, Bash and Python 3 installed, run the following. The first build downloads the pinned dependencies.

~~~bash
cd QuantumWalk
elan toolchain install "$(cat lean-toolchain)"
mapfile -t deps < <(grep -h '^import Mathlib\.' ./*.lean | awk '{print $2}' | sort -u)
lake exe cache get "${deps[@]}"
lake --wfail build
lake env python3 -B check.py
~~~

[The checker](check.py) independently reconstructs the integer certificate, recompiles all 16 modules into a fresh directory with warnings as errors, audits transitive dependencies using [Footprint](../Renewal/Footprint.lean) and runs [kernel replay](../Renewal/Replay.lean) on the project declarations with Lean and Mathlib as upstream dependencies. Expect **140 named proofs** in [the index](../proofs.tsv) and **264 theorem declarations** including generated lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Use `--write-index` when intentionally regenerating this project's rows.

The [workflow](../.github/workflows/verify.yml) runs this project in its own job. Machine verification establishes the formal statements. The correspondence to the literature, interpretation and priority remain open to independent review.
