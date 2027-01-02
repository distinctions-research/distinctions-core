# Open problems and related results

[One-page comparison](Relation_to_Existing_Literature.pdf) · [What Lean checks](README.md) · [Verified shuffle proof](../QuantumWalk/Quantum_Shuffle.pdf) · [Fixed rates](../Formation/Fixed/fixed.pdf)

Which questions were already in the literature? The first section compares precise conjectures with the project’s theorems. The next two trace related results in communication, distributed systems, quantum information and many-body physics. The last section develops the walk and flow arguments. A result in a restricted model can be useful even when the broader question stays open.

**Lean** means the indicated declaration in this edition, subject to its definitions and parameters. **Written** means a manuscript argument. **Replay** adds a finite check. **Derived** marks a consequence worked out during this audit. An **external input** is a dependency another project must supply. [Verification instructions](../VERIFICATION.md) distinguish the inventory, builds and replays. The cited authors supply the questions and comparison results. Independent review of the new arguments remains open.

## 1 · Named questions, checked against the original wording

### F1 · Ben-Av, Chen, Goldberger, Kang and Okoudjou, Conjecture 3.3 — direct answer in Lean

[Original statement, p. 12](https://arxiv.org/pdf/2212.04444#page=12) · [journal article](https://doi.org/10.1137/22M1539915) · [definitions](../distinctions-research/Planar/Lean/Basic.lean#L19) · [ben_av_conjecture_3_3](../distinctions-research/Planar/Lean/Conjecture.lean#L26) · [critical_first_order](../distinctions-research/Planar/Lean/Rate.lean#L16)

Take $N=2q+1$ real planar unit vectors. For small positive exponents $p$, the sum of $|\langle v_i,v_j\rangle|^p$ is minimized by repeating two perpendicular directions $q$ and $q+1$ times. Let $p_N$ be the supremum of the initial interval of such optimality. The Lean definition sums ordered pairs and includes the diagonal, a constant $N$. The theorem gives both requested conclusions, with strictness, and the second theorem gives a rate.

$$
p_3<p_5<p_7<\cdots\longrightarrow2,\qquad
\lim_{N\to\infty,\ N\ {\rm odd}}N(2-p_N)=1/\ln 2.
$$

The initial-interval definition matters at ties. Later phases and the full five-vector classification in Conjecture 3.4 are separate.

### G1 · Jørgensen, Conjecture 4.15 — the greedy code in Lean

[Original statement, p. 10](https://arxiv.org/pdf/2502.15019#page=10) · [Chan’s prior partition](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7674638) · [Welter’s formula in Irie, Thm. 2.8](https://math.colgate.edu/~integers/vb15/vb15.pdf#page=6) · [archive §§6–6.1](../distinctions-research/Series/12-Identification/Collective_Computation.md#L211) · [replay](../distinctions-research/Series/12-Identification/collective8.py)

For $k>1$ a power of two, scan the $(k-1)$-subsets of $2k$ labels in lexicographic order, skipping a set whenever it differs from a previously accepted one by a single replacement. The resulting family has $C_k/2$ words, where $C_k=\binom{2k}k/(k+1)$, and every two intersect. **Both clauses concern the output of that specific greedy scan.** Chan’s abstract explicitly distinguishes its optimal clique count from the lexicode claim.

The proof identifies earlier neighbors with downward moves in Welter’s game. XOR translation by any label balances the $2k$ colors since the word length is odd and pair corrections depend only on the lowest differing bit. Two disjoint words omit exactly two labels. At their lowest differing bit the uncorrected XORs disagree while the pair corrections agree by parity in each residue class. Stars and complementary tops now partition the middle Johnson graph. Finite checks at $k=2,4,8$ support the implementation. The arbitrary-even-$k$ question 4.16 is outside this proof.

[The formal proof](Lexicode.lean#L1243) includes the downward-move characterization and proves the greedy recursion directly. It ends with the size and intersection clauses. The graph partition follows in the manuscript.

### H1 · Bárány and Kalai, Problem 7.4 — the exact two-deletion number in Lean

[Question, §7.3](https://arxiv.org/pdf/2108.08804#page=32) · [Two Deletions, pp. 1–7](../distinctions-research/Systems/Two_Deletions.txt) · [Finite-set statement](https://github.com/distinctions-research/distinctions-core/blob/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai/BKChallenge.lean) · [Proof](https://github.com/distinctions-research/distinctions-core/blob/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai/BKSolution.lean) · [Bai’s pinned theorem](https://github.com/Gtorens/tuza-set-pair-lean/blob/a18b8cc2a4fca632410e3b5d38baa046d12ca637/TuzaSetPair/Statements.lean)

How many points suffice to certify that a given point remains in their convex hull after any two erasures? For $d\ge1$ define

$$
B(r,2)=\max_{2\le a\le r+2}\left[a+(r+2-a)\binom a2\right],
\qquad f(d,2)=\max\{3(d+1),B(d,2)\}.
$$

The formula gives **6, 9, 12, 16, 25, 36** in dimensions 1 to 6, and **2,332** in dimension 30. For $r\ge2$ one maximizing integer is $\lceil2(r+2)/3\rceil$.

Above the simplex bound, a common direction reduces the obstruction to a critical hypergraph of rank at most $d$ with transversal number three. The [Lean 4.37.1 project](https://github.com/distinctions-research/distinctions-core/tree/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai) identifies the definitions of criticality and imports [XunDi Bai’s proof of SetPair.vmax_three](https://github.com/Gtorens/tuza-set-pair-lean/blob/a18b8cc2a4fca632410e3b5d38baa046d12ca637/TuzaSetPair/Statements.lean) at a fixed revision. The theorem has no remaining hypergraph hypothesis.

The [earlier Lean development](../distinctions-research/distinctions-lean/Distinctions/TwoDeletions/SmallDimensions.lean) allowed distinct labels to occupy the same point and fixed the target at zero. The [finite-set proof](https://github.com/distinctions-research/distinctions-core/blob/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai/BKDistinct.lean) translates an arbitrary target to zero for the upper bound. For sharpness it assigns the nonzero witnesses distinct radii. Positive rescaling preserves every directional sign test, so each point remains essential. The [manuscript](../distinctions-research/Systems/Two_Deletions.pdf) distinguishes the indexed small-dimensional results from the separate all-dimension proof of the first part.

**The second part, exact $f(3,k)$ for variable $k$, remains unresolved here.** The written bound is linear below and $O(k\log k)$ above.

#### Three written consequences of the same geometry

| Translation | Consequence using Bai’s theorem | Reason |
|---|---|---|
| Tolerant Helly | $H(d,2)=B(d+1,2)$ | Take minimal empty intersections as hyperedges, use ordinary Helly for rank $d+1$, and use the halfspace lower examples on [p. 6](../distinctions-research/Systems/Two_Deletions.txt#L192). The low dimensions have separate constructions. |
| Nadler’s multiple covers | $N(3,d)=B(d+1,2)$ for minimal triple covers by open halfspaces | Complementing the closed halfspaces gives three violations at each point, hence triple coverage. Removing any essential member breaks it. Compare [Kim–Lew, Thm. 6.6 in the paper, also the Nadler discussion](https://link.springer.com/article/10.1007/s00493-023-00044-5). |
| Learning theory | $f(d,2)$ is the worst size of a minimal certificate ruling out any homogeneous linear classifier with at most two mistakes, ties counted as mistakes | Replace each example by its label times its feature vector. Strict separation after deleting the mistakes is equivalent to the origin lying outside the surviving hull. This is a certificate size, with no running-time assertion. |

These three translations share a geometric proof and count as one line of work.

### F2 · Park III.1 and Glazyrin–Park 5.1 — one family, partial

[Park](https://arxiv.org/pdf/1902.09443#page=3) · [Glazyrin–Park](https://arxiv.org/pdf/1901.06096#page=9) · [nullity argument](../distinctions-research/Planar/Notes/nullity.md) · [large multiplicity](../distinctions-research/Planar/Notes/higherRate.md)

For $N=qd+r$, $0<r<d$, the drafts give a first transition $\log_2 3$ throughout $q=1$ and $q(2-p^*)\to1/(2\ln2)$ for fixed $d$ as $q$ grows. They cover Gram matrices and a wider unit-diagonal rank class, real or complex. Compare [the $d+1$ result](https://arxiv.org/abs/1907.10861) and [a $d+2$ preprint](https://hexagonmath.org/pdf/2612.12332v1). Use the actual off-diagonal cost $dq(q-1)+2qr$ when matching normalizations. Exact independence of $d,r$ at every finite $q\ge2$ is stronger than this asymptotic.

### H2 · Positive bases — leading term for fixed redundancy

[Frontiers, pp. 2–8](../distinctions-research/Systems/Frontiers.txt) · [Royer, positive spanning sets](https://www.lamsade.dauphine.fr/~croyer/docs/slidesLIPN26.pdf#page=86) · [related critical hypergraphs](https://arxiv.org/abs/2611.36499)

For fixed $t\ge1$ the manuscript gives a maximum size of a minimal positive $(t+1)$-spanning list of $t^t d^{t+1}/((t+1)^{t+1}t!)+O_t(d^t)$. This is an asymptotic answer in the geometric model. The exact finite maximum, the corresponding closed convex-hull condition, and the hypergraph theorem have different hypotheses.


## 2 · Computer science, communication and distributed systems

### C1 · When cycles stop being enough

[Yu and Neely, Corollary 2](https://eeyuhao.github.io/journal/DualityCodes-IT-2014.pdf#page=9) establish cycle optimality through four users. [Neely, Tehrani and Zhang, Fig. 9(b)](https://ee.usc.edu/stochastic-nets/docs/dynamic-index-coding-it.pdf#page=11) exhibit six users for which cycles miss a better code. The [archive theorem](../distinctions-research/Series/12-Identification/Six_Reader_Networks.md) fills the intervening case and characterizes the weighted six-user problem asymptotically. The finite classification is [replayable](../distinctions-research/Series/12-Identification/readers8.py). The replay reproduces 93 rays, including 18 exceptional directions, and both closure certificates in the chosen ordering region.

An edge $ij$ means that user $i$ wants one independent bit held by $j$. A single sender knows all bits. Use nonnegative fractional packings respecting the capacities. A directed cycle earns one unit of saving and each relabeling of

$$
B=\{01,02,13,24,32,35,41,45,50\}
$$

earns two. For matching to the older figure reverse the edge convention and send labels $0,1,2,3,4,5$ to $1,2,4,5,3,6$. The surprise is that these two ingredients suffice for every six-user instance. Cycles alone suffice for five. If $\nu$ is cycle packing, $\gamma$ optimal asymptotic saving and $\tau$ minimum backward capacity over orders, the sharp bounds are

$$
\nu\le\gamma\le4\nu/3,\qquad 5\tau/6\le\gamma\le\tau.
$$

The nine-edge instance saves 2 against $3/2$ by fractional cycles. Eight jobs per private decoding group can lose a quarter of optimal saving. This comparison allows nonlinear exact codes. It says nothing about the integrality of an arbitrary one-shot packing.

**Derived consequence for guessing games.** [Baber et al., Problem 6.8](https://qmro.qmul.ac.uk/xmlui/bitstream/123456789/11052/2/Riis%20Graph%20Guessing%20Games%202016%20Accepted.pdf#page=19) asks about reversing a digraph. In a line digraph each original edge is a player seeing its predecessor edges. A public-message class is a successful set of assignments for those local guesses, up to the edge convention. Conversely a successful assignment set for an additive alphabet covers the assignment space by translates with subexponential overhead. Indeed a set of fraction $p$ covers a universe of size $M$ using at most $\lceil(1+\ln M)/p\rceil$ translates by random choice. Code the translate and subtract its offset. This gives the asymptotic saving. The converse counting bound works over any alphabet, and large alphabets can be embedded into binary blocks with negligible rate loss by taking products. Reversal preserves cycles and maps $B$ to itself up to $(0\,1)(2\,4)(3\,5)$. Thus **line digraphs of loopless directed multigraphs with at most six original vertices cannot witness an asymptotic reversal gap**. The general existential question is broader.

### C2 · A one-bit gap that survives arbitrarily long blocks

| Archive result | Exact scope | Comparison |
|---|---|---|
| [The Last Bit, §§1–7](../distinctions-research/Series/08-LastBit/Distinctions_The_Last_Bit.md#L110) | With disjoint private inputs, pooling costs at least half of separate reads. Two distinct tasks achieve equality. Repeating a fixed nontrivial task with fixed ownership stays strictly above half even in the limit. | A restriction on what each receiver may pool. The sender is already joint. |
| [The Last Bit, §§16–19](../distinctions-research/Series/08-LastBit/Distinctions_The_Last_Bit.md) | An explicit 201-reader binary parity task costs exactly $117n+1$ for every $n\ge1$. At $117n$ every protocol succeeds on at most $3/4$ of uniform inputs. For varying tasks finite attainment is undecidable even with the limiting rate provided. | [Bridson–Wilton, Theorem A](https://arxiv.org/abs/1401.2273) supplies the reduction input. Compare [Li’s network problem](https://arxiv.org/abs/2205.11461), [Ganz’s index coding preprint](https://hexagonmath.org/pdf/2612.03101v1) and [linear one-symbol overhead](https://hexagonmath.org/pdf/2612.03015v1). Models and permitted decoders matter. |
| [Composition and Entropy, §§7–11](../distinctions-research/Series/09-Entropy/Distinctions_Composition_and_Entropy.md#L301) | For unit triangular binary requests, two ones per row give an explicit linear cost. Three per row and column already allow undecidable attainment with a supplied integer rate and overhead at most one bit. The explicit 9,111-row task costs $5467n+1$. | Answers an internal sparsity question. The uniform failure bound for this sparse family remains a separate issue. |
| [Mixtures, §19](../distinctions-research/Series/08-LastBit/Distinctions_The_Last_Bit.md#L1380) | Even with both individual cost functions supplied, whether some positive mixture attains their common limit is undecidable for a family of invertible binary matrices differing in two entries. | Each fixed length can be searched exhaustively. The unbounded existential quantifier is essential. |
| [Small Networks and Entropy](../distinctions-research/Series/11-Capacity/Small_Networks_and_Entropy.md) and [The Entropy Boundary](../distinctions-research/Series/12-Identification/The_Entropy_Boundary.md) | A 30-reader model exhibits a nonsemialgebraic price curve. Through six users the price is piecewise linear by C1. The first possible reader count is bracketed by 7 and 30. | Transfers prior entropy work, including [Chandler](https://hexagonmath.org/2612.03130v1) and related [Csirmaz](https://arxiv.org/abs/2612.21228). No new claim to the original entropy-cone theorem. |

### C3 · An incidental groupcast example with just 254 messages

**Derived from** [the dependency system in §§9–11](../distinctions-research/Series/09-Entropy/Distinctions_Composition_and_Entropy.md#L376). Compare [Blasiak, Kleinberg and Lubetzky’s index coding formulation](https://arxiv.org/pdf/1004.1379#page=2). Give each signal its own independent $n$-bit message. For every functional dependency $D\leftarrow S$ make a receiver that wants $D$ and knows $S$. The result has **254 messages, 906 receivers and at most three side-information messages per receiver**. Repeated demands are allowed. Its fixed binary zero-error broadcast length is exactly $251n+1$.

*Lower bound.* Within a public-message class the three roots determine all messages, so there are at most $2^{3n}$ assignments. With only $251n$ public bits every class must saturate this bound. The full root cube would realize all dependencies, ruled out by the Fano and matrix argument in §§9–10.

*Upper bound.* Section 10 gives a binary linear realization with one bit of one root fixed. The resulting $3n-1$ dimensional subspace satisfies every dependency. Send the coset label. Subtracting a known representative and adding it back after decoding costs zero additional bits. Section 11’s variable presentation gives the same undecidability reduction with bounded side information. This transfer avoids the larger sparse-request implementation, at the price of groupcast.

**Replay.** The [algebra program](../distinctions-research/Series/09-Entropy/algebra5.py) generates 8 unary, 873 binary and 25 ternary dependencies. The shortened construction passed 27,180 checks across $n=1,\ldots,30$. The all-length lower bound is mathematical.

### C4 · Database dependencies and rank-three closure operators

**Derived.** Use the same dependencies on 254 attributes as closure rules. In [Gadouleau’s definitions, §2](https://arxiv.org/pdf/1307.6059#page=4), three roots span, and two attributes cannot span because $2^{3n-1}>2^{2n}$ for $n>1$. The rank is three. A uniform input on three $n$-bit words, ignoring one bit in the encoding, produces entropy $3-1/n$ in base $2^n$. Thus the entropy supremum is three. Exact entropy three would force all root tuples and the full Fano identities. Their bijection argument forces a finite abelian group of exponent two, so even allowing arbitrary finite alphabets reduces to binary vector spaces. Section 10 rules that out for this instance.

The §11 family therefore yields undecidable finite solvability of general rank-three closures **even promised entropy three**. Compare [Kühne and Yashfe on entropic matroids](https://arxiv.org/abs/2206.03465). General closures need not satisfy matroid exchange. The deduction concerns functional dependence and equality of a supremum, with no claim about general database implication.

### C5 · Exact learning with bounded query size

[How Many Experiments, §§1–3.6](../distinctions-research/Series/12-Identification/How_Many_Experiments.md) gives a deterministic adaptivity tradeoff for sign tables. [The replay](../distinctions-research/Series/12-Identification/rounds8.py) recovered 1,024 oriented tables and 90 random tables. [Finding a Distinguishing Experiment](../distinctions-research/Series/12-Identification/Finding_a_Distinguishing_Experiment.md) separately distinguishes polynomial-time shortest-witness search from NP-hard signal maximization.

**Derived coverage-function version.** Take $m$ unknown sets on a known $K$-element universe, all weights one, $K\ge2$ fixed. The value query returns the size of a union on at most $b$ named sets for fixed $b\ge1+\lfloor\log_2 K\rfloor$. Deterministic exact identification with a linear number of queries needs and admits $K$ rounds, as $m$ grows. For a fixed panel the exponent is $1+\lfloor\log_2 K\rfloor$.

To transfer the proof, encode membership by a minus sign and add a known all-positive anchor if needed. The universe size minus a union value counts columns positive on the entire queried subset. By inclusion–exclusion, asking every subset of that same set in the same round recovers its complete marginal, at constant overhead. The moment algorithm therefore applies without paying for the anchor. The free-row and parity adversaries preserve every queried marginal. The complete function determines the incidence multiset by inclusion–exclusion, including empty columns since $K$ is known. Compare [Chakrabarty–Huang](https://arxiv.org/pdf/1205.1587#page=4) and [Black et al.](https://arxiv.org/pdf/2505.05009#page=4). The argument uses neither arbitrary weights nor randomization.

### D1–D4 · Distributed protocols, automata and reversible computation

| Problem and evidence | What follows | Boundary or prior result |
|---|---|---|
| D1 · [Receiver.sound](../Renewal/LocalWitness.lean#L52) and [vacancy orbit](../Renewal/VacancyOrbit.lean), Lean | With one vacancy on a ring of $N$ seats divisible by four, the original neighbors each report 1 for displacement 2 or 3 modulo 4. Two ones certify that every occupant has left their launch seat, despite reversals. | [Wilson’s graph puzzle, cycle case](https://link.springer.com/article/10.1007/s00283-024-10358-x) supplies the orbit context. Prepared seat marks and order preservation carry information. Silence gives no certificate. |
| D2 · [When Work Keeps Its Own Time, §§6–16](../Papers/common-world/When_Work_Keeps_Its_Own_Time.txt#L95), written | For the two incoming streams with lookahead $k\ge2$, $N\ge2k+2$, all initial orders have infinite maximal service exactly when $1/(k+1)<m/N<k/(k+1)$. In the balanced capped 24-site example at reach two, every 65 moves serve every customer. | Related to [scheduling by edge reversal](https://doi.org/10.1145/69558.69560). Atomic safe meetings and counts of completed moves are essential. No claim of wait freedom with crashes, arbitrary idling or wall-clock delays. |
| D3 · [future_coarsest](../distinctions-research/Lean/Distinctions/Observers.lean#L128), Lean | Two states with the same future observable response to all command words can share a state of a deterministic quotient. Every stable quotient determines this response. | [Moore](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf) and [Rutten](https://www.cs.cornell.edu/courses/cs4810/2022sp/Handouts/Rutten.pdf#page=90), with [source notes](../ATTRIBUTION.md#L77). A formal recovery of classical behavioral equivalence. |
| D4 · [What a Closed Observer Must Carry, pp. 1–6](../distinctions-research/Systems/What_a_Closed_Observer_Must_Carry.txt), written | The reset-or-toggle bit with both starts and preserved command has exact reversible internal state cost $F_{T+3}$ for horizon $T$, or 233 states at ten contacts. | One reusable reversible transition must handle all continuations. [Nayak’s automaton result](https://arxiv.org/abs/quant-ph/9904093) concerns a different recognition model with measurements. |


## 3 · Quantum information, error correction and many-body physics

### Q1 · Exactly what one address bit buys

[Knill–Laflamme, Thm. 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13) gives the exact error-correction criterion. [Nielsen–Chuang](https://arxiv.org/abs/quant-ph/9703032) gives the orthogonality mechanism for exact unitary programs. [Bény–Oreshkov](https://arxiv.org/abs/0907.5391) treats approximate recovery with a different optimization criterion. The [four-port model](../distinctions-research/Guide/Access.md#L44) asks how the accessible port label changes the best Bell overlap when the stored qubit is half of a Bell pair.

| Available side information | Optimal Bell overlap | Formal evidence |
|---|---:|---|
| No label, four equiprobable Pauli ports | $1/2$ | [Refill.optimum_fidelity](../distinctions-research/distinctions-lean/Distinctions/Observer/RefillFidelity.lean#L192) |
| Which of two specified pairs contains the port | $(1+1/\sqrt3)/2\approx0.788675$ | [Refill.report_optimum](../distinctions-research/distinctions-lean/Distinctions/Observer/RefillReport.lean#L62) |
| Full address | $1$ | [RefillAddress, optimum](../distinctions-research/distinctions-lean/Distinctions/Observer/RefillAddress.lean#L142) |

The required address dimension for exact isometric recovery is four, allowing a residual environment. A generic bit need not supply the specific partition. The physical singlet interpretation and the finite channel calculation should be checked separately. [Migdał and Banaszek](https://arxiv.org/abs/1107.3786) already treat single-particle loss in a decoherence-free encoding. In [Before the First Comparison, pp. 20–26](../distinctions-research/Systems/Before_the_First_Comparison.txt), the known-site refill dynamics and unknown-site phase contrast are additional written results. Phase contrast is a different observable from Bell overlap.

### Q2 · An independent witness with one bit of entropy deficit

[The Last Witness Bit, Thms. 2–3](../Witness/witness.tex#L126) · [companion](../Renewal/WitnessBit.md) · [Kłobus et al., §V.C](https://arxiv.org/pdf/1906.01311) · [Gregoratti–Werner, Prop. 2](https://arxiv.org/pdf/quant-ph/0209025)

States whose proper marginals are maximally mixed and environment-assisted correction both have precedents. Here **saturation forces the marginal property**. If an independent $n$-qubit state $\sigma$ distinguishes idle from each $X_i$ with binary error at most $e$, then for any proper subset $A$,

$$
\lvert A\rvert-S(\sigma_A)\le n-S(\sigma)-1+h_2(e).
$$

At zero error and $n-S(\sigma)=1$, every proper marginal is maximally mixed. For a balanced action flag and no side information, full access gives Bell overlap 1, any missing witness site gives $1/2$, even retaining the working qubit. Independent hiding with probability $q$ per site gives $[1+(1-q)^n]/2$. A promise covering only one known site would change the conclusion. **Written entropy and recovery proof.**

The [Lean calculation](Witness.lean#L495) starts with a purity cap and orthogonality for every single flip. In rational complex coordinates it derives the support equations and [computes all proper marginals](Witness.lean#L436). The cap follows at saturation because the orthogonal equal mixture has entropy $n$, hence is the identity divided by the dimension.

### Q3 · Noisy trees with incomplete output

[Yadavalli and Marvian, Discussion, p. 15](https://inspirehep.net/files/12c8dd95f94d52ea1ef2a33024408466#page=15) identify non-Clifford encoders, other noise processes and incomplete access as directions. [How Matter Hides a Memory, pp. 8–14 and 28](../distinctions-research/Systems/How_Matter_Hides_a_Memory.txt#L428) supplies a concrete example. A specified binary branching contraction with state-dependent losses allows recovery from addressed live outputs alone with squared fidelity at least **0.998992254016 at every finite depth**, unconditionally. The inductive bound closes because

$$
0.000095+0.832(0.0006)+4(0.0006)^2=0.00059564<0.0006.
$$

For predetermined located losses in the recorded variant, $k$ intercepted ports at depth at least $h$ add at most $k^5(0.84)^h/0.31$ to the exterior bound. The addition tends to zero even at exponential $k$ with exponent below $-\ln(0.84)/5$. This is a **written construction addressing a published research direction**. The exact Bell-tree threshold, independent Haar draws at each node, and arbitrary adaptive interception remain outside this example.

### Q4–Q8 · Other exact targets

| Evidence | Result | Literature boundary |
|---|---|---|
| Q4 · [The Cost of a Common World, Thms. 13, 16, 22–23](../distinctions-research/Systems/The_Cost_of_a_Common_World.txt#L914), written | With inaccessible bath in the specified Ising repetition model, optimal Bell overlap is $(1+\mathrm{TV}(P_+,P_-))/2$ for classical spin laws started at opposite signs. Site-measurement leakage multiplies this by $(1+e^{-n\lambda t})/2$. On a full finite positive-rate flip graph, perfect path visibility requires and suffices that every jump overlap has unit modulus and each directed loop has product one. | [Liu–Lieu](https://arxiv.org/pdf/2307.09512) on strong symmetry. The exact finite-channel relation and the loop test depend on the bath model. No generic autonomous noise threshold follows. |
| Q5 · [What Two Observers Owe, §20](../distinctions-research/research/independence/paper.tex#L472), written | Two five-qubit perfect codes, one correctable Pauli error per block, clean logical $ZZ$ coefficient normalized to one. Minimum worst coefficient change at Pauli weight caps 6–7, 8–9, 10 is respectively $24/25,16/35,0$. Below six there is no clean term. | [Vy, Wang and Jacobs](https://arxiv.org/abs/1210.8007) and [Young et al.](https://arxiv.org/abs/1307.5893) on error-transparent interactions. A coefficient tradeoff under ideal resets leaves the cost of a full fault-tolerant architecture open. |
| Q6 · [NoiseWord.three_qubit](../distinctions-research/distinctions-lean/Distinctions/Observer/NoiseQubit.lean#L219) and [sharp example](../distinctions-research/distinctions-lean/Distinctions/Observer/NoiseWordExample.lean#L133), Lean | If each antipodal pair can be shortened by some word in a family of Kraus qubit channels, a single word of length at most three contracts uniformly. Dephase, Hadamard, dephase attains the worst length. | Compare [Zhou’s qubit channel classification](https://arxiv.org/pdf/2402.18765). The quantifier swap is the result. This is distinct from synchronizing arbitrary finite automata. |
| Q7 · [one-visit necessity](../distinctions-research/distinctions-lean/Distinctions/Observer/RenewalAccess.lean#L49) and [AccessVisit.criterion](../distinctions-research/distinctions-lean/Distinctions/Observer/RenewalAccessGate.lean#L76), Lean | For the conserved-control protocol with visits A, C, A and the specified target, a material space of dimension $D$ works exactly when $D\ge2d$ for starting support dimension $d$. | [No-programming](https://arxiv.org/abs/quant-ph/9703032) explains the orthogonality obstruction. Extra visits or different targets change the resource problem. |
| Q8 · [Four Questions](../distinctions-research/Guide/FourQuestions.md) and [Memory](../distinctions-research/Guide/Memory.md) | In the stated real Clifford model, local test preservation constrains a globally hidden sign. Reversible recording leads to a ball in the memory reconstruction. A residual clue and the specified composition rule leave dimensions one and three for a single memory. | Compare [Hardy–Wootters, limited holism](https://arxiv.org/abs/1005.4870) and [Müller and Masanes, direction bits](https://arxiv.org/abs/1206.0630). No unrestricted derivation of complex quantum theory, spacetime or the commuting versus tensor-product boundary is claimed. |

### M1–M3 · Models in which the observer changes the answer

**M1 · Reversible continuation.** [Continuation, Thm. 1](../Paper/continuation.tex#L40) uses a stationary random-time inspection of a two-channel relay. In one conjugation block of odd dimension $d$, the probability of unlike entry and exit is at most $1-1/(2d)$. This reflects the odd-dimensional obstruction studied by [Morelli, Llorens and Siewert](https://arxiv.org/abs/2404.15179). The archive supplies a dynamical interpretation and a stability estimate to a reversal-odd partial involution. Sampling every launch once changes the weighting.

**M2 · A sign shared by two propagating fields.** [Fields, Thm. 3](../Paper/fields.tex#L36) has a fair sign on a tracial background. The accessible region is divided into fixed disjoint blocks with even operations, classical communication and independent ancillas without parity coherence. For the two field masses $p_j,q_j$ in each block and independent fair signs $\epsilon_j$, bias $D=2P_{\mathrm{success}}-1$ obeys

$$
D_{\rm blocks}=\mathbb E\left|\sum_j\epsilon_j\sqrt{p_jq_j}\right|,\qquad
D_{\rm joint}=\sqrt{\left(\sum_jp_j\right)\left(\sum_jq_j\right)}.
$$

Compare [Lugli, Perinotti and Tosini](https://arxiv.org/abs/2002.10197) on pure bipartite states. This mixed-state calculation quantifies a different restriction. The [numerical example](../Paper/fields.tex#L198) uses $512^2$ cells, $J=7/8$, $h=1/8$, $t=128$, at least 128 external hops and no intermediate inspections. Joint success is about 90.99% versus at most 50.12% for singleton readers. [Reproduction code](../replay.py). The access gap does not imply superluminal signaling.

**M3 · Geometry while a memory is operating.** [Formation](../Paper/formation.tex) and [Service](../Paper/service.tex) study a moving ring prepared with a particular order and coherent excitation. At times $cN^{3/2}$, local honeycomb charts of radius $R=o(\sqrt N)$ form with probability approaching one. The service construction lets coherent work coexist with changing contacts. For $N=n^4$ with even $n$, error in any of $2n$ scheduled parity checks has probability at most $\pi^2/(9n^2)$ at $h/\kappa=n^{-5}$. [Finite arithmetic](../Renewal/Headline.lean) is in Lean. The dynamical estimates are written. Compare the emergent-geometry programs of [Konopka et al.](https://arxiv.org/abs/0801.0861) and [Konopka](https://arxiv.org/abs/0805.2283). This construction changes the preparation, dynamics and observable.

[The Price of a Perfect Return](../Formation/Fixed/fixed.pdf) adds a dressed single excitation launched at table zero on an even ring. The initial parity is known. A reader checks parity at every fastest half-cycle. For any confidence below one, suitable positive rates held fixed as the ring grows allow linearly many successful checks together with final turnover. For either the dressed uniform wave or the central macroscopic sine packet, any one fixed positive rate ratio leaves joint success bounded away from one in the large-ring limit, even with the best final check date chosen in advance. For the middle-half sine packet, failure of any parity check vanishes up to and including $\kappa T/N=1/8$. This threshold concerns the check history alone. [Lean](FixedRates.lean) covers finite identities. The limiting results are written arguments under review. Other schedules, growing charts at fixed rates and general self-correcting memory remain open.

### Scope of the comparison

1. **An unrestricted QEC conjecture.** The noisy-tree witness is model-specific. [Alhejji et al.](https://arxiv.org/abs/2607.17319) already address Hastings’s erasure-simulation problem. The adaptive multi-interval result in [Theorem 20](../distinctions-research/Systems/The_Cost_of_a_Common_World.txt#L1365) refers to a separate Carrier_Cuts.md supplement absent from this snapshot.
2. **A general solution of distributed consensus.** The two-bit certificate uses a one-dimensional conserved order and prepared marks. It gives a sound positive test. The service result presupposes the specified local transactions.
3. **A derivation of all physical dynamics.** A local honeycomb chart or a constraint on reversible measurements does not determine a metric theory of gravity. The shared-orientation discussion also refers to an absent A_Common_Orientation.md supplement. These omissions bear on those particular claims.


## 4 · Results derived during this search

These arguments grew out of comparing the archive with published questions. The [proof guide](README.md) specifies the exact formal coverage for each.

### W1 · A Lean-verified extension of Gerhardt–Watrous (2003)

[Gerhardt and Watrous (2003, pp. 8–9)](https://arxiv.org/pdf/quant-ph/0305182#page=8) proved a deficit for the transposition walk on the class of $n$-cycles. That class has uniform mass $1/n$, so the deficit detected this way vanishes with $n$. Their [§4](https://arxiv.org/pdf/quant-ph/0305182#page=13) asks the separate quantitative question of a constant lower bound for the limiting distribution.

[Recursion LXI, §43](../Papers/recursion/Recursion_LXI_When_Encounters_Resist_Reversal.txt#L705) uses a character expansion for the chance of fixing one point. The [Lean proof](../QuantumWalk/README.md) looks for **any long cycle** using [signed stabilizer characters](../QuantumWalk/Quantum_Shuffle.pdf).

For the point-start continuous-time walk with any real cycle-type weights, $\inf_t d_{\rm TV}(P_t,U_{S_n})\to1$. The limiting time average has distance tending to one from both $U_{S_n}$ and $U_{A_n}$. Lean proves convergence at fixed $n$ from the matrix exponential, then proves the limits as $n$ grows. [The final statements](../QuantumWalk/QuantumShuffle.lean) include the class adjacency specialization. An alternating sum of stabilizer characters detects a full cycle on each candidate support. Orthogonality bounds the total squared amplitude. The [earlier proof](Long_Cycles.pdf) uses the [Frobenius and hook length formulas, Thms. 4.47 and 4.53](https://arxiv.org/pdf/0901.0827#page=61).

At $n=1000$, a cycle longer than 190 has probability at least $0.999824905$ under uniform and at most $10^{-20}$ under the walk. Thus total variation exceeds **0.999824904**. These are Lean inequalities for the actual permutation space. [He et al., Fig. 6 and Eq. (72)](https://arxiv.org/pdf/2609.13387#page=15) report a numerical plateau for the two-cycle quantum walk and a comparison for dynamics with dissipation. The theorem here concerns coherent evolution. Independent scrutiny of the correspondence and priority remains welcome.

### W2 · The Szegedy transposition walk — an endpoint formula and a check on the preprint

[Banerjee, arXiv §5.3](https://arxiv.org/pdf/2311.02843#page=22) discusses the difficulty of computing individual ordered-edge probabilities. For the stated outgoing identity start, both reflections preserve the span of the outgoing and incoming copies of each irreducible character. The resulting two-dimensional recurrence yields exact edge probabilities. The same long-cycle argument gives separation tending to one for either measured vertex, even within its parity class.

For five cards, after two applications of $W=R_B R_A$, let $g=(1\,2\,3\,4\,5)$. The edges $(g,g(1\,2))$ and $(g,g(1\,3))$ have probabilities $0.0016384$ and $0.0005184$. This refutes independence of the transposition in the cited arXiv text under those definitions. The [Lean proof](EdgeWalk.lean#L338) and an [independent integer replay](examples.py) give both values. The preprint’s coherent projection and this basis measurement are distinct. The [journal version](https://doi.org/10.1016/j.laa.2026.04.006) was not checked in full, so the correction is limited to the arXiv version.

<a id="flow-convergence"></a>

### P1 · Bonifaci et al., §11 — convergence for the two-norm law and an interval of powers

[Physarum-Inspired Multi-Commodity Flow Dynamics, equations (5), (7) and (8)](https://arxiv.org/pdf/2009.01498#page=5) · [conjecture following Theorem 7 and Theorem 8](https://arxiv.org/pdf/2009.01498#page=20) · [earlier single-commodity analysis](https://arxiv.org/pdf/1901.07231) · [archive comparator, Thm. 4](../distinctions-research/Systems/What_a_Closed_Observer_Must_Carry.txt#L644)

The authors ask whether the trajectory converges to *some* optimizer even with multiple optima. Their Theorem 8 gives an objective bound for a particular scaled quadratic law. The archive’s connected-support theorem evolves potentials as separate variables. Here potentials instead solve the network equation instantaneously, as required by the published model.

**Claim for review.** Let $A$ be a finite real matrix, $B$ a feasible demand matrix and $c_e>0$. For $x(0)>0$, solve

$$
L(x)P=B,\qquad L(x)=A\,\mathrm{diag}(x_e/c_e)A^\top,\qquad
z_e=\|(A^\top P)_e\|_2/c_e,\qquad
\dot x_e=x_e(z_e^{\mu_e}-1),\quad 1\le\mu_e\le2.
$$

Then $x(t)$ converges to one minimizing capacity vector, including when optimal support is disconnected. This covers the original two-norm law $\mu_e=1$. It leaves the full class of increasing responses in equation (8) unresolved.

**Proof.** Use the Frobenius inner product. Write $C=\sum c_ex_e$, $E=\langle B,P\rangle=\sum c_ex_e z_e^2$, $\Phi=(C+E)/2$. For positive $x$ one may work on the fixed image of $A$ where $L$ is invertible. Thus $A^\top P$ is unique and smooth in $x$. Differentiating the inverse gives $\partial_e\Phi=c_e(1-z_e^2)/2$. Since $(1-z^2)(z^\mu-1)\le0$, $\Phi$ is nonincreasing. The field is locally Lipschitz on the positive orthant, $x_e(t)\ge x_e(0)e^{-t}$ and $C\le2\Phi(0)$. This gives global existence.

For $x\ge0$ extend $\Phi$ by the variational formula

$$
\Phi(x)=\min_{AQ=B}\frac12\sum_e c_e\left(x_e+\frac{\|Q_e\|_2^2}{x_e}\right).
$$

At a zero coordinate use zero for $0/0$ and infinity for a nonzero numerator. For $x>0$ the minimizing flow is $Q=\mathrm{diag}(x/c)A^\top P$, by completing the square. The extension is lower semicontinuous since bounded objective controls the flows by $\sum c_e\|Q_e\|_2$, so a minimizing sequence along any convergent sequence of capacities with bounded values has a convergent flow subsequence. Equality in the arithmetic–geometric mean inequality shows that the minimizers are exactly $y_e=\|Q^*_e\|_2$ for flows minimizing $\mathrm{OPT}=\min_{AQ=B}\sum c_e\|Q_e\|_2$. Such a flow exists by coercivity.

For any such $y$ consider the weighted relative entropy

$$
D_y(x)=\sum_e \frac{c_e}{\mu_e}\left[x_e-y_e+y_e\ln(y_e/x_e)\right],
$$

with bracket $x_e$ if $y_e=0$. This is nonnegative. Convexity of $z^\mu$ and concavity of $s^{\mu/2}$ at 1 give

$$
z-1\ \le\ \frac{z^\mu-1}{\mu}\ \le\ \frac{z^2-1}{2}\qquad(z\ge0).
$$

Use the upper bound for the positive $x_e$ term of the derivative and the lower for the negative $y_e$ term. Since $E=\langle Q^*,A^\top P\rangle\le\sum c_e y_e z_e$, we obtain

$$
\dot D_y
=\sum_e c_e(x_e-y_e)\frac{z_e^{\mu_e}-1}{\mu_e}
\le (E-C)/2-\sum_e c_e y_ez_e+\mathrm{OPT}
\le \mathrm{OPT}-\Phi.
$$

Integration and monotonicity imply $0\le\Phi(x(t))-\mathrm{OPT}\le D_y(x(0))/t$. Choose any cluster point $y$ as $t\to\infty$ using boundedness. Lower semicontinuity makes it optimal. Now reuse this $y$ in the derivative inequality. Along its defining subsequence $D_y\to0$, including the zero coordinates. Monotonicity implies convergence to zero along the full trajectory. Each summand vanishes only in the limit $x_e\to y_e$. Thus $x(t)\to y$. $\square$

The proof controls capacities. A unique limiting potential on components joined by vanishing edges would require an additional argument. Positive per-edge multiplicative speeds in the differential equation can be handled by dividing the corresponding comparator weights by those speeds.
[Lean checks the finite inequalities](Physarum.lean). The global existence, variational extension and convergence arguments above are written mathematics.
## 5 · Reproduction and claim boundaries

From the repository root run `python3 -B Literature/examples.py` for the exact table, the five-card calculation and the small network examples. Add `--repo .` to rerun the original readers and dependency calculations. See the [proof and assumption guide](README.md) for the Lean commands.



**Search limit.** The search compared primary papers, preprints, problem lists, exact conjecture numbers, later works citing those problems, and adjacent terminology. It can miss fresh preprints, unindexed manuscripts, equivalences under other names or unpublished work.
