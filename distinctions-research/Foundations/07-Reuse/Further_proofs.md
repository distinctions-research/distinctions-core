# Further proofs for the review

These notes make three connections between chapters precise. They are finite mathematical arguments. The observational analysis is separate. Proposition numbers refer to the accompanying reading edition.

## 1. The hierarchy of readers and the hierarchy of interventions

The three costs in this study parallel the timing distinction in §6.2 of *Distinctions*. Here the structure selected in advance is the set of read addresses. The old chapter optimized over an entire tree and charged peak edge width on total tasks. Here a caller selects a partial constraint on a single underlying function. The two problems have different feasible sets.

Write $P_u$ for the role tuples on which changing the port affects use $u$. For a candidate class $F$ of Boolean conditions, its exact number of observable profiles across a set $U$ of uses is

$$
N(U)=\left|\left\{f|_{\cup_{u\in U}P_u}: f\in F\right\}\right|.
$$

Proposition 1 proves both implications. If $F$ is unrestricted, the logarithm to base two is just the size of the union. This number prices **which rule** must be identified. In contrast, $J$ prices how many raw addresses must be read to compute **one particular rule** on those tuples. More visible tuples can increase the former and leave the latter unchanged.

Fix the use family and append, one at a time, the complete constraints from each use in order of installation. Joint width is a nondecreasing integer between zero and d. It may remain flat while a previously optimal subset becomes infeasible, because another subset of equal size might still work. To monitor this effect, let $\mathcal A_k(U)$ be the family of subsets of size k on which one decoder works across U. This family can only shrink. At width k, membership amounts to avoiding every collision between opposite demanded labels. For a candidate list of $r$ legal address subsets, each with a possibly different cost, the proof of Proposition 5 shows that infeasibility of all r candidates has a witness on at most $2r$ uses. This is a useful finite failure certificate even when the exact decoding function has not been selected.

For role tuples drawn with weights and a fixed subset, the smallest probability of a changed result is the sum of minority masses in the cells of **pivotal** observations, using their original probabilities. Minority mass on all inputs would price internal agreement instead. A profile law estimated from replay cannot stand in for the distribution after deploying a different policy.

## 2. Why the graph of callers is a genuine graph problem

Take an arbitrary finite simple graph with at least one edge. Allocate one distinct binary address to each edge. Add one hidden input b, and let the common function be $F(a,b)=b$. Orient every edge. At an edge's address, give the tail use the row with b zero and the head use the row with b one. Give neither row to other uses. Isolated vertices can have empty demands. The projection that drops b makes each use individually feasible. Two uses conflict exactly when adjacent. Thus the caller graph of a **fixed projection** in Proposition 3 can realize any simple graph, even with one common Boolean function. Extra edges or the price of other projections must not be inferred from this construction. It allows the address as a candidate input even though b alone computes F. To make every address bit formally essential, use $F(a,b)=\mathrm{parity}(a)\oplus b$ and change each required b value by the corresponding parity.

There is a dual use of graph coloring. Suppose instead the sender sees private $x$, the receiver already sees $y$, and a function $f(x,y)$ is required only on a promise domain $D$. Connect two values of $x$ whenever both can occur with the same $y$ and the two answers differ. Then the least number of message symbols equals the chromatic number. An edge requires different messages. A proper coloring leaves only one answer among inputs of any color at a given y. With a full product, the graph is complete multipartite after grouping identical response rows, recovering the original row-count theorem. When the two stages share a variable $w$, color independently for each w and reuse the alphabet. The required alphabet size is the maximum chromatic number over w. This also proves the row assertion on page 10 as a special case.

## 3. A sharp quantitative result for two blocks

In the setting of Proposition 7 let $C$ include the group label and its connected component. Within one nontrivial component, center all functions. Write $P,Q$ for conditional expectations onto functions of the first or second raw block. Define $\rho$ to be the maximum correlation of unit-variance functions of those two blocks within the component, taking zero if one block is constant. Connectivity implies $\rho<1$ in the finite case, since equality would give a nonconstant function of either variable constant across every edge.

For equal resampling probabilities, $K=(P+Q)/2$. Let $A(u,v)=u+v$ on the Hilbert direct sum of the two centered ranges. Then $AA^*=P+Q$. The norm squared of A is $1+\rho$, by expanding $\|u+v\|^2$, bounding the cross term and choosing two equal-norm maximizers. If one subspace is zero the result follows from the other projection. Consequently the spectral gap on this component is $(1-\rho)/2$. Let $\rho_*$ be the largest such value on nontrivial components. For real targets,

$$
R\;\le\;\mathbb E\,\mathrm{Var}(\mathbb E[T\mid C]\mid Z) + \frac{R_1+R_2}{1-\rho_*}.
$$

The first term is the cost of not knowing the component. On connected groups it vanishes. The multiplier is optimal by taking a corresponding eigenfunction supported on a slowest component. If no component is nontrivial there is only the first term.

**Why this matters.** Let two fair bits agree with probability $1-\epsilon$, with symmetric noise and $0<\epsilon<1/2$. Take constant summaries and target $T=X_1$. The local losses are $\epsilon(1-\epsilon)$ and zero. The joint loss is $1/4$. Every pair is possible, so the graph is connected, yet local loss can be arbitrarily small while joint loss stays fixed. Here $\rho=1-2\epsilon$. Taking $T=X_1+X_2$ gives equality in the displayed bound. The exact observer construction is stable under local approximation only with quantitative control on the environment's correlations.

References [1–7] in the reading edition provide the background. The particular proofs and examples are supplied for review. No claim about publication priority or machine-checked verification is made.
