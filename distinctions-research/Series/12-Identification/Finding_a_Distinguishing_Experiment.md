<!-- part IDENTIFICATION    /    EXPLICIT INPUT -->

# Finding a distinguishing experiment

**Two laboratories give you complete specifications of their systems. Which workload should you run to tell them apart?** There are two natural objectives. Minimize the number of names in the experiment, or maximize the difference in observed price. In a concrete family of binary computations these objectives have different computational complexity.

Each system is an explicit table of $m$ named rows and $K$ binary columns. Each column is implemented by a block of five readers. A workload assigns nonnegative proportions $p_i$ summing to one to the rows. The order of a workload is its support size. Let $C_U(p)$ be the optimal broadcast cost per instance of table $U$. We allow arbitrary nonlinear encoding and decoding.

### Results

| Task on two explicit tables | Guarantee |
|---|---|
| Decide whether any price differs | Sort the columns up to reversal |
| Find a minimum-order witness | Polynomial time, equal weights |
| Maximize the absolute gap | NP-complete threshold problem |
| Maximize with an order limit | Already encodes parameterized clique |
| Approximate within $\epsilon K$ bits | $m^{O(1/\epsilon^2)}$ times polynomial work |
| Maximize at fixed width | $2^K$ times polynomial work |

The hard instances have a particularly simple optimizer. It runs one copy of each of two names for each vertex of a maximum clique. Allowing arbitrary real proportions cannot improve the optimum. The gap between consecutive clique numbers is a whole bit **per instance**.

*Notes.* Companion paper *How many experiments are enough?* treats a hidden table. Its resource is the number of price observations. All polynomial time bounds here refer to the explicit input length.

<!-- page -->

## 1. Why a price is a sum of absolute values

Five readers own respectively $a,b,c,z,d$ over the binary field. Set $t=b+c+z$. A column entry selects $j=0$ or $1$, giving requests

$$
(a+b+jz,\ c,\ b,\ z,\ d+t).
$$

A common sender knows every input. Each reader sees its own bits across the batch and the same fixed-length message. All outputs must be exact. For $n_0,n_1$ instances of the two types with sum $n$, the optimal price is $3n-\min(n_0,n_1)$.

Send all of $t$, then $b_0,c_1$ with subscripts denoting restrictions to a type. Pair $b_1$ with $c_0$ as far as possible and send their matched sums and all leftovers. The second and third readers know opposite halves of each pair. The first gets $b+z$ from $t+c$ on type one.

Conversely fix a message. On successful inputs, specifying $a,d$ recovers $t,b_0,c_1$ from the responses. Give also the shorter of $b_1,c_0$. Now all of $b$ or all of $c$ is known, so its owner supplies the other and $t$ determines $z$. There are at most $2^{2n+\min(n_0,n_1)}$ successful inputs per message. Counting proves the claim.

### The explicit optimization problem

Take $K$ blocks on disjoint readers. At a fixed message the bounds multiply since each block can recover its own inputs with the stated extra bits. Write $u\in\{\pm1\}^m$ for a column in signs, repeated according to multiplicity. We obtain

$$
\boxed{C_U(p)=\frac{5K}2+\frac12\sum_{u\in U}|\langle p,u\rangle|.}
$$

Rational proportions describe finite workloads by clearing denominators. The formula extends continuously to the simplex. Reversing any entire column preserves all prices.

<!-- page -->

## 2. The first nonzero moment

Orient each column to start positive and merge repetitions. For two tables let $b_j$ be their signed multiplicity differences on the resulting $s\le2K$ distinct patterns. Write $R_i$ for row $i$ on those patterns and use coordinatewise multiplication. We look for the shortest even word in the rows whose product has nonzero pairing with $b$.

### Why this solves the experiment problem

On any subset of names every function of signs invariant under reversal has a basis of even products. Indeed the sign products are orthogonal under the uniform measure, and odd products change sign on reversal. Thus no price can differ on a set with all even moment differences zero. If $b$ is nonzero, some even moment differs since the indicator of an unoriented pattern is invariant.

A shortest word has distinct names because repeated pairs cancel. Write $r$ for its length, necessarily at least two. On these $r$ names count the difference $D(v)$ in multiplicity of the split represented by $v$ or $-v$, counting a split once. By orthogonality only the full product survives, so

$$
D(v)=\lambda\prod_{i=1}^r v_i,\qquad
0\ne\lambda\in\mathbb Z,\qquad K\ge|\lambda|2^{r-2}.
$$

The last inequality counts the positive splits. On the uniform experiment the absolute gap in bits per instance is

$$
\frac{|\lambda|}{2r}\left|\sum_{j=0}^r(-1)^j{r\choose j}\min(j,r-j)\right|
=\frac{|\lambda|}{r}{r-2\choose r/2-1}\ge\frac12 .
$$

To evaluate the sum, reflect about $r/2$, use $j{r\choose j}=r{r-1\choose j-1}$, and telescope with Pascal's rule, counting the middle once. The central coefficient is at least $r/2$ by induction. Hence an equal-weight test is optimal in order and separates even with errors strictly below a quarter bit on each reading.

<!-- page -->

## 3. Computing the shortest word

Start with the all-ones vector, tagged by the empty word. At each length form all products of the current basis vectors with each single row. Keep a maximal independent subset, tagging each retained vector with its word. At even lengths test every retained vector against $b$ and return the first nonzero pairing. If $b=0$ report equivalence at the outset.

**Theorem 1.** This computes a minimum-order distinguishing experiment in polynomial bit complexity. It also minimizes total batch length among finite witnesses.

**Proof.** Multiplication by a fixed row is linear. Induction shows that the retained basis spans the products of all words of the current length, repetitions allowed. A functional vanishes on this basis precisely when it vanishes on the whole span. Section 2 guarantees a witness by length $m$ whenever one exists. Its computed word has no repetitions. Every experiment on $r$ distinct names needs at least $r$ instances. The uniform one uses exactly $r$.

At most $ms$ candidate vectors of length $s$ arise per step. Selecting independent columns by rational elimination is polynomial in these dimensions. In particular, the minors of any selected sign matrix have absolute value at most $s^{s/2}$, so exact elimination by minors has polynomial bit lengths. The width bound in §2 actually stops the search by $2+2\lfloor\log_4 K\rfloor$.

### What is being exploited?

The price itself is nonlinear, but equivalence on every small restriction is detected by a linear functional of sign products. This is the reachable-space argument for weighted automata [1] applied after the reduction to moments. A basis need only preserve existence of a nonzero pairing. It has no obligation to preserve the largest absolute pairing, much less the best price gap over all proportions.

*Notes.* Sections 1–2 recall the model and the parity argument of *What interactions reveal*, §§1–1.2. The algorithm receives both tables. It does not have to discover a basis through measurements.

<!-- page -->

## 4. Encoding a clique in an optimal mixture

For a graph on $n\ge2$ vertices let $\omega$ denote the largest clique size. Put $a_{ij}=1$ on edges and $-n^2$ on nonedges, always for $i<j$. Set $A=\sum a_{ij}$, $W=\sum |a_{ij}|$. On the probability simplex define

$$
F(w)=\sum_{i<j}a_{ij}\min(w_i,w_j).
$$

**Lemma.** The maximum of $2F$ is $\omega-1$. The maximizing vectors are exactly the uniform distributions on maximum cliques.

**Proof.** For $S_t=\{i:w_i\ge t\}$ integrate for $0<t\le1$. The integral of $|S_t|$ equals one. The integral of the sum of pair weights inside $S_t$ equals $F$. A set with a nonedge has negative total pair weight. In a clique of size $s$ the weight is $s(s-1)/2$. Thus twice the weight is at most $(\omega-1)|S_t|$, with equality for nonempty levels only on maximum cliques. Nested sets of the same size agree. A uniform maximum clique attains equality.

### Encoding zeros in a sign table

Give vertex $i$ two names, $i+$ and $i-$. For their probabilities write

$$
w_i=p_{i+}+p_{i-},\quad d_i=p_{i+}-p_{i-},\quad D=\sum_i d_i .
$$

To force equal proportions within each pair use the penalty

$$
P=|D|+\sum_i|D-2d_i|,\qquad
2\|d\|_1\le nP,\quad P\le n+1 .
$$

Each absolute value uses only coefficients $+1,-1$ on the names. The first bound follows from $2|d_i|\le|D|+|D-2d_i|$. Vanishing of $P$ is equivalent to balance of every pair.

<!-- page -->

## 4.1. A whole bit per clique vertex

Define the absolute values of the following sign forms,

$$
L_i=\left|w_i+\sum_{\ell\ne i}d_\ell\right|,
\qquad L_{ij}=\left|w_i-w_j+\sum_{\ell\ne i,j}d_\ell\right|.
$$

The constant one is also the absolute value of a sign form. Put

$$
\begin{aligned}
G&=\sum_{i<j}a_{ij}(L_i+L_j-L_{ij}-1),\\
H&=M(n+1-P)+G,\qquad M=4n(W+1).
\end{aligned}
$$

Each expression $G,H$ has coefficient sum zero when expanded in absolute values. For $H$, place twice the positive multiplicities in table $U$ and twice the absolute negative multiplicities in table $V$. This gives equal widths $K=O(n^6)$, and $H=C_U-C_V$ by §1.

At balance $G=2F(w)-A$. Changing to balance with $w$ fixed moves each $L$ by at most $\|d\|_1$, so the gain in $G$ from imbalance is bounded by $3nWP/2$. The penalty strictly dominates. Also $|G|\le2W$, hence $H\ge-2W$, while at balance $H>2W$. This proves the exact formula

$$
\boxed{\max_p|C_U(p)-C_V(p)|=M(n+1)-A+\omega-1.}
$$

### The support constraint

Requiring order at most $2k$ and threshold $M(n+1)-A+k-1$ decides whether a $k$-clique exists. A clique supplies a uniform test on its twins, and the unrestricted optimum already gives necessity. Thus an algorithm of time $f(r)$ times a polynomial in input size at order limit $r$ would give such an algorithm for clique parameterized by $k$. The same reduction works for equal-weight tests alone.

<!-- page -->

## 5. Exact and approximate optimization

**Theorem 2.** The rational threshold decision problem for the maximum absolute gap is NP-complete, with or without a supplied support limit. Computing the value to additive error $1/3$ bit per instance is NP-hard.

The reduction uses the classical clique problem [2]. For membership in NP, fix the support, the sign of the gap, and the signs inside the absolute values in both tables. The resulting feasible region is a bounded rational polytope. If nonempty it has a vertex whose coordinates have polynomial bit lengths by the determinant formula. Threshold comparisons can be checked exactly. Rounding the value in §4.1 proves the additive claim.

### Two tractable regimes

For one direction $C_U-C_V$, enumerate the $2^K$ orientations of the positive terms. For each, maximize the oriented linear sum minus the absolute values in $V$. Use a variable above both signs of each negative term inside the absolute value, subtracting that variable in the objective. This is a linear program. A second pass exchanges the tables. The support limit is absent here. If one table has only constant columns, the gap is one-sided and a single linear program suffices.

For arbitrary width, sample $l$ names independently from an optimal mixture and take empirical frequencies $\widehat p$. Each sign mean has expected absolute error at most $1/\sqrt l$ by variance. The expected error of the signed difference is at most $K/\sqrt l$. Thus some sample achieves absolute gap within $\epsilon K$ at $l=\lceil\epsilon^{-2}\rceil$. Enumerate all such samples, retaining any required support limit, since sampling cannot enlarge support.

This gives an additive polynomial time approximation scheme per block. A fully polynomial scheme would decide clique in polynomial time by setting $\epsilon=1/(3K)$.

*Notes.* [1] Kiefer, Notes on Equivalence and Minimization of Weighted Automata. [2] Karp, Reducibility Among Combinatorial Problems, 1972.

<!-- page -->

## 6. A worked instance and two limits

Take a triangle on vertices $1,2,3$ and a fourth vertex adjacent only to $3$. Here $A=4-32=-28$, $W=36$, $M=592$. Use both names of each chosen vertex equally. The offset $M(n+1)-A$ is $2988$.

| Chosen vertices | Order | Signed price gap |
|---|---:|---:|
| One vertex | 2 | 2988 |
| An edge | 4 | 2989 |
| A nonedge | 4 | 2972 |
| The triangle | 6 | 2990 |
| All four | 8 | 2974 |

The first witness is trivial. To extract the extra two bits one must select the right set. This example also explains a limitation of the reduction. Most of the gap comes from enforcing balance. It says little about achieving a constant fraction of the optimum. The width grows polynomially, so one bit per instance can be a small fraction of a bit per block.

### Where the two algorithms leave room

**Relative accuracy.** Can one approximate the largest gap by a fixed multiplicative factor in polynomial time? The sampling proof controls absolute error. Tiny differences between large tables can fall below that scale. A hardness construction for relative error would have to control the offset.

**Width versus accuracy.** For additive error $\epsilon$ per block, can the running time be reduced to $f(1/\epsilon)$ times a fixed polynomial in $m,K$? The parameterized reduction in §4.1 charges for order, and its required accuracy depends on the entire graph size. These two parameterizations remain distinct.

*Notes.* The accompanying program computes the basis directly, compares it with exhaustive search, constructs literal signed columns for the reduction, and checks small graphs by independent enumeration. These finite checks supplement the general proofs.
