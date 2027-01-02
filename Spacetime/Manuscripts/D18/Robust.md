# Small fourth-moment excess forces many slow modes

**D18 mathematical appendix.** The following argument is on paper. The original D18 Lean modules treat separate finite inequalities. The proof uses the fourth-moment identity from ReturnHome XXI and needs neither a sixth-moment test nor a lower bound on the girth.

## The quantitative claim

Let $G$ be a finite simple undirected 6-regular graph on $n$ vertices. Each edge has one of three labels, the same at both ends. The numbers of edges of each label at a vertex are free. Let $M_i$ be the symmetric adjacency matrices of the three edge sets, and let $T_i$ be fixed Hermitian involutions on a common finite-dimensional space with $T_iT_j=-T_jT_i$ for $i\ne j$. Define

$$
K=\sum_{i=1}^3 M_i\otimes T_i,\qquad
\varepsilon=\frac1n(\operatorname{Tr}_G\otimes\tau_T)(K^4)-42,
$$

where $\tau_T$ is normalized trace and the graph trace is unnormalized. Write $L=6I-\sum_iM_i$ for the ordinary graph Laplacian and let

$$
V_3(r)=1+6r+12\binom r2+8\binom r3
$$

for integer $r\ge0$. This polynomial counts an $\ell^1$ ball in the integer cubic lattice. It will enter through an upper bound on ordered paths. No lattice is assumed.

Then $\varepsilon\ge0$. For every positive multiple $R$ of six with $\varepsilon V_3(2R)\le 1/2$,

$$
\frac1n\#\{\lambda(L)\le4524/R^2\}\ \ge\ \frac1{2V_3(2R)}
$$

with multiplicities. If $G$ is connected and $n\ge 4V_3(2R)$, the fraction of **positive** modes below or at the same threshold is at least $1/(4V_3(2R))$. In particular the second eigenvalue obeys

$$
\lambda_2(L)\le C\,\max\{\varepsilon,1/n\}^{2/3}
$$

with a numerical constant independent of the graph. The constants below prioritize transparency. The exponent is an upper-bound result with no optimality claim.

## 1. Count the bad vertices

Set $d_i(v)=\sum_u M_i(v,u)$ and $S=\sum_i M_i^2$. The operators $I,T_1T_2,T_1T_3,T_2T_3$ are orthonormal for the normalized Hilbert–Schmidt inner product. Every cross trace vanishes by cancellation of common factors and cyclicity. Expanding $K^2$ therefore gives

$$
n(\varepsilon+42)
=\|S\|_F^2+\sum_{i<j}\|[M_i,M_j]\|_F^2.
$$

The diagonal of $S$ is six. Its off-diagonal entries are nonnegative integers with sum $\sum_{v,i} d_i(v)(d_i(v)-1)$, counted by the intermediate vertex of each two-step path. As $\sum_i d_i(v)=6$, exactly

$$
n\varepsilon
=\sum_{v,i}(d_i(v)-2)^2
+\sum_{x\ne y} S_{xy}(S_{xy}-1)
+\sum_{i<j}\|[M_i,M_j]\|_F^2.
$$

Call a vertex bad if some $d_i(v)\ne2$ or if its row in any commutator is nonzero. Write $B$ for this set. By integrality $|B|\le n\varepsilon$. The middle term can be dropped in this inference. The proof allows collisions of straight paths.

## 2. Count vertices near a defect by reversing a sorted path

Write $B_r(x)$ for the closed graph ball and $B^{+r}$ for the closed $r$-neighborhood of $B$. The key estimate is

$$
|B^{+r}|\le V_3(r)|B|.
$$

Take a shortest path from $x$ to a nearest bad vertex $y$ at distance $m\ge1$. One may interchange the labels of consecutive steps of different labels and keep the same segment endpoints. Indeed, the start of that segment is at distance at most $m-2$ from $x$. At such a vertex the two matrix products have equal rows, so existence of one intermediate vertex gives existence for the opposite order. Each new path remains shortest, hence has no immediate reversal. Every vertex before $y$ remains good even after arbitrarily many interchanges. This only uses the distance of $x$ from the entire bad set.

For a fixed $y$, group possible shortest paths by the subset $J$ of labels used and the positive length assigned to each of their blocks after sorting. Write $j=|J|$. Choose the order so the **reverse** path from $y$ starts with a label in $J$ minimizing $d_i(y)$. Break ties and order the remaining blocks by a fixed convention. The starting edge has at most $\min_{i\in J}d_i(y)$ choices. Each later block has at most two choices of starting edge because all its starting vertices are good. Inside each block the previous edge rules out one of the two choices. Hence the number of possible reverse paths per length tuple is at most $2^{j-1}\min_{i\in J}d_i(y)$. Moreover

$$
\sum_{|J|=j}\min_{i\in J}d_i(y)
\le \frac1j\binom{2}{j-1}\sum_i d_i(y)
=2\binom3j.
$$

There are $\binom rj$ tuples of positive lengths with sum at most $r$. Summing the resulting bound and counting $y$ itself proves the estimate. A generic bounded-degree neighborhood count would have cost an exponential in $r$.

If $B_r(x)$ contains no bad vertex, sorting from $x$ directly gives $|B_r(x)|\le V_3(r)$. Every block then has at most two initial choices, including the first one.

## 3. Local doubling by nonbacktracking steps

For any positive integer $t$, if $B_{6t}(x)$ is clean, meaning disjoint from $B$, then

$$
|B_{6t}(x)|\le377\,|B_{3t}(x)|.
$$

Define the polynomial matrices $N_i(\ell)=2\mathcal T_\ell(M_i/2)$ using the Chebyshev polynomials of the first kind. They obey

$$
N_i(0)=2I,\quad N_i(1)=M_i,\quad
N_i(\ell+1)=M_i N_i(\ell)-N_i(\ell-1),
$$

and

$$
N_i(a)N_i(b)=N_i(a+b)+N_i(|a-b|).
$$

The product identity follows from the cosine addition identity on real arguments, hence as a polynomial identity. At a clean vertex and for lengths staying within the clean ball these rows count the two nonbacktracking walks in that label, with multiplicity if the endpoints coincide. For length two the recurrence removes the two immediate reversals. For lengths $\ell+1\ge3$, prepend a step to a nonbacktracking walk of length $\ell$. The walks reversing immediately at the join correspond bijectively to nonbacktracking walks of length $\ell-1$ starting at the original vertex, because the first step of this shorter walk fixes the unique other edge used in the reversal.

Two local facts control products starting at $x$ of total polynomial degree at most $6t$.

1. Their successive nonbacktracking blocks have nonnegative counts. A prefix of degree $p$ reaches only vertices at distance at most $p$ from $x$, leaving a clean neighborhood for the remaining degree.
2. Blocks of different labels may be interchanged in the row at $x$. Expand into monomials. Every adjacent matrix interchange, even after other interchanges, uses a prefix of length at most $6t-2$. Its support is on vertices with the required zero commutator row.

For $z\in B_{6t}(x)$ sort a shortest path into three blocks with lengths $a_1,a_2,a_3$, allowing zero lengths. This gives a positive entry at $z$ in the row at $x$ of the product of $N_i(a_i)$. For each $i$ write $a_i=q_it+r_i$ with $0\le r_i<t$. Replacing a block by $N_i(r_i)N_i(q_it)$ preserves positivity at $z$ by the product identity. The extra summand has nonnegative entries on all reachable rows and no higher degree. Move the three residual blocks first. Their total length is below $3t$, so their endpoint lies in $B_{3t}(x)$.

From each such endpoint the number of possible final vertices over all coarse tuples is at most

$$
\sum_{q_1+q_2+q_3\le6}2^{|\{i:q_i>0\}|}
=V_3(6)=377,
$$

where each $q_i$ is a nonnegative integer. Only tuples with prefix and coarse degrees totaling at most $6t$ need be counted. A zero block has one possible endpoint. The positive blocks each have at most two. This proves the bound even when cycles or identifications make the clean ball much smaller than the lattice ball.

## 4. Pack disjoint test functions

Under the stated condition on $R$, Step 2 leaves at least $n/2$ possible centers clean through radius $2R$. Choose a maximal subset with pairwise distances greater than $2R$. Their radius-$2R$ balls cover the candidate centers and each ball contains at most $V_3(2R)$ vertices. Hence the number $k$ selected is at least $n/(2V_3(2R))$.

At each selected center take $f_x(v)=(R-\operatorname{dist}(x,v))_+$, set to zero off its component. Then

$$
\|f_x\|^2\ge (R^2/4)|B_{R/2}(x)|,\qquad
\langle f_x,L f_x\rangle\le3|B_R(x)|.
$$

For the second inequality every edge with nonzero difference has both ends in the radius-$R$ ball. Each difference has magnitude at most one and the internal edges number at most three times the ball size. Step 3 bounds the quotient by $12\cdot377/R^2=4524/R^2$.

The functions have disjoint supports with no edge joining two different supports. Their linear span has the same quotient bound. The min–max principle gives the spectral count. For a connected graph only one counted mode can be zero. Subtracting it gives the positive count when $n\ge4V_3(2R)$.

Finally $V_3(r)\le7r^3$ for integer $r\ge1$. Put $\eta=\max\{\varepsilon,1/n\}$ and $U=(224\eta)^{-1/3}$. For $U\ge6$ the largest multiple $R$ of six at most $U$ satisfies $R\ge U/2$ and $V_3(2R)\le 1/(4\eta)$. The gap estimate follows with $C=4\cdot4524\cdot224^{2/3}$. For $U<6$ this same bound follows from $\lambda_2\le12$.

## Which expansion does this rule out?

A family of increasing size with fourth-moment excess tending to zero cannot have an ordinary graph Laplacian gap bounded below. The normalized gap on this regular graph is $\lambda_2/6$. Conversely, a fixed lower gap $g>0$ forces $\varepsilon\ge (g/C)^{3/2}$ once $1/n<(g/C)^{3/2}$. The normalized fourth-moment excess is the one computed with the exact common Clifford operators. Small experimental error in that scalar can be added to its observed value for an upper confidence bound. There is also a deterministic perturbation estimate when an ideal reference family is specified.

For a perturbed Hermitian hopping matrix $K'$ on the same support and internal dimension $d$, let $M=\max\{\|K\|_{\rm op},\|K'\|_{\rm op}\}$. Telescoping the fourth powers and applying the normalized Hilbert–Schmidt Cauchy–Schwarz inequality to each trace gives

$$
|\kappa_4(K')-\kappa_4(K)|\le4 M^3 \frac{\|K'-K\|_F}{\sqrt{nd}}.
$$

If each oriented edge block differs from its ideal one in operator norm by at most $\rho$, the last quotient is at most $\sqrt6\rho$ by the sum of block squares, and $M\le6(1+\rho)$ by the row and column norm sums. This gives an explicit allowance to add to the measured excess. It presupposes closeness to a consistent set of ideal labels and Clifford operators.

The upper gap obstruction also passes to a support obtained by replacing every edge by a bounded gadget connecting just its endpoints with bounded conductances and no additional inter-gadget contacts. Extend a centered graph eigenfunction to each gadget by the value at one endpoint. The energy increases by at most a uniform factor. Re-centering on the enlarged support leaves squared norm at least the original one, because on the old vertices the original function already had zero mean. The argument addresses gaps of the **ordinary support** Laplacian. The coherent spectrum of $K$, a propagation front, three-dimensional lower growth, emergence of labels and a continuum manifold each require further analysis.

## A count for the coherent hopping matrix itself

There is an additional consequence for the hub operator. Let $d$ denote the dimension of its internal factor and set $Q=12I-K^2$. This matrix may be indefinite on defective graphs. We control the strictly positive spectrum after allowing for all null and negative modes. If the graph is connected, under the same radius condition,

$$
\frac1{nd}\#\{0<\lambda(Q)\le18096/R^2\}
\ \ge\ \frac1{2V_3(2R)}-27(\varepsilon+1/n).
$$

The lower bound is useful when the two radii $R$ and $(\varepsilon+1/n)^{-1/3}$ are sufficiently separated. It counts squared energies of $K$ just below 12.

**Upper Rayleigh bound.** On the span of the $k$ clean tents tensored with the whole internal space, the commutator terms in $K^2$ have zero quadratic form because every occupied row is good. The graph part of the remaining form obeys

$$
12I-\sum_i M_i^2=4L-\sum_i(2I-M_i)^2\ \preceq\ 4L .
$$

Hence at least $kd$ eigenvalues of $Q$ lie below or at $18096/R^2$, allowing nonpositive ones at this stage.

**Remove exceptional modes.** Add any one vertex to $B$ to form a nonempty set $B'$ with $|B'|\le1+n\varepsilon$. This makes the argument uniform when there are no actual defects. Let $E$ contain $B'$ and every $x$ for which some shortest path to a nearest member of $B'$ uses pairwise distinct labels. For each label subset there is only one length tuple to count. All shortest paths under consideration can be sorted as in Step 2. Thus

$$
|E|\le(1+6+12+8)|B'|=27|B'|.
$$

In particular $E$ includes every neighbor of $B'$. Let a vector-valued field $f$ vanish on $E$. For $v\notin B'$ let $u_i(v),w_i(v)$ be its two label-$i$ neighbors. Then

$$
\langle f,Q f\rangle
=\sum_i\sum_{v\notin B'} \|f(u_i(v))-f(w_i(v))\|^2.
$$

Indeed the commutator rows again drop out, and $M_i f$ vanishes on $B'$. Every vertex supporting a nonzero field value has two neighbors in each label, both outside $B'$. Expanding the squares by the parallelogram identity therefore gives $4\|f\|^2-\|M_i f\|^2$ for each label.

If the sum is zero, prove $f=0$ by induction on distance to $B'$. The conclusion holds on $E$. For any remaining vertex a shortest path to a nearest member of $B'$ has a repeated label. Sort that path to place two copies of the repeated label first. Its first intermediate vertex is good and its second vertex is two steps closer to $B'$. The vanishing square at that intermediate vertex equates the field values at the start and the second vertex. The induction applies because a shortest path to a nearest member decreases the distance at every step.

So $Q$ is positive definite on a subspace of codimension $d|E|$. The full nonpositive spectral subspace has dimension at most $d|E|$. Subtract this from the first min–max count to obtain the claimed fraction. No identification of the actual zero modes is necessary.
