<!-- part UNIPRIOR INDEX CODING    /    SIX READERS -->

# Six readers need groups of nine

**For every weighted directed graph on six readers, the exact asymptotic broadcast saving equals the value of a fractional packing of directed cycles and one nine-edge graph.** This proves two sharp thresholds. Grouping at most nine tasks at a time suffices. Eight can lose a quarter of the optimal saving. And six readers are the first number for which cycles alone can be suboptimal.

An elementary job $ij$ is a bit privately held by reader $j$ and wanted by reader $i$. Distinct jobs have independent inputs. Parallel jobs give edge multiplicities. One sender knows everything and writes a common fixed-length message. Readers can pool all their private bits and must answer every request exactly. We allow nonlinear codes. Saving is the number of jobs minus the public bit length.

### Main consequences

Write $\gamma$ for limiting saving per unit scale, $\nu$ for fractional directed cycle packing, and $\tau$ for minimum total backward capacity over all orders. Then

$$
\boxed{\nu\le\gamma\le\tfrac43\nu,\qquad
\tfrac56\tau\le\gamma\le\tau .}
$$

Both constants are attained. The rate is piecewise linear with rational coefficients. In particular a non-semialgebraic cost curve built from elementary jobs requires **at least seven readers**, raising the earlier lower bound of six. The known 30-reader construction still gives the upper bound.

The proof uses a reproducible finite enumeration. It isolates 18 exceptional directions in one ordering region. A pair of submodularity certificates explains why the order bound overestimates saving there. All remaining directions use only cycles and the nine-edge code.

*Notes.* This is a computer-assisted mathematical proof. The finite certificate uses exact integer arithmetic and Python's standard library. No integer programming solver or floating-point tolerance is used.

<!-- page -->

## 1. Two graphs decide the constants

Write $ij$ for the directed edge $i\to j$. Vertices are numbered from zero. Relabelings are allowed in every packing.

<!-- figure motifs -->

*Figure 1. The three highlighted arcs of B meet every directed cycle in at least two arcs. The five highlighted arcs of H each occur twice in the half-cycle construction.*

$$
\begin{aligned}
B&=\{01,02,13,24,32,35,41,45,50\},\\
H&=\{01,02,03,14,15,24,35,40,43,50,52\}.
\end{aligned}
$$

For capacities $c\ge0$ let $P(c)$ be the maximum of

$$
\sum_C z_C+2\sum_{B'}z_{B'}
\quad\text{subject to}\quad
\sum_{T\ni e}z_T\le c_e,\quad z_T\ge0 ,
$$

with one variable per simple directed cycle $C$ of length at least two and per copy $B'$ of $B$. Each column consumes one unit per listed edge. The objective counts bits saved. Our main theorem is $\gamma(c)=P(c)$.

*Notes.* These arrows describe functional dependencies at a fixed public message. Information is held at the head of an arrow. The two graphs in this figure are capacities, not physical communication routes.

<!-- page -->

## 1.1. Binary codes for the packing

At a fixed message each reader's outgoing words must be functions of its incoming words on the set of successful inputs. If such a set is a binary linear subspace of dimension $s$ on $N$ bits, broadcasting its coset index costs $N-s$ bits. Every translate preserves the functional dependencies. A directed cycle permits the one-dimensional subspace with all entries equal.

On $B$, choose free binary values $a,b$ and use this assignment.

| Arcs | Common value |
|---|---|
| $13,32,35$ | $a$ |
| $24,41,45$ | $b$ |
| $50,01,02$ | $a+b$ |

Each outgoing word follows from incoming ones. For example vertex 1 has $a+b$ and $b$, giving $a$. Thus two bits can be saved. The three cycles with vertex lists $(0,1,3,5)$, $(0,2,4,5)$ and $(1,3,2,4)$ pack with weights $1/2$. Each cycle uses at least two members of $\{13,24,50\}$, since from the head of any one it takes another such edge to return to its tail. So $\nu(B)=3/2$. The order $(3,4,5,0,1,2)$ has only two backward arcs.

### The eleven-edge example

On $H$ take weight $1/2$ on each of

$$
(0,1,4),\quad(0,1,5),\quad(0,2,4),\quad
(0,3,5),\quad(2,4,3,5).
$$

No edge is used more than twice. The reverse graph uses the reversed cycles. The minimum backward count is three in either direction, by checking all orders or rounding the packing bound up to an integer and using $(0,1,2,4,3,5)$ for $H$. Section 2 shows that no protocol saves more than $5/2$ per copy asymptotically.

<!-- page -->

## 2. Two entropy certificates

For rates $c$ take counts $\lfloor nc_e\rfloor$ and divide optimal saving by $n$. The lower limit is at least $P(c)$ by rounding down $n$ times each packing weight and coding disjoint groups. Conversely at any fixed public message put the uniform law on its fiber. Its entropy is the logarithm of its size. Any upper bound $L$ on this entropy bounds saving by $L$ since some fiber has size at least two raised to the saving.

For every order, the backward edges determine all words by visiting vertices in order. This gives the usual upper bound $\tau$. We need two further types of bounds. Define

$$
F=\{02,03,12,13,14,15,43,52\}.
$$

Choose $Z=F$ or its reversal, with arbitrary simultaneous relabeling. Give weight zero to $Z$, one to the reversed edges $Z^{-1}$ and half to every other arc. Denote the weight vector by $y_Z$.

**Lemma.** Saving is at most $y_Z\cdot c$ at scale one with integer counts $c$. In particular $y_F(H)=5/2$.

**Proof.** Charge the reversed edges in full by conditioning on their values. Index the remaining half-weight edges, in order from zero, by

$$
01,\ 04,\ 05,\ 10,\ 23,\ 24,\ 32,\ 35,\ 40,\ 42,\ 45,\ 50,\ 53,\ 54 .
$$

For a set of indices $S$, let $\overline S$ include every half-weight edge obtained by starting with $S$ and the conditioned edges, then adding all outgoing edges whenever all incoming edges of a vertex are known. Iterate until stable. If all half-weight edges are known, the free edges follow by acyclicity of $Z$.

On the next page two partitions certify the entropy bound. They apply to the two orientations separately. No general reversal invariance of nonlinear coding is needed.

<!-- page -->

## 2.1. One use of submodularity

Use integer masks, so index $i$ has value $2^i$. The full mask is $16383$. The sets $A,B_0,C$ in each row partition the half-weight edges. The last two columns record closures.

| Free arcs | $A$ | $B_0$ | $C$ | $X=\overline A$ | $Y=\overline{B_0}$ |
|---|---:|---:|---:|---:|---:|
| $F$ | 1157 | 15176 | 50 | 15501 | 15183 |
| $F^{-1}$ | 1732 | 14387 | 264 | 16116 | 16371 |

For example, in the first row $A$ consists of $01,05,35,45$. With the conditioned arcs, vertex 1 can supply its outputs from $01$. Vertex 5 can then supply its outputs. The resulting half-weight edges give the listed $X$. Applying the same rule verifies, for both rows,

$$
\overline{X\cup Y}=\overline{C\cup(X\cap Y)}=\text{full set}.
$$

Write $h$ for conditional entropy given the full-price edges, and $T$ for the conditional entropy of the entire input. The sum of the fourteen individual conditional entropies is at least

$$
\begin{aligned}
h(A)+h(B_0)+h(C)
&=h(X)+h(Y)+h(C)\\
&\ge T+h(X\cap Y)+h(C)\\
&\ge 2T .
\end{aligned}
$$

Each individual entropy is bounded by its edge width. Adding the conditioned edges back at full price proves the lemma.

### A candidate price formula

Let $L(c)$ be the minimum of all backward sums and all $y_Z\cdot c$. Thus $P(c)\le\liminf\gamma_n(c)\le\limsup\gamma_n(c)\le L(c)$, where $\gamma_n$ denotes scaled saving. We prove $P=L$ by decomposing one ordering region. This will also prove existence of the limit.

<!-- page -->

## 3. Ninety-three directions in one order

Relabel vertices so that the identity order minimizes backward capacity. Write $b(c)=\sum_{i>j} c_{ij}$. Work in the cone of nonnegative capacities satisfying the following inequality for every permutation $\pi$ of the six positions,

$$
\sum_{i<j:\ \pi(i)>\pi(j)} (c_{ij}-c_{ji})\ge0 .
$$

This compares the new backward sum with $b$. Slice the cone at total capacity one. Each vertex of the slice corresponds to an extreme ray. We report the primitive integer vector along each ray.

### Finite enumeration lemma

The vertices, described by their unnormalized rays, have the following types. All nonzero entries are one.

| Type | Multiplicity | $b$ | Saving achieved |
|---|---:|---:|---:|
| Single forward arc | 15 | 0 | 0 |
| Cycle, lengths 2 to 6 | 15, 20, 15, 6, 1 | 1 | 1 |
| Copy of $B$ | 3 | 2 | 2 |
| Copy of $H$ or its reverse | 18 | 3 | $5/2$ |

At each of the eighteen exceptional vertices $v$ in the last row there is exactly one score $y_v$ with $y_v(v)<b(v)$. Here we evaluate on the primitive vector. The difference is $-1/2$. The same score agrees with $b$ at **every neighboring vertex** and strictly exceeds it at every other exceptional vertex. It is at least $b$ everywhere else on the vertex list.

All other scores are at least $b$ on all vertices. Here “other” excludes the eighteen selected scores. The verification in §4 uses all 720 relabeled and reversed scores. The exceptional vertices have respectively 31, 32 and 33 neighbors, occurring four, eight and six times.

<!-- page -->

## 3.1. Cutting off the exceptional vertices

For each exceptional vertex $v$, intersect the slice with the half-space $y_v\ge b$. Only $v$ violates this inequality. Every edge from $v$ ends exactly on the cutting plane. Thus the cut removes $v$ and creates no new vertices. Indeed a new vertex would have to lie strictly inside a crossing edge. An interior point of a higher-dimensional face would leave a line segment in the plane.

The opposite half $y_v\le b$ also has no new vertices. It is the convex hull of $v$ and old vertices on the plane. Every such plane vertex is ordinary, meaning that it is outside the exceptional class. On these vertices the packing recipes attain $b=y_v$. At $v$ the half cycles attain $y_v$. Taking the same convex combination of the packings proves $P\ge y_v$ on this entire half.

### The part left after all cuts

Perform the eighteen removals successively. Every remaining exceptional vertex lies strictly inside each retained half-space already imposed. Its local edge directions therefore persist unchanged. Its former neighbors are all ordinary, hence remain feasible, so its incident edges still end at those neighbors. By induction the final polytope has only ordinary vertices. On their hull $P\ge b$ by mixing their explicit packings.

Every point of the original slice is either in the final polytope or in one of the opposite halves just analyzed. In both cases we have $P\ge L$. By homogeneity and §2.1,

$$
\boxed{\gamma(c)=P(c)=\min\{\tau(c),\min_Z y_Z\cdot c\}.}
$$

The ratio to $\tau$ is at least $5/6$ by mixing the original 93 recipes before any cuts. On the other hand replacing each copy of $B$ in an optimal packing by its three half cycles retains at least $3/4$ of the saving. The examples of §1.1 attain equality in the respective bounds.

<!-- page -->

## 4. How to verify the enumeration

The included program starts with the 30 coordinate rays of the nonnegative orthant. It represents a permutation by the set of unordered pairs inverted. Process the nonempty inversion sets by size, then lexicographically. If a set is a disjoint union of an earlier retained set and another nonempty inversion set, its inequality follows by addition and induction. This leaves 165 inequalities.

### Exact clipping

Store the positive slacks of each ray as a bit set, including its positive coordinates. Thus common tight inequalities are the complement of the union of two bit sets. Two distinct vertices are adjacent exactly when no third vertex satisfies all their common tight inequalities. Those equalities describe the smallest face containing them. A face with only two vertices is their edge.

For each next functional $f$, keep all rays with $f\ge0$. For adjacent $u,v$ with $f(u)<0<f(v)$, append

$$
f(v)u-f(u)v
$$

divided by the greatest common divisor of its coordinates. Its positive slacks in the old system are the union of the two bit sets. The new constraint is tight. The slice argument in §3.1 proves this is exhaustive. At least 28 common equalities are needed for an edge in the slice, giving an optional early rejection. The cone stays full-dimensional since taking all forward capacities larger than all reverse capacities satisfies every nontrivial comparison strictly.

Finally recompute incidences using all 720 orders, classify the supports by direct permutation, and evaluate twice the difference from $b$ for all scores. Check the exceptional adjacency assertion on this complete system. The same program checks the dependency closures in §2.1 by propagating actual directed edges and verifies the two packing recipes.

*Notes.* Run readers8.py in the archive. The finite calculation establishes the enumeration lemma. The entropy, clipping and mixing arguments explain why that lemma is enough.

<!-- page -->

## 5. A sharp observer capacity threshold

Suppose all readers share a partition into groups of at most $w$ elementary jobs. When decoding a group, they can consult only their private bits in it, along with the entire public message. The sender may mix groups. Let $\gamma_w$ denote asymptotic saving.

**Corollary.** For at most six readers,

$$
\gamma_w=\gamma\quad(w\ge9),\qquad
\gamma_w=\nu\quad(6\le w\le8).
$$

For the first assertion the optimal packing itself uses groups of at most nine, and singleton leftovers. For the second, cycles fit. Conversely, at a fixed public message the set of successful inputs projects in each group to a set satisfying the local dependencies. Its size is at most the product of the projected sizes. Apply the unrestricted entropy bound separately in each group. With fewer than nine jobs its support cannot contain $B$, so the formula gives at most the fractional cycle value there. Adding feasible cycle packings gives a feasible global packing. This proves the second assertion, even with unrestricted public encoding.

### Finite and asymptotic statements

With integral counts $c$, a rational optimal packing can be cleared of denominators. Thus for some finite repetition count $l$, exactly $l\gamma(c)$ bits are saved on $lc$. For the graph $H$, two copies suffice and one cannot attain the half-integral rate. For $B$, the ninth job makes one extra half bit of asymptotic saving possible. Padding smaller graphs with isolated vertices leaves all arguments valid.

In particular, every affine line of elementary capacities on six or fewer readers has a piecewise linear price. The minimum reader count for the nonalgebraic behavior of *Small networks and the entropy cone* now lies in $[7,30]$. At seven readers the first test is whether new extreme directions admit bounded-size codes and matching entropy inequalities.

*Notes.* Background on the index coding model and the role of circuits appears in Uniprior Index Coding. Each elementary job here has one owner and one requester. Reader count is the number of ownership classes. No priority claim is intended.
