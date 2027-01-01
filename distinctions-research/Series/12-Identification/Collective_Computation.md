<!-- part CAUSAL NETWORKS   /   IDENTIFICATION -->

# Identifying collective exchange costs

**A network can lose exactly one of its optimal coalitions. Even an experiment of unlimited size can detect only a tightly constrained set of such losses. A vertex clique covering number gives the exact number of experiments needed to identify the missing coalition.**

Suppose $2n$ named sites participate in a private network with hidden relays. We construct a family indexed by the simplicial complexes on $n$ labels. Each face is a set of exchanges that can realize every possible pairwise saving simultaneously. Any rule for which sets qualify is realizable, provided taking subsets preserves qualification and each singleton qualifies.

When all sets of size at most $k$ qualify except possibly one $k$-set, identifying the exception leads to the Johnson graph $J(n,k)$. With $n=2k$ and $k$ a power of two, the exact count of scalar experiments is the Catalan number $\binom{2k}{k}/(k+1)$. We also give a proof of Jørgensen's conjecture about the greedy code underlying one such design. The same count survives even at directed depth eleven with four sites per label (§7).

### The experiment

The private graph is finite, directed and acyclic. Each bit of two independent lists $A,B$ starts at a named site. In topological order vertices send private bits on outgoing edges and post public bits visible to later vertices and two passive readers. Slots are fixed in advance. Each reader knows a different list and must recover the other on every input. Nonlinear encoding is allowed.

With $N=|A|+|B|$, the response $W_m$ is the minimum private cost at public budget $N-m$. A query chooses the input counts and one feasible $m$, or requests the largest feasible $m$ and its price. Order bounds both list lengths. We distinguish order from the number of queries throughout.

<!-- page -->

## 1. The exchange formula

Pair $m$ distinct bits of $A$ with $m$ distinct bits of $B$. For each pair route the two bits to a common vertex, allowing empty paths. Write $f_e^A,f_e^B$ for edge loads by type. For private bit prices $c_e\ge0$,

$$
W_m=\min\sum_e c_e\max(f_e^A,f_e^B).
$$

Here is the proof from *How many exchanges reveal a network?* in brief. Given a protocol using $q_e$ private slots on edge $e$, take the graph followed by a reversed copy, both with capacities $q_e$. Join each vertex to its copy with capacity $N+1$. Give each $A$ bit a unit arc from a source to its origin and each $B$ bit a unit arc from its copied origin to a sink.

In a minimum cut, color vertices red if their first occurrence is on the source side and blue if their copy is on the sink side. Colors are disjoint since the cut costs at most $N$. Let $M$ count red $A$ and blue $B$ bits and $Q$ count outgoing slots leaving either color. Cut capacity is $N-M+Q$.

Fix all other inputs. Conditional on a public transcript and these $Q$ messages, compatible assignments form a rectangle. In vertex order, unfixed influences stay inside their color, hence each prescribed message constrains at most one list. Exact decoding makes the rectangle a singleton if nonempty. Thus $M\le N-m+Q$. Integral maximum flow supplies $m$ pairs, each crossing between copies once, with the required load bounds.

### Achieving the maximum load price

On each edge assign paths of each type injectively to slots, sharing across types. Pair paths end at one shared public slot per meeting pair. Unmatched bits post directly. Each slot carries a binary linear form chosen at its sender.

<!-- page -->

## 1.1. From two bases to a triangular grid

Keep one current form per bit, initially itself. Each slot replaces the current forms of the paths it serves. For each type the current forms restricted to its coordinates must remain a basis. The local span contains the previous form for each path served, so bad choices for each basis form a proper subspace. Two proper subspaces cannot cover a vector space. In the incomparable case add one vector from each outside the other. Thus a choice always exists. At completion the public forms let each reader subtract its side information and solve.

### A network for any simplicial complex

Let $F$ be a family of subsets of $[n]$ closed under subsets and containing the singletons, with $n\ge3$. Use sites $x_i,y_i$ and one separate triangular grid per maximal face of $F$, adapting §3.3 of *How many exchanges reveal a network?*

Cell $(i,i)$ is a sink $z_i$. Each cell $(i,j)$ with $i<j$ has one unit-price link. Its exit has free arcs to the entrances of $(i,j-1)$ and $(i+1,j)$, using the sink itself on the diagonal. In a grid for face $T$, only $i\in T$ receive free entrances from $x_i$ to $(i,n)$ and from $y_i$ to $(1,i)$. All cells remain present.

Add a separate free meeting sink for each pair of distinct $x$ sites, each pair of distinct $y$ sites and each $x_i,y_j$ with $i<j$. Bits at the same site meet there. For $i>j$, $x_i,y_j$ cannot meet because rows only increase and columns only decrease. For $x_i,y_i$ the only possible meeting is $z_i$ in a grid admitting $i$. Both paths are forced straight, along row $i$ and column $i$.

Thus feasibility is independent of $F$. The only costly pairs are these diagonal pairs.

<!-- page -->

## 2. An exact reduction for every workload

Among optimal solutions choose one with fewest diagonals. All diagonal pairs have the same orientation. Otherwise an $A$ at $x_i$ paired with a $B$ at $y_i$ and an $A$ at $y_j$ paired with a $B$ at $x_j$ can be rematched within the two site classes for free. Removing paths never raises the cost. Route every other feasible pair for free.

Let $a_i$ count remaining diagonal pairs at label $i$. For counts $u_i$ assigned to one grid its cost is

$$
\sum_{i<j}\max(u_i,u_j)=\sum_{\ell\ge1}g(\{i:u_i\ge\ell\}),
\qquad g(S)=(n-1)|S|-\binom{|S|}{2}.
$$

Each level pays once for every link incident to a label in that level. Each nonempty level is a face. Conversely any list of faces with incidence counts $a_i$ can be routed, one face at a time, each in a grid containing it. Combining loads can only lower the summed price.

**Layer formula.** For every feasible matching with at most one diagonal orientation, assign the price

$$
C_F(a)=\min\left\{\sum_{S} b_S g(S):\ \sum_S b_S\mathbf1_S=a,\quad b_S\in\mathbb Z_{\ge0}\right\},
$$

where $S$ runs through nonempty faces and $\mathbf1_S$ is its incidence vector. The two constructions prove equality with $W_m$ after minimization.

**Forcing the counts.** Put $a_i$ bits of $A$ at $x_i$ and $a_i$ bits of $B$ at $y_i$, requiring $m=\sum_i a_i$. Every matched index satisfies $i\le j$. Equality of index sums forces $i=j$ throughout. Call this the diagonal query for $a$. It returns $C_F(a)$ exactly.

<!-- page -->

## 3. A finite formula for the largest discrepancy

Write $W^F(Q)$ for a query price and $p_G(S)=C_G(\mathbf1_S)$. The latter partitions $S$ into faces of $G$. Splitting a set into two nonempty parts loses the product of their sizes in savings. Consequently $p_G(S)\ge g(S)$ with equality exactly on faces.

**Theorem.** Among experiments of order at most $b\ge1$ the largest directed gap per pair is

$$
\max_{Q:\,m>0}\frac{W^G(Q)-W^F(Q)}m
=\max_{\substack{S\in F\\1\le|S|\le b}}
\frac{p_G(S)-g(S)}{|S|}.
$$

Take an optimal matching and face list for $F$. Replace each face by its best partition in $G$, retaining the free pairs. The right side is nonnegative, and the total sizes replaced are at most $m$. This proves the upper bound. A diagonal query attains each candidate. The same formula works if the bound is only on $m$, leaving unmatched inputs unrestricted.

Taking both directions gives the maximum absolute difference. Even unrestricted experiments need at most $n$ pairs to attain it. For distinct complexes the first distinguishing order is the size of a smallest set in their symmetric difference.

### When the relay descriptions are known

Given the two lists of maximal faces, deciding whether order $b$ suffices to separate is NP-complete. A differing set certifies the answer. For hardness take $F$ to contain every set and let $G$ be generated by complements of edges of a graph. A nonface of $G$ is exactly a vertex cover. First append two disjoint isolated edges and increase the requested cover size by two. This ensures all singletons qualify. The networks have polynomial size in these descriptions.

*Notes.* For vertex cover and three-dimensional matching see Karp, Reducibility Among Combinatorial Problems.

<!-- page -->

## 3.1. Which information survives repetition?

Pricing one query can itself be hard. On $n=3h$ labels let $F$ consist of given triples, their subsets and all singletons. For one diagonal pair per label the saving from the baseline $(n-1)n$ is at most $n$, since $\binom s2\le s$ for $s\le3$. Equality requires a partition into given triples. Applying this to three-dimensional matching proves NP-completeness of attaining this threshold, even with the pairs forced.

### Repeated experiments

Replace the integers $b_S$ in §2 by nonnegative reals to obtain $\bar C_F$. Then

$$
\lim_{t\to\infty}C_F(ta)/t=\bar C_F(a).
$$

The relaxation gives a lower bound. Clear denominators of a rational optimum, repeat that batch and handle a bounded remainder separately. For example, let the maximal faces be the five edges of a pentagon. One diagonal pair per label saves two from baseline. Two copies save five by using every edge once. This attains the fractional bound of half a saving per pair.

Repetition preserves face membership. For $a=\mathbf1_S$ any positive layer lies inside $S$. If $S$ is a nonface with $s$ elements, each layer of size $u$ saves at most $u(s-2)/2$. Overall savings are at most $s(s-2)/2$, strictly below $\binom s2$.

In fact the unrestricted discrepancy formula persists for limiting prices with $p_G$ replaced by $\bar C_G(\mathbf1_S)$. Limits for all feasible queries exist by subadditivity under repetition. Apply §3's replacement argument to an optimal list for the repeated query, using fractional partitions. Clear denominators by repeating that entire list and matching further. Diagonal tests attain the resulting bounds as before.

<!-- page -->

## 4. The information in one scalar price

Fix $2\le k<n$. Let $F_0$ consist of all sets of size at most $k$. The oracle represents $F_0$ or $F_H=F_0\setminus\{H\}$ for one unknown $k$-set $H$. For a query $Q$ let $D(Q)$ contain precisely those $H$ for which the response changes from the baseline $F_0$.

**Theorem.** The possible sets $D(Q)$ are exactly the cliques of the Johnson graph $J(n,k)$. Its vertices are the $k$-sets, and two distinct sets are adjacent when they share $k-1$ elements.

Choose any optimal baseline matching and layer list. Every $H\in D(Q)$ must appear in that list. Otherwise the same solution works after deletion. Suppose $H,H'$ both occur and each contains at least two elements outside the other. Exchange one such element from each. The new sets have the same sizes and preserve incidence counts. Neither is $H$ or $H'$. Repeat with disjoint pairs of occurrences until one original set disappears. Optimality persists, so the two cannot both belong to $D(Q)$.

### The two shapes of a clique

Every nonempty clique lies in a **star**, all $k$-sets containing some fixed $(k-1)$-set, or a **top**, all $k$-sets in some fixed $(k+1)$-set. Indeed take two members with intersection $I$ and union $U$. A common neighbor either contains $I$ or lies in $U$. A member satisfying only the first and one satisfying only the second intersect in $k-2$ elements. Singletons are immediate.

Thus any query detects at most $J=\max(n-k+1,k+1)$ deletions, no matter how many bits it uses. We next realize every subclique and compute its whole vector of price changes.

<!-- page -->

## 4.1. One answer can name the missing face

Take any nonempty clique $H_1,\ldots,H_r$ and positive integer weights $t_i$. Put $R=\sum_i t_i$. Use the diagonal query for $a=\sum_i t_i\mathbf1_{H_i}$ with $kR$ pairs. Its baseline solution uses $R$ full layers of size $k$. Relative to this ideal, a layer of size $s$ contributes excess $s(k-s)/2$. Deleting an unlisted face changes nothing.

**Response formula.** Deleting $H_i$ raises the price by

$$
h(t_i)=\tfrac12\big((k-1)q+u(k-u)\big),
\qquad kt_i=(k-1)q+u,\quad 0\le u<k-1.
$$

After deletion there are at most $R-t_i$ full layers. In a star, every full layer must use a label outside the common core other than the extra label of $H_i$. There are only $R-t_i$ such occurrences. In a top, every full layer must contain the unique label of the top outside $H_i$, with the same bound.

If $R-T$ full layers remain, the smaller layers carry $kT$ incidences. Concavity minimizes their total excess by packing sizes $k-1$ and at most one remainder. Indeed transferring one incidence from a smaller to a larger unfilled size decreases the sum. Ignoring label constraints thus gives lower bound $h(T)$. Direct subtraction gives

$$
h(t+1)-h(t)=k-1-(t\bmod(k-1))\ge1.
$$

Since $T\ge t_i$, the claimed bound follows. Attain it by keeping the other layers and writing $t_i$ consecutive copies of the same ordered list of labels in $H_i$. Cut this string into chunks of length $k-1$ and a remainder. Every chunk has distinct labels. This proves the formula, hence §4's converse. An empty query detects nothing.

<!-- page -->

## 5. Exact identification complexity

Let $\theta(n,k)$ be the fewest cliques covering all vertices of $J(n,k)$. Cliques may overlap. The object being covered is the vertex set.

**Theorem.** With exact prices, the minimum worst-case number of deterministic queries is $\theta(n,k)$ for detecting whether a deletion occurred, and also for identifying it. Adaptive and fixed designs give the same optimum.

Follow the adaptive transcript for $F_0$. Each possible deletion must change at least one response on this transcript, or the same answers lead to a wrong decision. Section 4 gives the lower bound. For the upper bound choose a minimum cover. In each clique take $t_i=i$. The positive changes in §4.1 are distinct, so one changed answer identifies the deletion. No query uses more than $kJ(J+1)/2$ pairs.

For detection alone, unit weights give change $k-1$ for any hit. A cover can be trimmed to a partition. Its total workload is then $k\binom nk$ pairs, optimal since every detectable face consumes at least $k$ incidences of a baseline solution. This detection procedure also works against arbitrary nonempty collections of deleted $k$-sets by monotonicity.

### Randomization and the size parameter

For error at most $\delta<1/2$ and at most $L$ queries on every run,

$$
L\ge (1-2\delta)\binom nk/J.
$$

Couple runs on $F_0$ and $F_H$ by identical randomness. With probability at least $1-2\delta$ both are correct, forcing a query along the baseline run that detects $H$. Sum over $H$. Conversely sample uniformly permuted maximum cliques independently. Each covers a fixed $H$ with probability $J/\binom nk$, giving matching order for fixed positive error.

For central $k$ the lower bound is exponential in named sites. The explicit construction also uses exponentially many hidden grids. This distinction matters for any complexity claim in terms of graph size.

<!-- page -->

## 5.1. The sharp effect of measurement error

Suppose the order is bounded by $b$ and each observed price has arbitrary error at most $\varepsilon m$ for $\varepsilon\ge0$. Define $d$ as the largest positive integer satisfying

$$
d\le J,\qquad kd\le b,\qquad 2\varepsilon kd<k-1.
$$

Take $d=0$ if none exists. **The deterministic detection cost equals the minimum number of cliques of size at most $d$ covering the vertex set.** It is infinite for $d=0$. This includes adaptive designs.

To prove it, let $\Delta_H$ be the increase for a fixed query. In one optimal baseline list with $b_H$ copies of $H$, split each such copy into a singleton and the remaining $k-1$ labels. This gives

$$
\Delta_H\le(k-1)b_H,\qquad \sum_H\Delta_H\le(k-1)m/k.
$$

On the baseline transcript always return the true price plus $\varepsilon m$. These replies remain possible for every $H$ until some query has $\Delta_H>2\varepsilon m$. In one query those exceeding this threshold form a clique by §4. Its size is at most $d$ by the sum bound and by $k$ incidences per hit. Conversely unit weights on any such clique give disjoint baseline and hit intervals.

### Resolving a positive answer

Adaptive identification costs at most $\lceil\log_2 d\rceil$ additional queries when $d>0$, by halving a detected clique. For a single experiment identifying among $r$ candidates and baseline, ordered gaps must each exceed $2\varepsilon m$. The sum bound forces $\varepsilon r(r+1)<(k-1)/k$. Conversely weights $t_i=(k-1)i$ yield equally spaced changes $k(k-1)/2$ with $m=k(k-1)r(r+1)/2$. Thus $\varepsilon r(r+1)<1/2$ suffices on a clique given this workload.

<!-- page -->

## 6. A Catalan design from a greedy code

Take $n=2k=2^p$ with $p\ge2$. Label positions $0,\ldots,2k-1$. Let $C_k=\binom{2k}{k}/(k+1)$. Scan $(k-1)$-sets in lexicographic order of their increasing lists. Keep a set unless a previously kept set differs by one replacement.

**Theorem.** The resulting family has $C_k/2$ members and any two intersect. This proves Conjecture 4.15 as stated in the cited version of Jørgensen's paper. We prove the claim for a wider family of codes as well.

In Welter's game a move lowers one label to a vacant smaller label. Earlier neighbors in the scan are exactly these moves. By induction, the kept sets are the losing positions, those with no move to another losing position. Welter's theorem identifies them as the zero class of

$$
w(S)=\bigoplus_{x\in S} x\ \oplus
\bigoplus_{\{x,y\}\subset S}\left(2^{1+\nu_2(x-y)}-1\right).
$$

Here $\oplus$ denotes bitwise exclusive or and $\nu_2$ counts factors of two. The formula gives the Sprague–Grundy value. Restricting the board above the largest label does not affect downward moves.

All $2k$ classes have equal size. Translate every label by exclusive or with any $p$-bit word $a$. The lowest differing bit of two labels stays fixed, hence so do all pair terms. Since $k-1$ is odd, $w$ changes by exclusive or with $a$. Each class therefore has size $\binom{2k}{k-1}/(2k)=C_k/2$.

*Notes.* See Jørgensen, On the clique covering numbers of Johnson graphs and Irie, A base-p Sprague-Grundy type theorem, Theorem 2.8 for the conjecture and Welter's formula respectively.

<!-- page -->

## 6.1. Why disjoint sets have different colors

In fact the proof works if we independently retain or drop the entire pair correction at each bit. At bit $d$ the correction is the parity of the number of pairs congruent modulo $2^d$. Each such choice still has balanced classes. Replacing one label by another changes the color at their lowest differing bit, because the corrections there agree.

Suppose $S,T$ are disjoint $(k-1)$-sets. Exactly two labels $x,y$ are left out. Put $d=\nu_2(x-y)$. The exclusive or of all labels is zero, so the uncorrected colors of $S,T$ differ at bit $d$.

In every residue class modulo $2^d$ let $a,b$ count labels from $S,T$. Their sum is even since the class originally had even size and $x,y$ lie in the same class. Thus

$$
\binom a2+\binom b2\equiv (a+b)/2+a\pmod 2.
$$

Summing gives $(k-1)+(k-1)$ modulo two. The two corrections agree, and the color difference survives. This proves the intersection assertion, including the greedy case.

### Building the optimal tests

For one color take every star centered at a member and every top on the complement of a member. Stars are pairwise disjoint by the replacement property, and so are tops. A star and top cannot intersect since the centers intersect. These $C_k$ cliques each have $k+1$ vertices, exhausting the graph and achieving the size lower bound. Section 5 turns the partition into an optimal identification design.

*Notes.* Chan, A Catalan Clique Partition of Middle Johnson Graphs at Powers of Two already gives the clique count. The proof here addresses the greedy lexicode itself. The companion script checks the greedy scan through $k=8$ and the partition from every correction mask there. No priority claim is intended.

<!-- page -->

## 7. The same query complexity at depth eleven

Does the identification lower bound require long paths? We reproduce the exact clique characterization with at most eleven edges on any directed path and at most three paid traversals per forced pair.

Take $n$ base vertices $v_i$ in a path, each with a pendant leaf $u_i$. Give base edges weight $k+1$ and pendant edges weight one. Use these $2n$ vertices as labels with $4n$ sites. Denote the base set by $V$. The baseline complex allows all sets with at most $k$ leaves. For hidden $H$, delete only the full set $V\cup\{u_i:i\in H\}$. Keep all its proper subsets.

### A sparse grid

Bipartition the tree, order the left side first and within each side group by index modulo three. Retain a paid link only for each tree edge, priced at its weight. Connect each row and column as before, skipping absent cells and going directly to its terminal when empty. Restrict entrance by face and add the same free meetings. The grid argument still holds by strict coordinate monotonicity on changing rows or columns.

The neighbors of any tree vertex have distinct residue classes. A move between successive paid links thus strictly increases row class or strictly decreases column class, with the other fixed. At most five paid links and six free connectors occur along any path.

For a layer $S$ the cost is the total weight of edges touching $S$. Equivalently, charge weighted degrees and subtract internal edge weights. Section 2 goes through with this new $g$. Each full deleted candidate has the same price, all edges being incident to the base. The swapping proof of §4 therefore still forces detectable deletions into one Johnson clique. A missing layer can be split off at one leaf for a unit increase.

<!-- page -->

## 7.1. Accounting for broken paths

For a clique with weights $t_i$ as in §4.1, take the diagonal query summing the indicated full layers. Each base has multiplicity $R$, and the total leaf count is $kR$. Baseline layers share every base edge $R$ times and every pendant edge as often as its leaf occurs. Those are individual upper bounds. After deleting candidate $H_i$, the price increases by exactly $t_i$.

Indeed splitting one leaf off each affected layer suffices. For the converse take any alternative layer list. Let $L$ be the number of lost base sharings, summed over base edges, and $E$ the lost pendant sharings. The price increase is $(k+1)L+E$.

Over all layers, the number of connected runs of base vertices is $R+L$, by counting vertices minus internal path edges. Thus at most $R+L$ layers touch the base. At least $R-L$ layers contain the whole base. Start with the $R$ layers containing $v_1$ and discard a layer at its first missing successor. Each discard consumes a lost sharing.

Among whole-base layers at most $R-t_i$ contain $k$ leaves by the same star or top count as in §4.1. So at least $t_i-L$ places for leaves go unused in base-containing layers. Leaves in other layers lose their pendant sharing. Hence

$$
kR\le k(R+L)-(t_i-L)+E.
$$

This proves the exact increase. The identification count is again $\theta(n,k)$, now with weights $t_i=i$ giving consecutive replies. The noisy detection theorem holds with the two budget conditions replaced by $(n+k)d\le b$ and $2\varepsilon(n+k)d<1$, since each affected layer consumes $n+k$ pairs and costs one to split.

### Unit prices and the cost of separation

Set every paid price to one. The increase now lies between $t_i/(k+1)$ and $t_i$ by the same counting inequality and leaf splitting. With unit weights the increase is exactly one by integrality, so the noisy detection law survives. With $t_i=(k+2)^{i-1}$ the intervals are disjoint, preserving the exact identification count at the cost of large workloads.

*Notes.* Can polynomial workloads achieve the same count with unit prices at this depth? Can polynomially many relays force exponentially many scalar experiments?
