<!-- part CAUSAL NETWORKS   /   OBSERVER CAPACITY -->

# How many exchanges reveal a network?

**Two pairs of bits suffice to determine every exchange cost on a directed tree. On a general directed acyclic graph, no fixed number suffices. Even perfect measurement of all small exchanges can miss nearly half the cost.**

A private network is a finite directed acyclic graph with nonnegative prices $c_e$ per bit. Some vertices are named input sites. An experiment puts two lists of independent bits $A,B$ at those sites in any multiplicities. Each bit starts at one site. One passive reader knows all of $A$ and wants $B$, the other knows $B$ and wants $A$.

Vertices act in a fixed topological order. They can send private bits on outgoing edges and post public bits seen by later vertices and both readers. Data determine message contents. The slots, senders and recipients are fixed in advance. We allow arbitrary nonlinear functions and require exact answers on every input.

### What the observer measures

Given $N=|A|+|B|$, let $W_m$ be the minimum private cost using at most $N-m$ public bits. Thus $m$ measures the saving relative to posting each bit. The usual experiment reports the largest feasible $m$ and the cost there. An order-$k$ observer can run every such experiment with at most $k$ bits in each list. Internal relay vertices may be hidden.

The first step is an exact characterization of $W_m$ by a flow problem. Even though one physical bit can serve two routes, a binary linear code always suffices. The second step reconstructs the relevant geometry on a tree. We then construct networks with any prescribed first distinguishing order above one. Section 4 shows that even bounded path lengths can leave a permanent relative error.

*Notes.* This addresses the timed network question in §14 of *What interactions reveal*. The graph encodes time through the allowed directions of communication. The energy cost of computation at vertices is outside the model.

<!-- page -->

## 1. Two flows sharing a private link

Select $m$ disjoint pairs, each with one bit of each list. For each pair choose directed paths from its two origins to any common vertex. A path may have length zero. Write $f_e^A,f_e^B$ for path counts by type.

**Exchange theorem.** With infeasibility priced at infinity,

$$
\boxed{W_m=\min\sum_e c_e\max(f_e^A,f_e^B).}
$$

The minimum runs over the choices just described. A maximizing number of pairs is simply a maximum matching on the relation of having a common reachable vertex. Charging the sum instead of the maximum corresponds to independent transport of the two lists. Thus independent transport costs at most twice the optimum.

### A converse at fixed edge capacities

Take any protocol using $q_e$ private bits on each edge $e$ and $P$ public bits. Make two copies of the graph. The first has arcs in the original direction and the second has them reversed, each with capacity $q_e$. Join every vertex in the first copy to its counterpart in the second by an arc of capacity $N+1$. Give each $A$ bit a unit arc from a source to its origin in the first graph. Give each $B$ bit a unit arc from its origin in the second graph to a sink.

Take a minimum cut. Its capacity is at most $N$ so no joining arc crosses it. Color a vertex red when its first copy is on the source side and blue when its second copy is on the sink side. No vertex has both colors. The cut charges one for each $A$ bit outside red and each $B$ bit outside blue. It also charges $q_e$ for every original edge leaving red or leaving blue. Write $Q$ for this last charge and $M$ for the number of $A$ bits in red plus $B$ bits in blue. The cut costs $N-M+Q$.

<!-- page -->

## 1.1. Why nonlinear feedback cannot do better

Fix all inputs except the $M$ just counted. Now fix a possible public transcript and all messages on edges leaving red or leaving blue.

In topological order, the remaining local calculations at red vertices depend only on the free $A$ bits, those at blue vertices only on the free $B$ bits. At uncolored vertices every calculation is fixed. Indeed an unfixed private influence cannot leave its color. Each invocation of public feedback uses the fixed history. Testing that each vertex actually emits its prescribed messages therefore imposes separate constraints on the two free lists.

The compatible assignments form a Cartesian product. Each factor has at most one member, since varying only one list leaves the other reader's side information and public transcript unchanged. Thus $P+Q\ge M$. The minimum cut has capacity at least $N-P$, so integral maximum flow supplies the required pairs and paths. Each unit crosses between copies once. Reverse its portion in the second graph to obtain the $B$ path. On each original edge each type uses at most $q_e$ slots.

### How to use both capacities at once

Given a choice of paths, make $\max(f_e^A,f_e^B)$ slots on edge $e$. Assign the paths of each type injectively to those slots, independently between types. At each meeting create a public slot shared by that pair. At the origin of each unmatched bit create a public slot for it alone.

Regard each slot as transmitting a binary linear form on all inputs. For each type separately, keep one current form per bit. Initially each is its own bit. A path advances by replacing its current form with the output of its next slot, ending at its public slot. Process vertices in order. Our invariant is that the forms of each type, restricted to the coordinates of that type, remain a basis.

<!-- page -->

## 1.2. The two-receiver coding argument

At a slot the vertex can form the span of its local bits and incoming private forms. For each path served, the span contains that path's current form. Within this space the choices spoiling the corresponding basis form a proper subspace, since the current form itself works.

Two proper subspaces cannot cover even a binary vector space. If neither contains the other, add one vector from each outside the other. The sum is outside both. Thus the slot can advance both paths simultaneously. At the end, public posts restricted to either list span that entire list. Each reader subtracts its known part and solves. This costs $N-m$ public bits and proves the exchange theorem. No public feedback was needed for the code.

### The geometry of repetition

For fixed graph and sites introduce one nonnegative variable for each possible pair of paths to a meeting, indexed by their source sites rather than individual bits. Bound their use at each source by its input count for that type. Require total usage $m$. Bound each type's edge totals by a common variable $q_e$ and minimize $\sum_e c_e q_e$.

Integral variables give the exact theorem. Real variables give the limiting private cost per copy when all counts and $m$ are multiplied by a common integer. Indeed a rational optimal vertex exists for integer data, taking $q_e\le m$. Clearing denominators gives an optimal integral batch. Repeating it and handling a bounded remainder separately gives convergence. Feasibility at unit scale follows from bipartite matching integrality.

Thus the limiting cost is piecewise linear on its feasible cone by linear programming duality. With rational prices the excess of the finite cost over the scaled limit is eventually periodic. Adding an optimal batch makes this nonnegative excess nonincreasing on each residue class. Its values lie on a fixed rational grid.

*Notes.* The basis proof adapts the multicast construction of Jaggi et al., Polynomial Time Algorithms for Multicast Network Code Construction. The two-copy cut accounts for the distributed inputs and free public history in this model.

<!-- page -->

## 2. Reconstructing an outward tree

Suppose every edge of the private tree points away from a root. The root and branch points need not be available for inputs. A one-pair experiment at sites $u,v$ saves one public bit exactly when one site is an ancestor of the other. If so, it costs the path length $d(u,v)$ between them. This follows from §1 since one can stop at the lower site.

**Tree theorem.** All costs $W_m$ are determined by the one-pair experiments and at most one further two-pair experiment per incomparable pair of sites. Order two is necessary in general.

### Choosing a reference site

Form the undirected graph of comparable named sites. Work within each connected component. The site of least tree depth in edges in a component is an ancestor of every site there. Indeed a walk through comparable sites cannot leave its subtree without encountering a higher ancestor. No cost is shared across components, since the paths between matched sites stop at the lower endpoint and the component subtrees are disjoint.

If every site in a component is comparable with every other, the sites lie on a chain. Its positions are recovered as distances from a diameter endpoint. Reversing the chain preserves all costs, because it interchanges the two path types on every traversed segment.

Otherwise call sites comparable to every site in their component universal. Every universal site lies above every nonuniversal one. An ancestor of a universal site is itself universal. Fix a nonuniversal $x$. Select a universal $h$ maximizing $d(h,x)$. It is highest up to ties of zero length. Put $H(v)=d(h,v)$ for every site. These are precisely the heights in cost units from the highest named site. Ties do not require contracting any branch.

<!-- page -->

## 2.1. A four-bit experiment measures a branch

For incomparable $u,v$ in the same component put one bit of each type at $h$, one $A$ bit at $u$ and one $B$ bit at $v$. Saving two forces the crossed matching, since $u,v$ cannot meet. The exchange theorem charges the union of the two paths. Their common segment carries one path of each type. If the observed private bill is $U_h(u,v)$, the height of their last common ancestor is

$$
L(u,v)=H(u)+H(v)-U_h(u,v).
$$

For comparable sites use $L(u,v)=\min(H(u),H(v))$. Include $L(v,v)=H(v)$.

### Computing an arbitrary bill

Fix a matching of comparable sites. At almost every level $s$ above height zero, keep just paths whose endpoint heights straddle $s$. Each path carries the type of its higher site, meaning the one closer to the root. Group the paths by their lower sites $v$, placing two together when $L(v,w)>s$. These are exactly the groups traversing the same edge at that level.

For each group count both types and take the larger count. Sum over groups and integrate over $s$. Each edge contributes its length times its larger count, exactly the cost in §1. Minimize over matchings of size $m$. Zero-length segments never contribute, and exact comparability data still restrict which pairs can meet.

### Why single pairs fail

Take named sites $h,u,v$ with $u,v$ below $h$ on distinct branches. In one tree they split at $h$ with lengths one each. In the other they share a unit link then split along free edges. All one-pair experiments agree. The four-bit bill is two in the first tree and one in the second. Positive lengths also work, by splitting halfway instead.

*Notes.* The observer recovers every exchange cost without identifying all relay vertices. In particular distinct placements of zero-length segments can produce the same responses.

<!-- page -->

## 2.2. Stability under measurement error

Suppose two outward trees give the same comparabilities. Assume their one-pair prices differ by at most $\epsilon$ wherever finite, as do their four-bit prices in §2.1 using the references chosen in the first tree. Then at every feasible saving $m$,

$$
|W_m^{(1)}-W_m^{(2)}|\le10m\epsilon.
$$

In a component with branching, the height of the first tree's reference $h$ in the second tree is at most $2\epsilon$. Indeed its distance to $x$ is within $2\epsilon$ of the maximum. The heights of nonuniversal sites therefore differ by at most $3\epsilon$. For universal sites, subtract their distance to $x$ from the maximum to get a bound of $2\epsilon$. In the formula for $L$ with incomparable sites in tree two, use distances from $h$ and add back its height once. This gives discrepancy at most $5\epsilon$ in every $L$.

For a chain, orient the second chain so the first reference lies nearer its top. It is within $2\epsilon$ of that end, by comparing diameters and the distance to the other original endpoint. Absolute distances from the reference differ by at most $\epsilon$, hence heights differ by at most $3\epsilon$.

### Comparing the integrals

Put $\delta=5\epsilon$. Compare a fixed matching in tree two at level $s$ with tree one at level $s+\delta$. For a path active in tree two, its higher site in tree two still has first height below $s+\delta$. The other site's first height may also fall below $s+\delta$, but only for a set of active levels of length at most $2\delta$ per path.

For all surviving paths the direction agrees. Each first-tree group lies within a second-tree group since $L_1>s+\delta$ implies $L_2>s$. Merging groups cannot increase the sum of maxima. Integrating and paying one for each lost path at the affected levels gives the stated one-sided estimate. The height bounds are symmetric, so exchange the trees and minimize over matchings.

<!-- page -->

## 3. A hierarchy on acyclic graphs

Fix $k\ge1$ and $L\ge k$. Two networks will agree on all experiments of order $k$, even at every public budget. On one workload of $m=L+1$ pairs their minimum private bills at the public minimum will be

$$
L\quad\text{and}\quad 2L-k+1 .
$$

Thus taking $L=k$ separates every two consecutive orders. Taking $L$ large makes the ratio approach two for any fixed order.

### Construction

The named sites are $r,t$ and $p_i,q_i$ for $1\le i\le L$. All are sources. Make a directed chain of $L$ unit-price edges $u_i\to v_i$ on $2L$ distinct hidden vertices. Connect them by free edges $v_i\to u_{i+1}$. The orientation prevents a path entering at $u_{i+1}$ from reaching $v_i$.

Create distinct hidden terminals $z_1,\ldots,z_L$ and $z_*$. Add the following links.

| From | To | Price |
|---|---|---|
| $p_i$ | $u_i$ | 0 |
| $v_i,q_i$ | $z_i$ | 0 |
| $v_L,t$ | $z_*$ | 0 |
| $r$ | $z_*$ | $D=L-k+1$ |
| $r$ | $u_1$ | 0, only in the cheaper graph |

For each unordered pair of distinct sites in the following list make a separate terminal vertex reached by a free edge from each of those two sites.

| First site | Second site |
|---|---|
| $r$ | All $p_i,q_i$ |
| $p_i$ | Every other $p_j$ |
| $p_i$ | $q_j$ for $j>i$ |
| $p_i$ | $t$ |

Every terminal has no outgoing links.

*Notes.* There is no compulsory reporting by a fixed site. Any meeting vertex can post publicly. The observer can inject data only at the named sites. The graph is fixed before testing.

<!-- page -->

## 3.1. Why every small workload agrees

The two graphs have identical feasible site pairs. Off the diagonal of equal sites, all pairs with a common reachable vertex have a free meeting except $r,t$ and $p_i,q_i$. Indeed $q_i$ reaches only its own terminals, so it can meet $p_j$ exactly for $j\le i$. Distinct $q$ sites cannot meet one another or $t$. The list of free meetings handles all other feasible cases.

In any optimal path choice, replace every pair with a free meeting by that meeting. This cannot increase a load on any positive-price edge. A pair $p_i,q_i$ then uses exactly chain edge $i$. A pair $r,t$ uses the direct link or, when allowed, every edge of the chain.

If at most $k$ pairs are selected and any use the long route, at most $k-1$ chain edges carry a short pair. At least $D$ edges therefore carry only long paths. Let $a,b$ count the two types of long paths. Moving them all onto the direct link adds at most $D\max(a,b)$ to the cost and removes at least that much from the chain. This proves equality of the optimal costs on both networks. It works for repeated sites, either orientation of every bit, and any public budget.

### The first separating experiment

Place $A$ bits at $r$ and every $q_i$. Place $B$ bits at $t$ and every $p_i$. A complete matching exists. In any such matching $t$ needs $r$. Then $q_1$ needs $p_1$, and induction forces $q_i$ to take $p_i$.

Each chain edge must therefore carry a $B$ path. With the free entrance a single long $A$ path shares every such edge, giving total $L$. Without it the direct path costs $D$ in addition to $L$. Both conclusions are exact against arbitrary nonlinear protocols by §1.

*Notes.* Keeping terminals separate from the named input sites is essential here. Allowing private outputs of a meeting to enter another terminal could unintentionally create new feasible pairs.

<!-- page -->

## 3.2. A sharp bound on the ambiguity

Let two arbitrary graphs agree on all order-$k$ experiments at their respective minimum public budgets. Fix a workload whose largest feasible matching has $m\ge k$, $m>1$. This number agrees between graphs by their one-pair data. Put $m=ak+r$ with $0\le r<k$, and

$$
\rho=\frac{ak(k-1)+r(r-1)}{m(m-1)}.
$$

If the two private optima are $W,W'$, then

$$
W'\le(2-\rho)W,\qquad W\le(2-\rho)W'.
$$

### What a group of experiments preserves

Choose optimal meeting paths in the first graph. Discard the unmatched inputs for now. Randomly partition the $m$ matched pairs by a uniform permutation into $a$ groups of size $k$ and one possible remainder. Within each group the chosen matching is complete. Its minimum public budget therefore equals its number of pairs, and both networks have identical optimal private costs for this experiment.

On each edge assign opposite types to shared slots as in §1. Each shared slot survives within a group with probability at least $\rho$, the probability that two distinct pairs land together. Paths from the same pair always stay together. Separating a shared slot charges for it twice at worst. Thus the expected sum of the group bills using the specified paths is at most $(2-\rho)W$. Some partition attains this upper bound or better. Run the optimal group codes on the second graph and post unmatched inputs singly. Reversing the comparison finishes the proof.

When $k$ divides $m$, the factor is $2-(k-1)/(m-1)$ and the construction in §3 with $L=m-1$ attains it for $k<m$. Equality at $k=m$ is automatic. For nondivisible sizes the chain falls short by $r(k-r)/(m(m-1))$. The next construction removes this gap.

*Notes.* Section 4 treats bounded numbers of paid traversals. The tree and graph results assume fixed named input sites and no access to unlisted relays.

<!-- page -->

## 3.3. Sharpness for every workload size

Here is a different network that realizes $2-\rho$ even when $k$ does not divide $m$. Use source sites $x_i,y_i$ for $1\le i\le m$. A triangular grid has a terminal $z_i$ at each diagonal position $(i,i)$ and a unit-price link with its own two endpoints at each $(i,j)$ for $i<j$.

From the head of each link run free connectors to the entrances at $(i,j-1)$ and $(i+1,j)$, using the terminal itself on the diagonal. Let $x_i$ enter at $(i,m)$ and $y_i$ at $(1,i)$ for free. Rows can only increase and columns can only decrease.

### Two networks

The first uses the full grid. The second uses disjoint copies for every $k$-subset of the indices, keeping all grid links but allowing entrance only from the selected $x_i,y_i$ in that copy. In both networks give every two distinct $x$ sites, every two distinct $y$ sites and every $x_i,y_j$ with $i<j$ a separate free meeting terminal. No $x_i,y_j$ with $i>j$ can meet by coordinate monotonicity.

For $x_i,y_i$ the only possible meeting in a grid is $z_i$. Both paths are forced, one straight across row $i$ and one down column $i$. Every other feasible pair can use a free meeting. At most $k$ pairs therefore see exactly the same costs. Embed their diagonal paths in one copy, or project all copies onto one grid, which can only decrease sums of maxima.

### The full experiment

Give one $A$ to each $x_i$ and one $B$ to each $y_i$. The triangular incidence forces the diagonal matching. Its $m(m-1)$ paid traversals come in shared pairs, so the full grid costs $\binom m2$. In the second network each index chooses one copy and a shared slot is saved precisely for two indices choosing the same copy. Each group has size at most $k$.

The saving is maximized by filling $a$ groups to size $k$ and one to size $r$. Moving one index from a smaller to a larger unfilled group increases the sum of binomial coefficients. Such groups fit in distinct copies by extending any remainder to a $k$-subset. The ratio is exactly $2-\rho$.

<!-- page -->

## 3.4. A five-pair example

For $m=5$ the full experiment uses the grid below. Assign an $A$ bit to each $x_i$ and a $B$ bit to each $y_i$. Every cell $ij$ above the diagonal is a single paid link shared by the two paths through it. Each path entering the cell must cross that link before continuing.

<!-- figure grid -->

*Figure 1.* The grid of §3.3 with $m=5$. Free terminals for the other meetings are omitted. The path from $x_2$ to $z_2$ and the path from $y_4$ to $z_4$ both use link 24.

### How the discrepancy depends on order

The full grid costs ten. A collection of copies restricted to $k$ indices each gives the same answers through order $k$. Its minimum cost on the five-pair experiment is shown below.

| Order $k$ | Best grouping | Shared slots | Private cost | Ratio |
|---|---|---:|---:|---:|
| 1 | $1+1+1+1+1$ | 0 | 20 | 2.0 |
| 2 | $2+2+1$ | 2 | 18 | 1.8 |
| 3 | $3+2$ | 4 | 16 | 1.6 |
| 4 | $4+1$ | 6 | 14 | 1.4 |
| 5 | $5$ | 10 | 10 | 1.0 |

Each row compares a different pair of networks. For instance, all the one-, two- and three-pair measurements in the third row agree exactly. The six-bit difference at order five is the value of the path sharing unavailable in the copies.

<!-- page -->

## 4. A bounded number of paid links

Is the ambiguity in §3 caused by long paths? Fix an integer $D\ge2$. Suppose an optimal path plan can be chosen with **at most $D$ positive-price traversals per matched pair**, counting both paths. Require this for all workloads being compared. Define $F_D(k)$ as the worst ratio of the larger to smaller positive private cost at minimum public length over systems in this class agreeing through order $k$.

**Theorem.** For fixed $D$,

$$
\lim_{k\to\infty} F_D(k)=2-\frac2D.
$$

The workload size and the number of named sites are unrestricted. The lower examples have bounded total directed depth as a function of $D$, including the free links. In particular even at bounded depth, no fixed probe size suffices in general.

### A graph of shared transmissions

Take the cheaper optimal plan. Use one vertex per matched pair. Each paid slot carrying two different pairs gives an edge between them weighted by its private price. Parallel edges are allowed. A slot shared by paths of the same pair is always retained and needs no edge. The maximum degree of this graph is at most $D$.

Make the bipartite incidence graph with pairs on one side and shared slots on the other. Its edges can be properly colored with $D$ colors. To see this, balance the sides with dummy vertices and add edges, allowing multiplicity, to make every degree $D$. A perfect matching exists by Hall's condition from counting edges out of any subset. Remove perfect matchings successively.

Each color selects the slots incident in that color, orienting each selected edge away from its corresponding pair. Each pair has outdegree at most one. Each slot is selected in two distinct colors. For some color the selected weight is at least $2/D$ of the total sharing weight. Every connected component it selects is a tree or has exactly one cycle, since the edge count is at most the vertex count.

<!-- page -->

## 4.1. Small tests retaining a fraction of sharing

In each selected component take an integer $l\ge2$. A tree is rooted arbitrarily. In a component with a cycle, keep the cycle as the roots of its attached trees. Cut tree edges at one uniformly random residue class of child depth modulo $l$. Each tree edge is lost with probability $1/l$.

Keep cycles of length at most $l$ intact, including a possible two-edge cycle. On each longer cycle cut at $\lceil |C|/l\rceil$ evenly spaced positions with a uniform random rotation. Each cycle edge is lost with probability at most $2/l$. Every resulting component has at most $l(1+D+\cdots+D^l)$ vertices.

When this number is at most $k$, use the components as tests. With some choice of cuts they preserve at least $(1-2/l)2/D$ of all sharing weight. As in §3.2, each lost slot can add at most its weight. The entire sharing weight is at most the private bill. Thus

$$
F_D(k)\le 2-(1-2/l)2/D .
$$

Letting $l$ grow proves the upper limit. The exponent in this size estimate is conservative.

### Preparing the examples

We need bipartite graphs whose two sides each have $D$ classes of size $n$, with a perfect matching between every left class and every right class, followed by deletion of $O_{D,k}(1)$ edges to eliminate all cycles of length at most $k$.

Take all $D^2$ matchings independently uniform. For a fixed length $h\le k$, there are at most $(2Dn)^h$ possible simple cycles. A compatible list of $h$ required matching edges has probability at most $(n-h)^{-h}$ for $n>h$, by exposing them one at a time. Conflicting requirements have probability zero. The expected number of short cycles is bounded independently of $n$ for $n>2k$. Choose a realization with that bound, and delete one edge per short cycle.

<!-- page -->

## 4.2. A sparse grid with bounded depth

Use the $m=2Dn$ vertices as indices. Order all left indices before all right indices, ordering each side by class. For each graph edge $ij$ with $i$ left and $j$ right put a unit link at $(i,j)$. As before its entrance and exit are distinct.

A row starts at $x_i$ and follows its incident links in decreasing column order to $z_i$. A column starts at $y_j$ and follows its links in increasing row order to $z_j$. Use free connectors, skipping empty positions. Give $y_i$ for left indices and $x_j$ for right indices direct free links to their own diagonal terminals. Empty rows or columns go directly there too.

Each move between successive paid links increases the row class or decreases the column class strictly. Thus a path visits at most $2D-1$ paid links and at most $2D$ free connectors. Switching from a row and back cannot return to the original row, and similarly for columns. Consequently $x_i,y_i$ can meet only at $z_i$ along the prescribed paths. A site $x_i$ cannot meet $y_j$ for $i>j$. For indices on the same side, a change of row or column is strict even in class order. For $i$ on the right and $j$ on the left their diagonal terminals are distinct.

Add the free off-diagonal terminals and form the two networks by the copy construction of §3.3. All other feasible pairs can use free links. Every diagonal pair uses at most $D$ paid links. So the hypothesis holds, and the networks agree through order $k$.

### Counting the unavoidable cost

In the full experiment the cheaper graph costs exactly $|E|$, the number of paid links. The copy graph has $2|E|$ traversals. A group of at most $k$ indices using the same copy induces a forest by construction. Hence it can save at most its size in shared slots. The total saving is at most $m$. As $|E|=D^2n-O_{D,k}(1)$, the ratio is at least $2-m/|E|$, tending to $2-2/D$ for every fixed $k$. This proves the theorem.
