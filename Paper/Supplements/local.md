# When local formation has a cost

Distinctions · Recursion LXVI · Technical supplement

There are two distinct locality conditions. One can require a change to involve neighbors in the **current** contact map. Or there may be a fixed bounded-degree substrate through which any new contact must be realized. Neither assumption by itself selects a large working sheet. We give separate quantitative tests. The last construction shows the capacity bound can be tight on suitable substrates.

## 1. An exchange through a present bond suffices to reach all connected pairings

Take even N, three cyclically ordered ports at each body and a complete connected pairing of ports. Loops and multiple contacts are permitted. The first elementary edit permutes two ports of one body, moving their partners with them. For the second, select a bond between distinct bodies v and w. Exchange one of the other ports at v with one of the other ports at w, leaving the selected bond intact. Equivalently conjugate the pairing involution by this port transposition. Both edits are involutions. Every participant is within distance one of v or w before the change. The endpoints of the rearranged contacts are retained somewhere in the affected neighborhood. Connectivity survives, since v and w remain connected and the attachments to their union are preserved.

These two bounded local rules connect the entire state space.

- Start with a cycle. A loop or a parallel pair counts. A finite connected cubic graph always contains such a cycle or an ordinary one.
- If the cycle misses a vertex, connectivity gives a bond from a cycle vertex v to an outside neighbor w. Keep this bond fixed. Exchange the outgoing cycle port at v with either spare port at w. The old cycle edge now leaves w, inserting w into the cycle. This works also when the first cycle was a loop or when a spare port of w originally belonged to a loop.
- Once the cycle is spanning, transpose adjacent vertices v and w in its cyclic order by keeping their common edge and exchanging the preceding and following exterior cycle ports. This changes the two outside attachments and keeps the remaining noncycle pairs. For N at least four these transpositions give any order. For N equal to two there is no choice of vertex order.
- Along a spanning cycle exchange the two spare ports of adjacent vertices. These adjacent transpositions generate arbitrary permutations of the spare ports, hence all residual perfect matchings by conjugation. Local permutations set the required port assignments. Every starting graph can now reach one fixed labelled state. Reverse a second construction to reach any target.

The spanning cycle is proof bookkeeping. The dynamics may use every edit at the same positive symmetric rate. No initial cycle is marked. If local claims are included, allow individual withdrawals and reactivations and perform each swap only when the altered links carry no live claim. The empty claim fiber still connects the entire graph. Uniform measure on joint configurations is then invariant and the finite continuous-time chain converges to it, by symmetry and connectedness. This last convergence statement does not apply to arbitrary isolated Hamiltonians. The state-count estimate below does.

Two limitations are immediate. These edits cannot merge initially disconnected components. Indeed no rule whose participants are connected by current links can create the first encounter between different initial components. Also the physical possibility of exchanging ports across a bridge is a supplied interaction. The argument shows what this particular freedom entails, not that every possible local rule has it.

## 2. Sharp leading entropy price, even at a chosen transient date

Let $G(A)$ count darts on usable six-cycles. The turn F crosses the current bond and takes the local cyclic successor. A cycle is usable if every four successive bodies are distinct. For a uniformly random connected complete port pairing on the N labelled bodies,
$$
 \ln \Pr(G\ge m)=-\frac{m}{6}\ln N+O(N),\qquad 0\le m\le3N .
$$
The constants in the remainder can be chosen uniformly in m for even N large. This is a leading exponential statement. In particular its error does not answer a fixed small-defect question.

For the upper bound, the number of connected pairings with f turn cycles is bounded by
$$
 N!\,e^{CN} N^{N/2-f+2}.
$$
Here is the tree count from LXIII in this connected case. Thicken each oriented vertex and edge and fill its boundary walks to obtain the cellular surface. Mark a spanning tree and a disjoint spanning tree of the faces in the dual. The dual tree exists because contracting the vertex tree leaves a connected map with the same faces. Remove the dual tree edges to obtain one face. Recording the vertex tree as a rooted plane tree with labels and fixed finite port roles costs at most $N!e^{CN}$. Pair the remaining $N/2-f+2$ extra edges arbitrarily. The removed edges restore by a noncrossing pairing in the one face since each edge must split a face. The balanced-parentheses bound is exponential. Since $G\le6f$, summing over f gives the required numerator bound. All pairings number $(3N-1)!!$. Connected ones number at least $N!N^{N/2}e^{-O(N)}$, by prescribing a labelled spanning cycle with fixed incoming and outgoing port roles and pairing the remaining N ports arbitrarily. Fixing those roles recovers the spanning cycle.

For a lower bound choose an even $v\ge6$ just large enough that $3v\ge m+12$. If $v>N$ use the full all-good graph below. On v fixed bodies put a connected all-six component. An example uses two sides indexed modulo $v/2$, joining port j of x to port j of x+j on the other side for j equal to 0,1,2. The graph is simple bipartite, nonbacktracking three-step walks are usable, and six successive turns close. Labellings give at least $v!/(3v)$ possibilities since a connected rotation-preserving automorphism is fixed by one dart image. On the remaining $n=N-v$ bodies use the spanning-cycle construction above. For $n>0$, cut one nonbridge in each component and exchange endpoints between components. The graph is connected. At most twelve previously good darts of the first component are lost. The two cross edges and the fixed division of the labels recover the original components. For $n=0$ no cut is necessary. The logarithm of the count is at least
$$
 \ln(v!)+\ln(n!)+(n/2)\ln(\max(1,n))-O(N)
 \ge \ln(N!)+(N/2-m/6)\ln N-O(N).
$$
Here $n\ln(N/n)=O(N)$ and $v=m/3+O(1)$. The all-good fallback differs by only $O(\ln N)$ in the target exponent. This proves the estimate.

**Maximum-eigenvalue consequence.** Let M be the number of connected labelled pairings. Start with the uniform mixture over their orthogonal records and arbitrary table-conditioned ancillary states, with at most $d^N$ possible internal states per table. The maximum eigenvalue is at most $1/M$. Every unital quantum evolution preserves this upper bound. Projecting onto tables with $G\ge m$ at any preassigned date gives probability at most
$$
 \min\{1,\exp[N\ln d+CN-(m/6)\ln N]\}.
$$
One can multiply by a further factor $e^b$ for an input maximum eigenvalue up to $e^b/M$. This costs the actual spectral concentration of a prepared input. The estimate is independent of time or how much work went into the edits. Uniform weights among labelled graphs are a disordered preparation, not a theorem about every preparation. A pure coherent superposition over the graphs need not obey the same bound. Postselection, exported records and extra material must be included in the accounting. At stationarity with K fixed trit lanes, $d=3^{3K}$ suffices. A uniform positive density of these certificates cannot be maintained in that ensemble.

Even the contact space itself deserves accounting. Dividing by the $N!3^N$ relabelings of bodies and cyclic port origins leaves at least $\exp[(N/2)\ln N-O(N)]$ intrinsic connected maps. A fixed substrate of N bounded-dimensional cells has dimension only $e^{O(N)}$. It cannot encode all of those maps as perfectly distinguishable configurations. Making transitions locally generated has not removed the large relational state space. If only a quotient of maps is distinguishable, an argument must specify which contact tests survive that quotient.

## 3. A second obstruction when candidate partners are restricted

Now allow partial pairings from any family closed under deletion. This includes any fixed list of physically permitted candidate contacts. Use the stationary weight $Z(A)^K$ of LXIII. In one lane a source dart can idle, send three forward turns or send three inverse turns. The four visited bodies must be distinct and every final dart may receive at most one claim per lane. Signed offers are distinct even when the two recipients coincide.

For a fixed body o let $E_R$ require an intact unwrapped honeycomb ball of radius R around it, including intact usable faces in the interior. In detail every body of distance at most $R-6$ has three matched ports and each directed side on a usable six-cycle. The graph ball has the incidence of the honeycomb disk. For a universal constant $c>0$ and R sufficiently large,
$$
 \Pr(E_R)\le [1+((2/3)^{12})^K]^{-cR^2}.
$$
The same bound works with $cR^2$ replaced by any guaranteed size of an interior set of bonds sharing no incident face. The coefficient is deliberately not optimized.

To prove it choose deterministically $L=\lfloor c_0R^2\rfloor$ bonds within radius $R/2$, no two sharing a face. Such a choice follows by greedily taking one bond and excluding at most ten others in its two hexagons. The disk has order $R^2$ interior edges. Delete any subset S of these bonds. On each affected directed face the six independent trits have become six binary choices. Indeed a six-dart open chain lets every source send in exactly one direction or idle, with distinct targets. No other F component can enter this chain. Each deletion therefore multiplies the table weight by exactly $((2/3)^{12})^K$. This calculation compares whole fibers, without assuming that old jobs instantaneously reroute.

The damaged table recovers the old table and S **without labels on the damage**. Run breadth-first search from o, processing ports at distance at most $R-6$ in the graph being restored. Whenever a vacant dart x is encountered, follow five inverse turns from x to y, the start of the broken six-cycle. Its original partner was $R_{\rm turn}^{-1}y$ because the old F sent x to y. Restore the pair and mark the inferred cut. This step is valid because each affected face lost just one arrow and the opposite directed face is distinct. No other cut on that face is possible. Inductively the repaired graph contains only old bonds, so no vacancy from outside the old ball can enter the search. When processing a vertex all its original neighbors are recovered. Breadth-first search thus discovers all the selected cuts. This proves injectivity of the construction into the full table space. Summing all subset weights gives the displayed estimate, decreasing c if needed.

Consequently a probability bounded below for this root event at growing R requires
$$
 K\ge \frac{2\ln R-O(1)}{12\ln(3/2)} .
$$
The estimate is independent of the entropy of arbitrary partner names. It concerns exact intact disks, not an approximately planar metric with defects, and does not apply to saturated models which forbid deletion. A bounded local penalty for a cut can change the base cost by a fixed factor without removing this obstruction.

## 4. How much of a substrate can one ignore?

Let H be a fixed simple graph of n physical sites with maximum degree B at least three and girth G, the shortest cycle length. For a tree set G to infinity. Place the $2L^2$ distinct vertices of an $L\times L$ honeycomb patch injectively in H. Positions are arbitrary. There are plus and minus vertices at each cell and bonds from a plus vertex to the minus at the same cell and those shifted right and up, when present. The result also applies to a larger graph containing this patch. Permit an arbitrary distribution of physical paths for each bond, representing fractional traffic. Each bond must carry one unit. Call c the maximum total load on a physical undirected edge, counting both directions and repeated traversals.

Put $k=\lceil4Bc+4\rceil$. If $L\ge2k$, then
$$
 \boxed{\quad L^2G\le32kBnc .\quad}
$$
For a positive fraction $2L^2/n$ and bounded B, this forces $c=\Omega(\sqrt G)$ for growing finite girth. The alternative $L<2k$ already forces $c=\Omega(L)$ for growing L. In particular an expanding high-girth host with $G=\Theta(\ln n)$ cannot carry this sheet at constant simultaneous rate using bounded capacity per edge. The general lower estimate has order $\min\{L,\sqrt G\}$ at positive fraction. It also applies to accumulated transfers in a window over which these same obligations persist, after rescaling traffic per obligation to one. It is a routing bound and makes no assertion about arbitrary collective quantum encodings that do not require such paths.

**Proof.** Pass to the square grid of plus vertices, realizing each horizontal or vertical step by the actual two-bond passage through the neighboring minus vertex. Each honeycomb bond is used by at most two such grid edges. The fractional grid load is at most $2c$. Total expected grid length is at most $2c|E(H)|\le Bnc$.

Suppose a block of k by k cells uses less than $kG/8$ expected length on its internal grid edges. More than half its rows each cost less than $G/4$ and likewise for columns. Take these good rows and columns. Every grid edge in them has mean length less than $G/4$. Over half of its path mass has length below $G/2$. After erasing backtracking all these short paths are the same simple path, since two different short simple paths would produce a cycle shorter than G. Use this shortest path for each such grid edge. This produces deterministic routes of physical load at most $4c$, without increasing any of the row or column lengths.

Their union in the *abstract grid* is a subdivided rectangular grid with possible stubs at the ends. Every rectangle boundary maps to a physical walk shorter than G and so reduces to the empty walk by erasing immediate reversals. The grid therefore lifts to the universal covering tree of H. Explicitly choose one root lift and lift along paths. Different ways of reaching a vertex differ by products of the elementary rectangle boundaries and their conjugates, so give the same lift. Distinct grid vertices remain distinct because of the original placement.

For each selected row and column take the connected subtree covered by their union. Any two of these crosses meet. A finite family of pairwise intersecting subtrees of a tree has a common vertex t. To verify this, root the tree and take a subtree whose nearest point to the root is deepest. For each other subtree use their common point and follow the path to the root. The deeper nearest point lies on the segment inside the other subtree. Thus t belongs to every cross. Either every selected row passes t or every selected column passes t. Those lines have disjoint grid vertices. At most one may use t as a grid vertex. Every other such line contributes at least two incident path traversals at its projection. With physical load at most $4c$, there can be at most $1+2Bc$ lines through t, contrary to the choice of k. This argument on a tree needs no length cut, since all simplified paths there are unique.

Thus each k by k block costs at least $kG/8$. Tiling the square uses at least $L^2/(4k^2)$ disjoint blocks when $L\ge2k$. The total expected length bound proves the claim.

**Missing contacts.** Even if q intended honeycomb bonds are absent or exempt from service, at most q of the disjoint blocks contain such a bond needed for their interior square-grid tests. Hence for finite G and $L\ge2k$,
$$
 Bnc\ge\frac{kG}{8}\left(\frac{L^2}{4k^2}-q\right)_+,\qquad
 \frac{q}{L^2}\ge\frac1{4k^2}-\frac{8Bnc}{kG L^2}.
$$
At positive sheet fraction, growing girth and bounded load, the missing fraction must stay positive. The charge concerns a nominal honeycomb witness, whose placement may be selected after seeing H. A bounded distortion realization of that witness by boundedly many actual hops also incurs the obstruction if the hops have bounded combined congestion. No assumption about other possible operational metrics is implicit in this test.

**Latency even when congestion is free.** Let a be the largest of the minimum physical distances between the placed endpoints of a honeycomb bond. If $8a<G$, all square cells lift together because each square uses at most eight honeycomb bonds. Each routed grid edge then has length at most $2a$ along the chosen two-bond route. Applying the same cross argument to the entire lifted grid yields a common point of all rows or of all columns. Each such line has a grid vertex within distance a of that point. Consequently
$$
 a\ge G/8\quad\text{or}\quad
 L\le1+B\sum_{j=0}^{a-1}(B-1)^j .
$$
This is a worst-hop statement. It does not imply that a typical bond, or every trajectory of a field, has this latency. It precludes pretending that all effective neighbors are uniformly near on an arbitrary tree-like host.

## 5. Matching capacity order on suitable hosts

The preceding lower exponent is attainable for fractional traffic on a class of physical substrates. This is a conditional geometric construction, **not** an autonomous process selecting the contacts. Its useful feature is that the cost cannot be reduced to one unit simply by allowing long routes or fractional splitting.

Suppose a family of bounded-degree regular cores of n vertices has girth at least $a_0\ln n$ and a doubly stochastic lazy walk P with $P^T(x,y)\ge1/(2n)$ at some $T=O(\ln n)$ for every x,y. These are explicit assumptions on the core. For example a uniform norm bound less than one on the mean-zero subspace of a symmetric lazy walk suffices for this mixing hypothesis by taking a matrix power. No external existence theorem is required for this implication.

Choose a power of two $k=\Theta(\sqrt{\ln n})$. Use a square array of blocks, each with $k^2$ cells and $2k^2$ honeycomb vertices. Take $\lfloor\sqrt n/(2k)\rfloor$ blocks per side. For each block make a quadtree of its dyadic subsquares with two final leaves at every single cell, one for each sign. Attach every leaf by one edge to a distinct core vertex. The augmented number of sites is $\Theta(n)$, the sheet has positive density and maximum degree is at most $B=\max(5,1+\deg(\text{core}))$.

The attachments can preserve girth at least $\lfloor a_1\ln n\rfloor$ for a sufficiently small positive constant $a_1<a_0$. At each step reject core vertices within distance $\lfloor a_1\ln n\rfloor$ of the leaf in the graph built so far. At most $O((B-1)^{a_1\ln n})=o(n)$ are rejected if $a_1$ is small enough. At least half of the core is still unused by counting leaves. Any newly created short cycle would have used the last added edge, which is excluded by this test.

Within one block use tree paths for internal edges. A dyadic subsquare has at most $4k$ incident crossing bonds and an individual leaf has at most three, so every internal tree edge has load at most $4k$ from intra-block service. For every interblock bond split each end uniformly over all leaves of that end's block. Route to those leaves on the tree and enter the core. There are at most $4k$ interblock demands incident at the block. This adds at most $4k$ load on any tree edge and $2/k$ on any attachment edge.

For each resulting fractional demand from x to y in the core, choose a uniform core midpoint z. Concatenate a T-step walk from x conditioned to end at z with a reversed independently drawn walk from y conditioned to end at z. Self-steps may be removed. For either half, averaged over z, every walk has weight at most twice that of an unconditioned walk since $P^T(x,z)\ge1/(2n)$. Summing all originating halves, the endpoint load is at most $2/k$ at each vertex. By double stochasticity, the unconditioned load at every step remains at most $2/k$ per vertex. Thus aggregate expected undirected edge traffic is at most $8T/k$ in the core. The distribution defines an exact fractional flow. Every individual route has length $O(\ln n)$ and peak load is $O(k+T/k)=O(\sqrt{\ln n})$.

This matches the congestion order for the augmented high-girth family. The tree groupings, locations of the junctions, addresses, path splitting and mixing structure are paid. Nothing here derives the placement or routes from ordinary jobs. Nor does fractional congestion automatically give a coherent propagation speed.

## 6. What a positive mechanism would have to change

Neighbor exchange can make a large abstract contact space accessible without a table of all allowed partner pairs. If it does, disorder over that space carries a large entropy. Restricting physical partners can remove this entropy cost, but independent deletion at finite local cost suppresses perfect growing patches. Making links persistent enough to evade deletion still leaves routing capacity and latency whenever contact must travel across a fixed substrate. These are different obstructions. No one of them excludes a disordered formation transient with low-entropy stock, a dynamically changing substrate without an independent fixed host, or a useful metric supported by imperfect local order.

Run `python local.py` with assertions enabled. It uses only the standard library. The tests exhaust connected pairings at two and four bodies, recover all 512 cut sets in a disk with unrelated distant damage, count intact and cut claims, check four sizes of fractional quadtree traffic, and verify all edge girth tests in an augmented 1,872-site example. The finite core tests girth and degree only, not the assumed asymptotic expansion. The proofs above are analytic research arguments.
