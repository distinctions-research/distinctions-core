# When do local handoffs force a cubic grid?

Imagine trying to map a network by asking where work can go next. At a crossing you find six exits. You pair them into three opposites. So far you could be standing in a tree. The decisive test comes when two routes go around the same square. **Do they agree on where a third job goes?**

## The theorem

Let $G$ be a finite connected simple graph. Assume it passes the two tests below at every applicable inlet and square. **If $G$ has more than 16 vertices, the ordinary cubic grid covers it.** No degree, bipartition, orientation, coordinates or dimension are specified on $G$.

In [`Turns.cubic_cover`](Spacetime/CubicCover.lean#L197), the [conclusion](Spacetime/CubicGrid.lean#L32) is a surjection $f:\mathbb Z^3\to V(G)$. For every $x$, the six points $x\pm e_i$ map bijectively onto the neighbors of $f(x)$. Far apart grid points may map to the same site. The theorem also holds [at any size with one degree-six site](Spacetime/CubicCover.lean#L185).

**Why 16?** Change one bit at a time in a four-bit word. The [binary four-cube](Spacetime/CubicSharp.lean#L218) has 16 vertices and passes both rules. It has only four neighbors per vertex, so a six-direction cover is impossible. Lean checks this counterexample as well as the upper bound.

## The two tests

Write $D(x,z)$ for the common neighbors of $x$ and $z$.

1. **Third return, [A3](Spacetime/D28Turns.lean#L61).** Enter $b$ from $x$. For every other exit $z$, count $m=|D(x,z)|$. Let $n_i$ count exits of multiplicity $i$. Whenever $b$ has at least two neighbors, require

   $$
   16 n_2 > 56 n_1 + 1809 n_3 + 7616 n_4.
   $$

   The Lean test charges 1,809 for every $m\ge3$ and another 5,807 for $m=4$. The second rule excludes $m>4$, so the displayed formula suffices under both rules.

2. **Delivered assignments, [Delivered](Spacetime/D28Turns.lean#L28).** On a square $x,b,z,a,x$ with $x\ne z$ and $a\ne b$, at most two distinct ordered pairs may be required. Every extra common neighbor $h$ of $x,z$ requires $(h,h)$. If $D(x,z)=\{a,b\}$, include every $(c,d)$ with a walk $x,c,w,d,z$ where $c,d$ are distinct, both avoid $a,b$, and $w$ avoids $x,z$. Count the pair once even if several walks supply it.

The first rule rewards a turn with exactly two intermediates. The second limits how many other routes can support that turn. On the ordinary $d$-dimensional grid, each inlet has one straight exit and $2(d-1)$ square exits. For $d\ge2$, each square admits $2(d-2)$ transverse bypass pairs.

| Grid | Third-return margin | Pairs required per square | Result |
|---|---:|---:|---|
| Two axes | −24 | 0 | Fails A3 |
| Three axes | 8 | 2 | Passes both |
| Four axes | 40 | 4 | Fails Delivered |

Raising the capacity to four would admit the four-axis grid. The theorem explains exactly which assumptions select three axes. It leaves the physical origin of the full set of assumptions to a separate argument.

## Where the two comes from

Each candidate assignment is tested on the **same input** $v$. Let $u_i$ be the successful component for assignment $i$. For an orthogonal projection, $\langle v,u_i\rangle=\|u_i\|^2$ in the real inner product. The proof only needs the inequality $\ge$. Each job must retain strictly more than half the input mass.

Two assignments that ask a common slot to share a Bell pair with different partners have a useful coordinate description. Expose the shared index $i$ and two partner indices $j,k$. In a common inner-product-preserving representation, the two outputs have entries $[i=j]a_k$ and $[i=k]b_j$. Spectators remain in the vectors $a_k,b_j$. The inner product receives contributions only when $i=j=k$. Each squared norm, by contrast, sums over an entire free index of size $m$.

[Lean derives](Spacetime/BellLeg.lean#L32) $m\langle u,w\rangle\le\|u\|\,\|w\|$. At $m\ge4$ the cross term is at most one quarter of the product of the norms. For any three outputs the [three-vector inequality](Spacetime/DeliveredCapacity.lean#L32) now gives

$$
\|u_1\|^2+\|u_2\|^2+\|u_3\|^2\le\tfrac32\|v\|^2.
$$

Three strict passes would exceed that budget. [Three explicit vectors](Spacetime/DeliveredCapacity.lean#L84) attain half simultaneously under the abstract projection and cross-term conditions. This equality example establishes sharpness for that lemma only.

[**Turns.cover_of_bell**](Spacetime/BellLeg.lean#L91) carries the [coordinate and score conditions](Spacetime/BellLeg.lean#L67) all the way to the grid cover. Its inputs contain neither the numerical quarter bound nor a two-pair cap. One can instead [start with projectors and a product bound](Spacetime/DeliveredCapacity.lean#L62).

**Remaining physical inputs.** The [D28 paper, pp. 3–6](Manuscripts/D28/What_Keeps_a_Handoff_Alive.pdf#page=3) uses hot four-state tokens, unit bonds, rapid observations and specified histories. The [written argument](Manuscripts/D28/Three.md) identifies competing assignments and the Bell factors. The [exact rational replay](Manuscripts/D28/three.py) computes the four signed margins. On cubic the third score is $797/1592$, only $1/1592$ above half. Neither the apparatus producing these histories nor the demand for that particular score is derived by the Lean theorem. A conditional high score can accompany a rare record.

## Why the local tests reach the whole graph

**Small or six.** The tests [leave two possibilities](Spacetime/D28Turns.lean#L297) for the degree, at most four or exactly six. [Adjacent vertices have the same degree](Spacetime/D28Turns.lean#L459). In the small case [each pair of arms completes a square](Spacetime/CubicSmall.lean#L32) whose reverse diagonal remembers those two arms.

Pick an origin. A site in layer $k$ has at least $k$ neighbors in the previous layer. To see the induction, follow one edge back to a predecessor. Each of its own predecessors supplies a square and hence a different way to get one step closer. The reverse diagonal prevents repetitions. Count edges between consecutive layers in both directions. With maximum degree $d$ this gives

$$
(k+1)|S_{k+1}|\le (d-k)|S_k|,\qquad
|S_k|\le\binom dk,\qquad |V|\le 2^d.
$$

The [layer bound](Spacetime/CubicSmall.lean#L109) and [total bound](Spacetime/CubicSmall.lean#L150) only use the square property, connectivity and degree bound. A graph with at least 17 sites therefore falls into the six-arm case.

**Carry a frame.** At one site [label the six exits](Spacetime/CubicFrame.lean#L110) by three opposite pairs. Step through one exit. Its negative now points back, its positive goes straight ahead and each transverse direction follows the square on that side. [Stepping back](Spacetime/CubicCover.lean#L115) restores the entire labeling.

**Check the third direction.** Walking first east then north takes you to the same place as north then east. The hard part is whether the two walkers still agree on up. [Three-arm agreement](Spacetime/D28Turns.lean#L386) supplies the [same far corner](Spacetime/CubicCorner.lean#L74) along both routes. The two moves therefore [commute on frames](Spacetime/CubicCover.lean#L162). Their integer powers [define a map from the grid](Spacetime/CubicGrid.lean#L39). Every neighbor can be reached from every frame, so connectedness gives surjectivity.

There is a useful further consequence on paper. For two grid points over the same vertex, match their frames there. Each frame respects the intrinsic opposite pairs, so the match is a signed permutation of the axes. Compose it with a translation taking the first point to the second. Deterministic frame transport propagates the match one edge at a time, so this grid symmetry preserves the projection everywhere. Such symmetries act transitively on each fiber. One fixing a grid vertex fixes its six neighbors by local injectivity and hence the whole grid. This explains the quotient description. The formal conclusion stops at the covering map.

## What can still go wrong?

Every shortest path lifts to the grid. Its preimage endpoint lies in a grid ball. Consequently for all centers $b$ and integer radii $r\ge0$,

$$
|B_G(b,r)|\le V_3(r)=1+6r+12\binom r2+8\binom r3.
$$

[The ball bound](Spacetime/CubicGrowth.lean#L142) also gives a [lower bound on diameter](Spacetime/CubicGrowth.lean#L163) by substituting the diameter for $r$. A thin $5\times5\times65$ torus passes both tests. Its ball size is only $50r-95$ for $4\le r\le32$. Even a perfect cover can look one-dimensional over a long range.

**Local resilience.** Suppose the neighbors of every site outside a set $B$ stay unchanged in a second connected graph on the same vertices. At most $|B|V_3(r)$ centers can have a different radius-$(r+1)$ ball as a vertex set. [The proof](Spacetime/CubicDamage.lean#L43) considers the first changed edge. A walk must reach one of its endpoints along unchanged edges. This protects local readings when $|B|V_3(r)$ is small compared with the network. It gives little protection to long paths.

**Formation remains open.** In a [finite search](TurnSearch.md), 16 of 16 lightly damaged tori recovered their exact bonds. None of 16 random six-regular starts reached zero violations at the same budget. The optimizer supplies a schedule and a global score. In a separate test on $40^3$ sites, replacing 0.1% of undirected bonds by degree-preserving switches lowered mean distance from 30 to 20.77. The measured change depends on the rewiring procedure.

The result concerns graph distance. It supplies no preferred physical metric, isotropic propagation, light cone or law of motion.

## Relation to prior work

The small case uses the distance-layer argument familiar from [Mulder’s work on $(0,\lambda)$-graphs and cubes](https://doi.org/10.1016/0012-365X%2879%2990095-5). [Benjamini and Ellis, Theorem 1](https://arxiv.org/abs/1409.7587) obtain a normal lattice cover under weak radius-three local agreement with the lattice. D28 starts from weighted turn counts and delivered pairs. Those tests can hold even when the graph has triangles. On the six-by-six-by-six torus identify $v$ with $(1,1,1)-v$. The resulting 108-site example passes and contains a triangle. This graph example is outside the bipartite physical setup. No manifold conclusion follows.

The [original D28 supplement](Manuscripts/D28/Three.md#diameter-frames-and-the-positive-test) used a diameter threshold of eight and included transport around squares. Claude supplied the sharper order argument and a hand proof. ChatGPT Astra 6.3 formalized the result and the sharp example, connected the Bell bound and proved the ball and damage estimates.

## Check the result

From the repository root, run the following with Python 3.11 or later.

~~~sh
python3 -B Spacetime/cubic_check.py
python3 -B Spacetime/Manuscripts/D28/three.py
python3 -B search.py Turns.cubic_cover --kind proof --limit 1
~~~

The first check counts connected **generating triples**, with signs identified, on cyclic groups through order 50. Of 23,941 triples, 37 pass both tests, 16 at order 48 and 21 at order 49. These are not counts up to graph isomorphism. All six transported labels agree around 43,128 ordered squares in the passing graphs. The folded, thin and reflected examples are separate checks. Use the [project replay](README.md#reproduce-the-checks) to check the universal statements in Lean.
