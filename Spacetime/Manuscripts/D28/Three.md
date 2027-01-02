# The original deposit on its third encounter

Honeycomb D28 · 2 January 2027 · Analytic and exact finite calculation

We can remove D27's obligation to count an immediately undone job. Instead require a deposit to survive its first three returns along the same observed turn. We may even ask for the third alone. For a single available square, three is the last possible number of consecutive returns retaining more than half the original Bell overlap on the prescribed recipient. This is a conditional test. The law provides neither a counter stopping the third episode nor an imperative to require this duration.

## Demands

Use the original D27 law on a finite simple connected bipartite graph with unit hopping, a uniform marker, occupied hot four-state tokens and rapid position observations. Work with the leading terms in inverse observation rate. Purify each token independently by an inert reference. Scores are computed from the unnormalized states of the indicated records, summed before taking a ratio.

**A3.** For every arrival $u\to x$ with distinct departures available, pool over all $v\sim x$ other than $u$. Record the position list consisting of $u$ followed by $(x,v,u)$ repeated three times. In each turn the first two changes are adjacent exchanges and the last is one unresolved return. Test the **original** token from $v$ against the final slot at $x$, with no refresh of the marker environment or of the input. Require Bell fidelity greater than $1/2$. The same $v$ in each turn is a restriction on the history, with no conditioning on which $v$ won. It does impose recurrence of one particular turn. Asking for the analogous one- and two-turn scores to pass cannot spoil the conclusion and is satisfied on cubic grids. Score earlier cuts on their own prefixes, without future postselection.

**B delivered.** For each square $x,a,z,b,x$ use all D27 four-step suffixes $x,c,w,d,z$ avoiding $a,b$. Include reversals in the ensemble. Test only those pairs $(c,d)$ that some suffix actually delivers together, even if that suffix has to use a different first or last arm. Require joint Bell overlap above half on each such pair over the entire common ensemble. The two assignments are $c\to x$ and $z\to d$ in post-header token names. This criterion never charges an obligation that the law cannot fulfill along any of these histories.

The conclusion also holds under the width formulation. For each actually delivered pair require each individual job to have Schmidt number above two and the joint job above eight on the requested references and slots. This version is stated explicitly because general joint Schmidt number alone need not imply either individual width when assignments cross. A3's single-job state is isotropic by simultaneous rotation, so the width and Bell criteria agree there.

**Theorem.** In diameter greater than eight these demands force a cubic grid cover, with no bound on initial degree or on the number of common neighbors. All even cubic tori with each side at least eight pass. No macroscopic noncollapse or self-enforcement of the demands is implied.

## A repeated return is a power

Let $m=|N(u)\cap N(v)|$. Relative to the reversal through $x$, each other return path permutes three tokens by a cycle $W_j$ carrying the original $v$ to $x$. With marker back at $u$ the coherent sum for one turn is
$$
M_m=I+\sum_{j=1}^{m-1}W_j .
$$
The same recorded turn repeated $n$ times applies $M_m^n$. The unobserved alternatives interfere independently in each interval, so multiplication proceeds before tracing the bystanders. The mass $D$ and Bell mass $B$ in the table omit a common $(24/\gamma^8)^n$. The program three.py expands every path, takes each permutation pair and counts free four-color indices after imposing the traces. For Bell mass it joins the original reference to the target separately on each side of the density matrix, multiplying by $1/4$. Thus the coefficient calculation is exact.

| $m$ | $D$ at $n=3$ | $B$ at $n=3$ | $64(2B-D)$ |
|---:|---:|---:|---:|
| 1 | 1 | 1/16 | −56 |
| 2 | 197/8 | 199/16 | 16 |
| 3 | 243/2 | 5967/128 | −1809 |
| 4 | 5911/16 | 4007/32 | −7616 |

At one available square $W^3=I$. For $M_2^n$ write $c_j=\sum_{i\equiv j \pmod3}\binom ni$ for $j=0,1,2$. The hot overlap of two distinct powers of $W$ is $1/16$. Only $W$ delivers $v$ at $x$. Every Bell cross term also contributes $1/16$, including the two wrong permutations, by contraction. Since $\sum c_j^2=(4^n+2)/3$,
$$
  D=(6\cdot4^n+10)/16,\qquad B=(4^n+15c_1^2)/16,\qquad
  c_1=\frac{2^n+2\cos((n-2)\pi/3)}3 .
$$
The first three fidelities are $19/34,38/53,199/394$. The second improves because the two middle histories share the same successful permutation. The fourth is $631/1546<1/2$. For $n\ge5$, $15c_1^2/4^n\le(5/3)(17/16)^2<2$. Every later score is below half, and the limit is $4/9$. This proves the longest run for this record and recipient. A different continuation can do better.

| World, fixed incoming arm | First | Second | Third |
|---|---:|---:|---:|
| Cubic, four $m=2$ and one $m=1$ | 77/152 | 61/88 | 797/1592 |
| D27 glued expander, two $m=3$ and three $m=1$ | 27/52 | 101/160 | 1993/5248 |

Thus the glued expander passes the first **two** returns as well as B delivered but fails A3. Its failure comes entirely from testing the same material. The cubic third score exceeds half by only $1/1592$. Its record probability per initial marker and specified next $x$, summed over $v$, is asymptotic to $(199/2)(24/\gamma^8)^3$. Earlier cuts and the final score have different conditional path weights.

## Bound the common-neighbor count before using the table

For a square $x,a,z,b,x$ with $m$ common neighbors of $x,z$, each extra neighbor $h$ beyond $a,b$ realizes $(h,h)$ by $x,h,x,h,z$. These are genuine deliveries. The joint Bell requirement forces individual Bell overlap above half on the $h\to x$ legs. Alternatively the individual width requirement does so by isotropy. Different inputs cannot all do that at one slot for three or more requests. Indeed their single Bell projectors have pairwise product norm $1/4$, and the block Gram bound gives sum of three overlaps at most $3/2$. Hence $m\le4$ on every diagonal. This step matters because the signed margins for larger $m$ need not stay negative.

If $m=2$, every suffix avoiding $a,b$ is simple. Otherwise deleting a reversal would exhibit another common neighbor. Each suffix delivers its first and last arms jointly, all such pairs have distinct first and last slots within the pair, and at most two distinct pairs can occur. For the Bell version, two different pair projectors always compete on the recipient $x$ or the reference of $z$. Their product norm is at most $1/4$. For the width version, three or more pairs give a pair delivered together with probability $p\le1/3$. Every wrong route replaces one or both transfers with independent hot noise. Split the perfect weight proportionally across these error types. A one-wrong-leg component costs at most $4\cdot2$ quantum dimensions when $p\le7/15$, by its single-leg isotropic fidelity. With both legs wrong the isotropic sixteen-dimensional transfer needs at most eight dimensions when $p\le127/255$. Both bounds apply at $p\le1/3$.

## A maximum-degree argument with no prior cap

Write $n_i(u,x)$ for the number of other departures $v$ from $x$ with $m=i$. At every incoming arm the third-turn condition states
$$
  16n_2>56n_1+1809n_3+7616n_4.
$$
With $L=\deg(x)-1$ this implies $9n_2>7L$ and $1825(n_3+n_4)<16L$. A leaf is impossible in a connected component larger than two, since arrival from it would have only $m=1$.

Choose a site $b$ of maximum degree $q$. In its link keep only squares $b,x,a,z,b$ with **both** diagonal pairs having precisely two common neighbors. Fix $x\sim b$. More than $7(q-1)/9$ other neighbors $z$ of $b$ have $m(x,z)=2$, giving a unique $a$. How many can be lost to the opposite diagonal? At $x$ with incoming $b$ there are fewer than $16(q-1)/1825$ exceptional neighbors $a$ with $m(b,a)\ge3$. Each costs at most $m(b,a)-1\le3$ choices of $z$. Hence each degree in the retained link strictly exceeds
$$
 \left(\frac79-\frac{48}{1825}\right)(q-1)
 =\left(\frac34+\frac{97}{65700}\right)(q-1).
$$

If $x,z$ are adjacent in this link, each common link neighbor $w$ gives retained squares $b,x,c,w$ and $b,z,d,w$. The arms $c,d$ cannot equal $a$, since $a,b$ already share $x,z$. They differ since $x,z$ already share $a,b$. Thus $x,c,w,d,z$ is a real suffix delivering $(c,d)$. Distinct $w$ give distinct $c$ since $b,c$ share exactly two common neighbors, and similarly for $d$. By B delivered there are at most two witnesses. Consequently adjacent link degrees sum to at most $q+2$ and exceed $3(q-1)/2$, forcing $q<7$.

Now all physical degrees are at most six. Then $1825(n_3+n_4)<16L$ forbids any exceptional diagonal anywhere. Every link degree exceeds seven ninths of its available partners, and every adjacent pair has at most two common neighbors. Below six the link must be complete of order two, three or four. At six every degree must be four, so the link is octahedral. Along a physical bond the square count agrees at both ends, propagating the type. The two matching tables in an octahedral square must coincide, since their union is contained in the same set of at most two delivered pairs. The diameter and frame argument of D27 §§10–11 gives the claimed cover.

The numerical constant in the maximum-degree argument can be improved by separately charging $m=4$, but no sharpening is needed. Failure to isolate the opposite diagonal would incorrectly assume injectivity of the correspondence between witnesses and physical assignments.

## Stability in the measured scores

The consequence also survives arbitrary additive errors strictly below $1/1592$ per normalized Bell score, retaining the same sets of tested arms and assignments. This concerns the Bell witnesses. Without control of the unobserved state a perturbed low score need not prove quantum compression. The tolerance for retaining all cubic examples is sharp in this error model.

At threshold $1/2-1/1592$, if three extra common arms $h$ have to deliver to $x$, in each resolved history at most one delivers that leg while every wrong leg has Bell overlap $1/16$. The mean fidelity is at most $3/8$. Similarly for three distinct requested pairs on a two-intermediary diagonal, at most one is correct on both ends and a wrong pair scores at most $1/16$. Thus the two support bounds persist.

In the third-turn table the four relaxed coefficients $64(2B-D+D/796)$ are strictly less than $-55,18,-1799,-7586$, respectively. Therefore $n_2>55L/73$ and $n_3+n_4<18L/1817$. The retained link at a maximum site has every degree above $(55/73-54/1817)(q-1)>2(q-1)/3$. If $q\ge7$, this gives a triangle by intersecting the neighborhoods of an adjacent pair. Its three degrees sum to at most $q+6$ by inclusion-exclusion. At $q=7$ each is at least five, impossible. For $q\ge8$ their sum strictly exceeds $2(q-1)\ge q+6$. The same six-arm bound follows. All extra diagonals then vanish and $55/73>3/4$ suffices for the same classification. This stability extension is analytical, outside the supplied Lean component.

## Diameter, frames and the positive test

Here are details of the final D27 step for a self-contained replay. With a complete link of order $q\le4$, couple the half-lazy uniform neighbor walks across an adjacent pair. Couple mass $1/(2q)$ at each endpoint, exchange remaining center masses across the edge and match remaining neighbors by squares. Mean distance is $1-1/q$. Glue such couplings along a shortest path of length $D$ using conditional probabilities. The random endpoints move at most one, so $D-2\le(1-1/q)D$. This gives diameter at most eight.

With the octahedral link, identify transverse neighbors across each directed edge $x\to a$ by unique squares. Send forward to the opposite of reverse and its opposite to reverse. This bijection is inverted on reversal. If $b,c$ are adjacent transverse directions at $x$, use the square $x,a,z,b$ and the common link neighbor $c$ of $a,b$ at $x$. The witnessed bypass for the diagonal $a,b$ has to occur in the matching at $z$ as well. In particular the image across $xa$ of the direction $c$ is adjacent to $z$ in the link at $a$. Thus transverse adjacency and opposites are preserved.

For clarity, write $c_a,c_b$ for the opposite sites of the squares through $x,c$ and $a,b$ respectively, one per choice. The matching at $z$ just obtained produces a neighbor $d$ of $z$ adjacent to both $c_a,c_b$. It supplies the same transported direction $d$ whether one goes through $a$ or $b$. The two in-plane directions also agree. For instance the direction toward $a$ ends opposite the reverse toward $b$ by either route. Transport an initial labeling by the three signed axes of the octahedron. Opposite steps undo and distinct axes commute on frames reached this way. The orbit map from $\mathbb Z^3$ followed by forgetting the frame is onto by connectedness and bijective on neighbors at every site. This proves a grid cover. Every ball is the image of a grid ball and has size at most $1+6r+12\binom r2+8\binom r3$ at radius $r$.

On an even cubic torus with sides at least eight the relevant walks lift to the ordinary grid. Put $x=0,a=e_1,b=e_2,z=e_1+e_2$. A reversal would leave a two-step route avoiding both intermediates. A detour in the plane would need a negative step in a used axis. Starting with it forces the other positive axis second and a forbidden site third. Thus every suffix is a transverse step $\pm e_3$, the two positive axes in either order, and the opposite transverse step. The two pairs each receive half the weight, with score one on their own routes and $1/256$ on the others. This gives $257/512$ for each. Combined with the A3 table this verifies both demands.
