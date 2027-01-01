# Two finite tests for geometry

Both examples use complete triples of outcome labels. In a geometric realization, each label denotes a nonzero ray in three dimensions and the three rays in each triple are mutually orthogonal. In a probability table the only rules are nonnegativity, one shared weight per label, total one per triple, and certainty of a designated preparation. These requirements have different logical strength. In the geometric model the squared overlap becomes a probability if the Born rule or an extension forcing it is imposed.

## 1. A finite list that knows an irrational angle

The file `golden.json` has **53 different triples on 80 distinct rays**. Every real or complex three-dimensional geometric realization forces the squared overlap of labels O and T to be

$$
\boxed{\frac{5+\sqrt5}{10}=0.7236067977\ldots}
$$

Yet even with O certain, the bare probability equations have solutions at both T = 0 and T = 1. The file provides deterministic witnesses. Mixing them realizes every intermediate probability. Only the listed complete triples impose equations. Additional exclusivities outside this list are outside that last statement.

### The rigid reference frame

Use the 13-ray Yu–Oh configuration. Anchors $X,Y,O$ are mutually orthogonal. Each of the pairs $A_\pm,B_\pm,C_\pm$ completes one anchor to a basis in that order. For each sign pattern with product $+1$ add a corner perpendicular to all three signed rays. Pad any imposed perpendicular pair to a triple by a fresh auxiliary label.

Fix the anchors as the three standard axes. In the nondegenerate case write

$$
A_i=(0,1,-a_i),\quad B_j=(-b_j,0,1),\quad C_k=(1,-c_k,0).
$$

Existence of a common perpendicular means the determinant is zero, so $a_i b_j c_k=1$ for each allowed sign pattern. Within each pair the second parameter is minus the reciprocal conjugate of the first. The four signed sums of $\log|a_+|,\log|b_+|,\log|c_+|$ vanish. Adding the all-plus equation to each of the other three makes each log zero. The plus phases have product one, so a diagonal unitary removes them all. The frame is fixed up to a global unitary, or orthogonal transformation over the reals.

For completeness, in homogeneous parameters the determinant equation says the product of the three numerators is the product of the denominators. A zero in one pair forces a pole in each of the two allowed patterns containing that zero. These patterns use opposite signs in each other pair. Thus both other pairs must have a pole, and consequently a zero. Among the all-zero and all-pole selections exactly one has allowed parity. Either contradicts the equation. Any pole also implies a zero in its pair. This rules out the degenerate cases even when unlisted pairs may coincide.

### Encoding arithmetic

Interpret $O=(0,0,1)$ as the affine origin, $X,Y$ as the directions at infinity, and $P(t)=(t,0,1)$. The frame includes $P(1)$, $P(-1)$, and $D=(1,-1,0)$. Represent a line by its perpendicular ray. Joining two points, or meeting two lines, uses the same operation of taking the unique ray perpendicular to both input rays. The Hermitian version also works because taking the orthogonal complement twice returns the original subspace.

* To send $P(t)$ to $(0,t,1)$, draw the line with direction $D$ and intersect the vertical axis. The reverse works by the same direction.
* Combine the vertical through $P(a)$ with the horizontal through $(0,b,1)$ to obtain $(a,b,1)$. Project along $D$ to the horizontal axis to get $P(a+b)$.
* Join $O$ to $(1,b,1)$ and intersect the vertical through $P(a)$ to obtain $(a,ab,1)$. Project horizontally to the vertical axis and send the result back along $D$ to get $P(ab)$.

All joins and meets have distinct inputs for finite operands, including zero. Each operation requires only two orthogonality edges, and each edge can be completed to a triple.

**Keeping a variable finite.** Require a variable ray T perpendicular to $Y$ and to a new ray $w$ that makes squared overlap $1/2$ with $X$. A second Yu–Oh frame sharing $X$ enforces the latter. Thus T cannot equal $X$. Writing it as $P(t)$, the condition $w\perp T$ implies $|t|\le1$ by comparing the absolute values of the first and third coordinates of $w$. Conversely $w=(1,\sqrt{1-|t|^2},-\bar t)$ works, and a unitary fixing the first axis can place the second reference frame accordingly.

**The calculation.** Construct $P(t^2+t)$ and require it perpendicular to $P(-1)$. Hence $t^2+t=1$. Only $t=(\sqrt5-1)/2$ has modulus at most one, even over the complex numbers. The squared overlap with O is $1/(1+t^2)=(3+t)/5$. This proves necessity.

For existence `golden.py` computes all directions exactly as integer polynomials in $u=\sqrt t$ reduced by $u^4+u^2=1$. The polynomial is irreducible over the rationals. Indeed $t$ generates a quadratic field and cannot be a square in it because its other real conjugate is negative. The program checks all dot products and nonzero directions, then merges coincident rays and repeated triples. Identifications preserve the witness and can only restrict other realizations. There are 19 join or meet operations, 73 triples before merging, and 53 afterwards. The checker also verifies that these are all orthogonal triples among the retained real directions, and searches independently for both deterministic tables. The uniqueness argument above is a written proof.

### Which exact numbers can be forced?

**Proposition.** For a nonempty finite system of the stated kind with at least one geometric realization, every uniquely forced squared overlap is a real algebraic number in $[0,1]$. Conversely, every such number can be forced. Unlisted labels may coincide. For a single target in the open interval, taking the quotient of one witness by its coincident rays also permits a version with distinct labels. The construction fixes the selected overlap. Auxiliary rays can have additional freedom.

**Upper limit.** Give each ray a unit vector. Orthogonality, normalization and squared overlap are polynomial constraints over the rationals, also in complex coordinates split into real and imaginary parts. Project to the overlap variable. By real quantifier elimination the image is semialgebraic over the rationals, and compactness makes it closed. A singleton must be algebraic.

**Construction.** Working over complex coordinates, enforce reality of a bounded variable $P(t)$ as follows. Construct $(-1,t,1)$, join to O and intersect the line at infinity to obtain $(-1,t,0)$. Join this point to the frame point $(0,-1,1)$ and intersect the horizontal axis to obtain $(-1,0,t)$. Require that ray perpendicular to $P(t)$. The equation is $t-\bar t=0$.

To pin any real algebraic $t$ of absolute value at most one, enforce its integer polynomial and isolate its root with rationals $a<t<b$ of width below two excluding every other real root. Use a second bounded real variable $s$ satisfying $s^2=(t-a)(b-t)$, with denominators cleared. The bound on $s$ is attainable because $b-a<2$. All computations use the preceding finite diagrams, with equality enforced by identifying final labels. Integer constants follow from addition and the frame. For an interior target $p$, take $t=\sqrt{\min(p,1-p)/\max(p,1-p)}$. The squared overlap of $P(t)$ with O or X yields $p$, choosing O for $p\ge1/2$. The endpoints use perpendicularity or equality.

**Stronger version.** If coincident labels are allowed, every closed semialgebraic subset of $[0,1]$ over the rationals is attainable as the set of possible squared overlaps. Such a set is a finite union of closed intervals $[l_j,u_j]$ with algebraic endpoints, including point intervals. Pin the endpoints as above. Use bounded real variables $a,b$ satisfying $a^2+b^2=1$. The point at infinity of the line from O to $(a,b,1)$ has squared overlap $p=a^2$ with X. Impose the single equation

$$\prod_j\left((p-l_j)(u_j-p)-s_j^2\right)=0$$

with bounded real $s_j$. Exactly the desired union is feasible. Four pairwise perpendicular rays in three dimensions realize the empty feasibility set. This last classification is a theoretical argument, not a claim of minimal puzzle size.

## 2. A finite list that almost forces a probability

Unlike Section 1, the bounds here apply to **all** normalized nonnegative shared tables under the named calibration. A separate construction certifies that the triples really can be drawn as perpendicular directions. We permit separate auxiliary labels to map to the same ray. Endpoint witnesses are for the labeled table, before imposing any unlisted identifications.

| Chosen depth | Complete triples | Lower limit | Upper limit |
|---:|---:|---:|---:|
| 5 | 810 | 15/32 | 17/32 |
| 8 | 4,242 | 127/256 | 129/256 |
| 10 | 12,792 | 511/1,024 | 513/1,024 |
| 12 | 42,618 | 2,047/4,096 | 2,049/4,096 |

The packaged `half.json` holds the depth-10 list and both derivations. It contains no directions. `geometry.py` generates and verifies all four sizes using only the standard library. `realization.py` independently constructs a numerical drawing as a check of the written geometry.

### The accounting argument

A test containing certain label S and label E forces E zero. Two tests $(Z,E,F)$ and $(X,Y,F)$ then imply $p(Z)=p(X)+p(Y)$. Thus a step from X to Z can only raise weight. Three triples implement a step. Two triples suffice for a complement.

Start with complementary targets Q and R. For each target separately, use a chain of increasing steps to compare a sibling with that target. Add them and complement the total. This gives a new weight at least $1-2p(Q)$. At each of the next $k-1$ levels compare the current label to a larger sibling, then sum them. The result is at least twice the old weight. Every weight is at most one. Therefore

$$1\ge 2^{k-1}(1-2p(Q)),\quad p(Q)\ge 1/2-2^{-k}.$$

The other target supplies the upper bound. To attain either endpoint, on a branch starting with value $v$ give the first sibling $\min(v,1-v)$. On later levels take equal siblings. A comparison can put the entire increase into its final step. Assign all leftover weights by complementation. The exact checker validates every entry of both tables. Convex mixtures fill the interval.

### The geometry behind the comparisons

Start with S on the vertical axis and Q, R mutually orthogonal, each of squared height one half. With the rational sequence $c_i$ in `schedule(k)` choose the first sibling of height $1/2-c_1$. The next incoming height is $c_1$. At later levels pair $c_i$ with $c_{i+1}-c_i$. These sibling heights strictly increase relative to the incoming ray and sum to at most one, ending at $c_k=1$. The addition and complement rules of [Reconstruction.md](Reconstruction.md) realize all non-comparison steps.

For an orthogonal pair with heights $0<a<b<1$ and $a+b\le1$, orient the rays toward S. Equatorial directions differ by the angle $\phi$ and the ratio of final to initial slopes is $R$, where

$$
-\cos\phi=\sqrt{\frac{ab}{(1-a)(1-b)}}=C,\qquad R=\sqrt{\frac{a(1-b)}{b(1-a)}} .
$$

Each turn through angle $\theta$ by projection multiplies the slope by $\cos\theta$. With $N$ equal turns the product is $\cos(\phi/N)^N$. The checker uses rational upper bounds on $C,R$ and $\phi\le(\pi/2)(1+C)<(11/7)(1+C)$ by convexity of arcsine. It selects $N\ge2$ so that

$$\cos(\phi/N)^N\ge 1-\phi^2/(2N)>R.$$

Keep the first $N-2$ steps and change the last two angles to $\phi/N\pm d$. Their product of cosines is $\cos^2(\phi/N)-\sin^2 d$. Varying $d$ reaches the exact required positive product by continuity. All steps now realize the comparison through the projection rule. Only the existence proof uses this geometry. The probability checker reads integer labels and triple equations.

**Why exact equality is still unavailable at finite size.** For finitely many real projective bases and unit vectors $s,u$ orthogonal, assign $p_\delta(v)=(v\cdot s)^2+2\delta(v\cdot s)(v\cdot u)$. This preserves every basis sum, every zero and the calibration. Strictly positive entries stay nonnegative for both sufficiently small signs of $\delta$. Choose $u$ in the target plane. Every nontrivial target then changes, even when its geometric overlap is uniquely forced. The complex version uses the real part of the cross term. This argument concerns the stated weight rules alone.

## Related work

Yu and Oh's 13 rays provide the frame. See also Li et al. on extensions of that set, Herrmann, Sokoli and Ziegler on arithmetic with cross products, Tarski–Seidenberg and elimination, and Hrushovski and Pitowsky on finite approximation. The specific examples are research constructions for this project. The broader literature may contain equivalent theorems.
