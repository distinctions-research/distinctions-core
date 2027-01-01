# How a geometry can emerge

*Third investigation · Distinctions · 18 December 2026*

There are two independent routes here. One uses a rule about pooling two objects and produces round geometry. The other uses a network of exclusions and reconstructs a three-dimensional projective geometry with calibrated probabilities. [Finite geometry](Finite_Geometry.md) tests exactly how much of that second route survives on small networks.

These are mathematical arguments for review, with assumptions spelled out. The general proofs have not been checked in Lean. No priority claim is intended.

## 1. A binary observer and the shape of an object

A pure label $a$ names a preparation and a yes/no test. Its response profile is the row $r_a(j)$ of probabilities of yes at all tests $j$. Equal rows are the same object. Assume a finite-dimensional span of rows and compactness of the pure rows in the sup norm, so limits of attainable pure profiles are attainable. Mixtures average the rows. The numbers can be supplied by the matching rule in [Probability.md](Probability.md) when it gives a unique answer, or taken as measured ideal responses.

**Sharpness and opposites.** Require $r_a(a)=1$. Every $a$ has an opposite $\bar a$. Opposite preparations average to the same fair row at every test. In centered notation $v_a=2r_a-\mathbf 1$ this gives $v_{\bar a}=-v_a$, $v_a(a)=1$, $\|v_a\|_\infty=1$.

**Pooling rule.** Take any two pure preparations with nonzero centered average. There is a binary experiment $c$ such that

1. their equal mixture can be reproduced by a lottery over $c,\bar c$,
2. this same test $c$ gives the same probability on the two original preparations.

Equivalently, $(v_a+v_b)/2=\lambda v_c$ for some nonzero signed $\lambda$, and $v_a(c)=v_b(c)$. No angle, dimension of a sphere, or symmetry of $r_a(b)$ and $r_b(a)$ enters this rule. The second condition is substantive. It says the new test has actually forgotten which constituent was supplied. At the fair center the first condition is automatic and we do not impose the second.

**Theorem.** The convex state space of the profiles is a Euclidean ball in its affine span. The pure profiles are its entire boundary sphere, in the sense of relative boundary. For a suitable inner product,

$$r_a(b)=\frac{1+\langle v_a,v_b\rangle}{2}.$$

In particular, reciprocity follows from the pooling rule. The dimension is free. Only dimension three gives the usual complex qubit ball.

### Proof

Let $V$ be the span of the centered profiles with its inherited sup norm. Any nonzero sum of two available unit directions, after normalization, is again available. Opposite directions are available too. In the plane of any two linearly independent available directions, take an auxiliary drawing of angles. Normalizing the sum of two unit vectors inserts a direction strictly between them on the shorter arc. It need not bisect the drawing angle. Repeating this operation fills the arc densely. Indeed, for intervals of angular width between $\delta>0$ and any fixed width below $\pi$, compactness and continuity give a positive minimum distance from the inserted direction to either endpoint. A nested sequence of intervals thus has widths tending to zero. Include both opposites and use closedness. Every norm-unit vector in the plane is available.

An induction on finite linear combinations now gives the entire unit sphere of $V$. Combine the previous partial sum and the next vector in their plane. The collinear case uses opposites. This also identifies the mixed state space as the entire unit ball.

In a two-dimensional section, take any noncentral chord with endpoints $x,y$ and midpoint $m$. The selected evaluation $f(v)=v(c)$ has norm one on the section since $v_c$ or its negative lies in it. Orient the sign of $f$ to achieve $f(m)=\|m\|$. By the second pooling condition $f(x-y)=0$.

Fix a chord direction $d$ for which the unit disk has no boundary segment parallel to $d$. A norm-one functional $\ell$ annihilating $d$ has a unique positive contact point $z$. Every norm-one functional annihilating $d$ is $\pm\ell$. Every chord parallel to $d$ therefore has midpoint $\ell(m)z$. The formula also holds for central chords. The linear map $v\mapsto 2\ell(v)z-v$ reflects each such chord through its midpoint, hence preserves the disk.

There are at most countably many excluded directions, since the relative interiors of maximal boundary segments occupy disjoint open angular intervals. The allowed directions are dense. In any auxiliary plane coordinates let $\Sigma$ be the covariance of the uniform measure on the disk. It is positive definite. Any linear disk symmetry $R$ satisfies $R\Sigma R^\top=\Sigma$, so these chord reflections are ordinary orthogonal reflections in the metric $\Sigma^{-1}$. Their negative eigendirections range over a dense set. By continuity all reflections preserve the disk. The disk is round in this metric up to scale.

Every two-dimensional section is Euclidean. Thus the parallelogram identity holds throughout $V$, and polarization gives the inner product. In dimension one the conclusion is immediate. Evaluation at $b$ is a norm-one functional taking value one at $v_b$. Equality in Cauchy–Schwarz identifies it with inner product against $v_b$. Undo the centering. ∎

**What would break it?** Use the unit sphere of $\ell^4$ in the plane, with centered responses $v_a(b)=\sum_i a_i b_i^3$. Hölder gives the probability range. Opposites cancel and the response norm is exactly the $\ell^4$ norm. Every mixture can be represented on a diameter, but the chosen test need not forget the constituent. For $a=(1,0)$ and $b=(2^{-1/4},2^{-1/4})$ the support functional at the normalized sum gives unequal scores on $a$ and $b$. Reciprocity fails. Recompression alone does not suffice.

**A consequence for recursion.** Finitely many pure rows with two independent directions cannot satisfy even exact normalized-sum closure. Repeated subdivision strictly inserts new directions. A finite observer needs a cutoff or approximation. This also suggests measuring how much an abstraction leaks about its constituents.

## 2. A world given by exclusions

This route starts again. Let $X$ be a set with one symmetric irreflexive relation $\perp$. Its meaning is that two named outcomes exclude one another. The following are hypotheses on this relation, each carrying real mathematical content.

1. Every pair of different points has exactly one common neighbor. Call the neighborhood of $z$ the line $L_z$. Require at least three points per line and a quadrangle, four points with no three on a line.
2. Pappus holds. Put three points $A,B,C$ on a line and $a,b,c$ on another. The intersections of $Ab$ with $aB$, $Ac$ with $aC$, and $Bc$ with $bC$ are collinear whenever the construction is defined.
3. Choose a projective coordinate frame. Using the usual incidence constructions for addition and multiplication, require that $-1$ is not a square, that every nonzero number is a square or a negative square, and that the sum of two nonzero squares is a nonzero square. These are rules about the results of joins and meets. The construction is given in [Finite_Geometry.md](Finite_Geometry.md). They impose an ordered field in which positive square roots exist. The condition is independent of the chosen frame.

**What is being assumed?** The first two clauses are strong incidence axioms. The third selects a real type of geometry and is not a theorem about arbitrary exclusions. It excludes the complex coordinate field. There is no initial list of lengths, numerical transition probabilities, real continuum, Archimedean axiom or continuity axiom on the probabilities.

### 2.1 From a graph to coordinates

Distinct $z$ give distinct $L_z$, since any two points on such a line have a unique common neighbor. Two points have one joining line, two lines have one intersection by the same rule on their naming points. The assignment $z\leftrightarrow L_z$ is an incidence-reversing involution with no self-incident points. Thus we have a projective plane and a polarity.

Use the classical coordinatization theorem for Pappian planes and the fundamental theorem of projective geometry. This is $PG(2,F)$ for a commutative field $F$, with the polarity induced by an invertible semilinear map to the dual. The field automorphism squares to the identity because the polarity does. Under clause 3, positive elements are precisely the nonzero squares. Every automorphism preserves their order. An order-preserving involution is the identity, since moving an element strictly up or down contradicts returning on the second step.

Hence the form is bilinear, symmetric up to scale. The alternating possibility gives self-incident points and is excluded. Diagonalize the anisotropic symmetric form. Opposite signs on two diagonal entries would permit a nonzero zero of the form by taking a square root. After a common sign and a rescaling of coordinates it becomes the ordinary dot product. Exclusions are exactly orthogonality of rays in $F^3$.

Conversely every such field with the dot product realizes the hypotheses. The observer selects a class of coordinatizations. It has not specified which field the world uses.

### 2.2 The calibrated probability is forced

Every triangle of pairwise exclusive points is now a complete test. Require nonnegative real weights shared across tests, with sum one per test, and calibrate a ray $s$ to one. Equivalently use the matching bounds of [Probability.md](Probability.md). For unit representatives write $h(x)=(s\cdot x)^2$. If $F$ contains infinitesimals, write $\operatorname{st}(a)$ for the real cut $\sup\{r\in\mathbb Q:r\le a\}$ on bounded elements. It respects sums and products there by rational approximation.

**Theorem.** The only calibrated weights are $p_s(x)=\operatorname{st}(h(x))$. The real case is the pure-state conclusion of Gleason's theorem. The following proof uses projections and a binary recursion. It works also for fields with positive square roots without assuming that all real numbers exist in the field.

**Projection rule.** Every ray perpendicular to $s$ has weight zero. Orthogonally projecting $x$ to a plane containing $s$, when the result is nonzero, can only increase its weight. Indeed, let the result be the ray $y$ and the normal to that plane be $e$. In the plane spanned by $y,e$, two orthogonal pairs $y,e$ and $x,g$ have equal total weight by adding the same normal to both. Thus $p(y)=p(x)+p(g)$. The zero term $p(e)$ disappeared.

**Comparison rule.** If $h(y)-h(x)\ge\delta>0$ for an ordinary positive rational $\delta$, then $p(y)\ge p(x)$. The cases $h(x)=0$ or $h(y)=1$ are immediate. Represent a ray away from the equator and pole by $s+r u$, with $u$ an equatorial unit direction and $r=\sqrt{(1-h)/h}$. Projection to the plane of $s$ and $v$ replaces the slope by $r(u\cdot v)$ in direction $v$.

Turn the direction of $x$ toward that of $y$ by two arcs with nonnegative endpoint dot products. An intermediate equatorial direction perpendicular to the start can be signed to give nonnegative dot with the finish. Bisect each step using its normalized sum. A step of dot $c\ge0$ becomes two of dot $c'=\sqrt{(1+c)/2}$, and $1-c'\le(1-c)/3$. After $m$ subdivisions the product of the dots is at least $1-2(2/3)^m$. This algebra works over $F$. Meanwhile

$$
(r_y/r_x)^2=1-\frac{h(y)-h(x)}{h(y)(1-h(x))}\le1-\delta .
$$

Take sufficiently many ordinary steps so the final slope is at least $r_y$. An out-and-back pair of projections multiplies the slope by any desired number in $[0,1]$ by choosing the intermediate dot to be its square root. Reach $y$ exactly. Each step respects the projection rule.

**Addition rule.** Given a ray of height $a$, choose an orthogonal sibling of height $b$ for any $0\le b\le1-a$. In the perpendicular plane, the projection of $s$ has squared length $1-a$ so the sibling exists by square roots. The projection of $s$ onto the plane of the two siblings, provided $a+b>0$, has height $a+b$ and weight the sum. Its partner in that plane is equatorial. The special case of a complementary ray of height $1-a$ gives weight $1-p(x)$.

**Binary recursion.** Fix rational $0<\delta<1$. Set $t=h(x)$. If $t\le\delta$, the deficit $\operatorname{st}(t)-p(x)$ is at most $\delta$. Otherwise take one of two steps.

* If $2t-\delta\le1$, choose an orthogonal sibling of height $t-\delta$. Its weight is at most $p(x)$ by comparison. The sum ray $y$ has height $2t-\delta$ and $p(x)\ge p(y)/2$.
* If $2t-\delta>1$, take the complement of $x$ and its orthogonal sibling of height $1-t+\delta$. Now that sibling has at least the complement's weight. Complement their sum. The resulting ray $y$ has height $2t-\delta-1$ and $p(x)\ge(1+p(y))/2$.

In either case the deficit is at most $\delta/2$ plus half the new deficit. Its supremum $D$ therefore obeys $D\le\max(\delta,\delta/2+D/2)$, giving $D\le\delta$. Let $\delta$ decrease to zero. Applying the result to complements gives the reverse inequality. Existence follows by summing squared projections on any orthonormal triple and taking standard parts. ∎

**Finite resource bound.** In the bisection argument one actually has $1-c_m\le2/4^m$. Indeed the ratio $4(1-c_{j+1})/(1-c_j)=2/(1+c_{j+1})\le1+(1-c_{j+1})$ for nontrivial steps. Their product is at most $1/(1-\sum_{j\ge1}3^{-j})=2$, with zero-length steps trivial. Thus a comparison with gap $\delta$ takes $O(1/\delta)$ projections. For a desired rational precision $\epsilon\in(0,1)$ use $\delta_i=\epsilon\,2^{\lfloor i/2\rfloor}/4$ at depth $i$ starting at zero. Stop after $L=\lceil\log_2(2/\epsilon)\rceil$ steps or on the small-height branch. The weighted accumulated slacks sum to at most $3\epsilon/8$, with a terminal error at depth $L$ of at most $\epsilon/2$. For an earlier small-height stop the entire terminal error is covered by the remaining geometric sum of slacks. Both sides together cost $O(1/\epsilon)$ triples. This is an upper bound, with no assertion of optimality. The independent explicit half-probability construction uses a different schedule.

### 2.3 What the observer gets back

The relation has produced an operational response row for each calibrated preparation. Define the distance between two such rows by the largest absolute response difference on any single test label. Passing to standard parts of unit representatives gives ordinary real unit vectors $\hat x,\hat y$. The available real directions are dense, since rational directions and their normalizations are available. Consequently

$$
\begin{aligned}
d(x,y)&=\sup_z|p_x(z)-p_y(z)|\\
&=\|\hat x\hat x^\top-\hat y\hat y^\top\|_{\rm op}\\
&=\sqrt{1-p_x(y)} .
\end{aligned}
$$

The last equality follows from the two nonzero eigenvalues of the difference of projectors in the nonparallel case. The trace is zero and the sum of squared eigenvalues is $2(1-p_x(y))$.

**Operational identity removes infinitesimals.** Distance zero identifies exactly the rays whose standard directions agree up to sign. The metric completion of that quotient is the real projective plane with its projection distance, whether the original field was the countable field of constructible real numbers, the reals, or a non-Archimedean Euclidean ordered field. The same distance is Euclidean after mapping a unit representative to $\hat x\hat x^\top/\sqrt2$ with the Frobenius norm.

This observer uses calibrated probabilities. An observer allowed to read exact incidence symbolically may distinguish pairs that these rows merge. The completion adds ideal limits. The proof does not say nature supplies every limit or choose a complex physical Hilbert space.

## 3. A countable route to all states

There is another result when the field contains all real algebraic numbers and we restrict attention to their rays. Take the countable set of all rays with real algebraic coordinates, or all complex rays with algebraic real and imaginary parts. Give every orthonormal basis its normalization equation. Any nonnegative normalized real assignment on this set extends uniquely to a density-matrix assignment on the full corresponding real or complex space in dimension three.

**Proof.** In the compact product $[0,1]$ over all rays, impose all basis equations and all prescribed values on algebraic rays. Consider a finite subsystem. Its finitely many rays can be realized with algebraic coordinates while fixing the named algebraic ones. Indeed the unit and orthogonality constraints are polynomial over the real algebraic numbers and have a real solution. Transfer for real closed fields gives an algebraic solution. Use pairs of real variables in the complex case. Only the incidence constraints are transferred, never the given real probabilities. Pull back the prescribed assignment along this finite realization. Compactness supplies a global solution. Gleason gives a density matrix. Values on the axes and normalized pair sums determine every real entry. In the complex case include the pair sums with relative phase $i$ to fix imaginary parts. This proves uniqueness. ∎

The shape of the incidence table was specified in this route. Density by itself would not justify the extension of arbitrary assignments. Finite realizability over the algebraic numbers is doing the extra work.

## Sources and provenance

The graph-to-field step uses classical projective geometry, including these notes on Pappus and coordinates and the fundamental theorem for polarities. See Vetterlein on orthosets for related reconstruction work with different hypotheses.

The projection comparison is related to Piron's lemma in Cooke, Keane and Moran. See Gleason and Hrushovski and Pitowsky for the classical theorem and finite approximation program. For binary state spaces see Niestegge and transition probabilities and self-duality. The arguments here synthesize these ideas with the project's observer criteria.
