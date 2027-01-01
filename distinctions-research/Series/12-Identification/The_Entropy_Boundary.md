<!-- part ENTROPY    /    OBSERVER CAPACITY -->

# A flat boundary in the entropy cone

**When does a finite group of observations recover the unrestricted price exactly?** In the 30-reader example of *Small networks and the entropy cone*, there is an entire region where groups of 360 elementary jobs suffice. Move across its boundary by an arbitrarily small amount and every fixed group limit eventually has unbounded relative error in the excess price.

Use the same graph with its two edge parameters independently adjustable. For $0\le z\le1$ and $x\ge0$ the job volume and optimal asymptotic public price per batch are

$$
N=240+34z+43x,\qquad
B_w=210+29z+38x+D_w(z,x).
$$

Here $w$ is the size limit in elementary jobs of a common partition seen by all readers, $w=\infty$ means unrestricted, and $D_w\ge0$. Our first result is the exact zero set, for every $w\ge360$ including infinity,

$$
\boxed{D_w(z,x)=0\quad\Longleftrightarrow\quad x\ge2z.}
$$

At every point $0<z<1$ on the boundary, the unrestricted curve in the transverse direction is differentiable with derivative zero. Every sufficiently large finite group limit leaves a strictly positive one-sided slope. We bound its size as a function of $w$ and show that the unrestricted curve is non-semialgebraic there.

Finally we reduce the unresolved logarithmic exponent on the original diagonal $x=z$ to a quantitative four-variable information inequality. This reduction explains why improving a bound in one transverse direction does not immediately give the same result at the corner.

*Notes.* Binary logarithms throughout. The graph, conventions and imported estimates are reproduced or specified in §1. The archive includes the earlier proof and code. There is no assertion of minimality for 360.

<!-- page -->

## 1. The four-variable test

A job $ij$ is owned by reader $j$ and wanted by reader $i$. A common sender broadcasts a fixed-length answer to all readers. At a fixed message outgoing job lists must be functions of incoming lists. The file Boundary.csv gives edge multiplicities at $(0,0),(1,0),(0,1)$. Extend affinely, rounding at large scale. The loss from the upper bound $5T+15$ on saving is $D_w$, with $T=3+z+x$.

The 30-reader graph tests the following desired entropies $h(z,x)$ on four variables.

| Subsets | Target entropy |
|---|---:|
| $A,B$ separately | $3$ |
| $C,D$ separately | $2+x$ |
| $AB$ | $3+z$ |
| $AC,AD,BC,BD$ | $3+x$ |
| $CD$, every triple and the full set | $T$ |

We use three facts from *Small networks and the entropy cone*. Sections 1–2.3 give convexity and positive homogeneity of the deficit in the entire edge list. In particular $D_w$ is convex in $(z,x)$. Without grouping it is comparable within absolute factors to $\operatorname{dist}_\infty(h,\mathcal E_4)$, where $\mathcal E_4$ is the closed cone of almost entropic vectors. Exact binary linear realizations of the targets give zero deficit on the corresponding integral batch by §2.3 there.

Sections 3–3.2 give, for $y=2z-x>0$,

$$
D_w\ge\frac{y}{30+48\lceil\log(2w+1)\rceil},\qquad
D_\infty\ge\frac{y}{30+48\lceil\log(1+2T/y)\rceil}.
$$

These arguments use the linear scores $j=2z-x$, $g=0$ on the aggregate capacities. Both identities hold throughout the plane by linearity. The limit without grouping lower bounds every restricted deficit.

<!-- page -->

## 2. A linear code up to the boundary

Start with integral dimensions. Use a shared space of dimension $3-z$ and independent private spaces of dimension $z$ for each of $A,B$. Let $A,B$ see the shared space and their respective private spaces. Independently introduce $x$ bits $X$. Let $C,D$ see two subspaces of dimension two inside the shared space whose sum covers it. Additionally give $C$ the bits $X$, and give $D$ the sum of $X$ and a linear embedding of the two private words into $x$ coordinates. This is possible for $x\ge2z$.

These records have the desired ranks. In particular $CD$ recovers both private words by subtraction, while adding either short record to $AB$ reveals $X$. The intermediate pairs have rank $3+x$ because the independent $X$ masks any undisclosed private bits. Scaling all dimensions handles rational parameters.

### Why the observation limit is uniform

Use the two integral points $(0,0),(1,2)$ with volumes 240 and 360. Their convex mixtures cover the boundary. The remaining direction increases $x$ alone. The capacity increment is a nonnegative integer list of size 43 per unit increase. Its entropy increment is realized by $C=D=X$ for one independent bit, $A,B$ constant. The same indexing construction applies with all three-bit keys now of length zero. This gives a 43-job group with zero deficit.

Every list on the stated side is a nonnegative combination of these three lists. Concatenating groups and taking limits gives $D_{360}=0$. The lower bounds in §1 exclude every point on the other side.

On the more distant side $x<z$, a simpler obstruction applies. The profile violates $H(AC)+H(AD)\ge H(A)+H(ACD)$ by $z-x$. The two upper estimates with error $3D_\infty$ and two lower estimates with error $D_\infty$ from the earlier §2.2 yield $D_w\ge(z-x)/8$.

<!-- page -->

## 3. Every interior boundary point is nonalgebraic

Fix $0<a<1$ and $0<z\le1-a$. Put $0<y=2z-x\le 2z/3$ and $s=\min(w,1/y)$. For sufficiently large $s$, with constants allowed to depend on $a$,

$$
\boxed{c\,y/\log s\le D_w(z,2z-y)
\le C_a\,y\log\log s/\log s.}
$$

The lower bound is §1. For the upper choose $\lambda=\min(a,1/2)$, $t=y/(2\lambda)$, $u=(z-3y/2)/(1-\lambda)$. Then $0\le u\le1$ and

$$
(z,2z-y)=\lambda(3t,4t)+(1-\lambda)(u,2u).
$$

The second point is free of deficit. For the first we import the induced-matching estimate of the earlier §§4–5,

$$
D_w(3t,4t)\le C t\log\log s'/\log s',
\qquad s'=\min(w,1/t).
$$

As $s'$ and $s$ are comparable, convexity proves the claim.

### Crossing the line

Hold $z\in(0,1)$ fixed. At $w=\infty$ the excess divided by $y$ tends to zero but dominates every positive power of $y$. If a nonzero polynomial vanished along the curve, substitute $D_\infty=yv$ and take the lowest total degree, then the lowest exponent of $v$ there. Its term dominates, a contradiction. The same argument rules out finitely many polynomial tests describing the graph locally, since at every point at least one nonzero test must vanish or the graph would contain an open disk.

For fixed finite $w$, the finite group frequency program makes the curve piecewise linear. For large $w$ its initial positive slope lies between $c/\log w$ and $C_a\log\log w/\log w$. Thus the ratio to the unrestricted excess diverges at fixed $w$, even though the total prices converge to the same value.

<!-- page -->

## 4. What controls the corner?

The original line $z=x=t$ sits outside the wedge treated in §3. Its known unrestricted estimates still range from order $t/\log(1/t)$ to order $t/\sqrt{\log(1/t)}$. We give an equivalent extremal question in four variables. Entropies in this section are coordinates of an almost entropic profile invariant under interchange of $A,B$ and separately of $C,D$.

Write $T'=H(ABCD)$, $u=H(B\mid A)$ and let $R$ be the following sum of nonnegative quantities,

$$
\begin{aligned}
R={}&\sum_{j=C,D}\big[I(A;j\mid B)+I(B;j\mid A)\big]\\
&+I(C;D\mid A)+I(C;D\mid B)\\
&+H(AB\mid CD)+H(D\mid ABC)+H(C\mid ABD).
\end{aligned}
$$

Let $\psi(v)$ minimize $R$ under $T'\le1$ and $u=v$ for $0\le v\le1/2$. This is feasible using independent private words for $A,B$. Define $D(t)=D_\infty(t,t)$.

**Proposition.** At sufficiently small positive $t$,

$$
c\,\psi(t/12)\le D(t)\le C\,\psi(4t).
$$

For the first bound a closest point in the cone can be symmetrized, preserving its distance bound. By §1 it has $u=t+O(D(t))$, $T'=3+2t+O(D(t))$ and $R=O(D(t))$, since the target has $R=0$. The known upper estimate gives $D(t)=o(t)$. Scaling the profile by $(t/12)/u$ places it inside the normalized region and proves the first bound.

The second bound requires restoring the individual entropies. This is the step that permits just one penalty $R$ instead of the full distance to a prescribed point.

<!-- page -->

## 4.1. Restoring the marginals

Take a minimizer at $4t$ and divide it by four. Thus $u=t$, $T'\le1/4$. Write $a=H(A)$, $c'=H(C)$, $q=H(C\mid A)$ and $s=T'-a$. The terms of $R$ imply

$$
s=t+q+O(R),\qquad s=2q+O(R).
$$

Indeed $H(ABC)$ is within $R$ of $T'$ and $I(B;C\mid A)\le R$. Likewise $H(ACD)$ is within $R$ of $T'$ by the $CD$ condition, and $I(C;D\mid A)\le R$. Hence $q=t+O(R)$, $s=2t+O(R)$ and all large sets have entropy within $R$ of $T'$.

Add independent common information of size $p=1-t-a+c'$ on each of $ABC$ and $ABD$, and size $b=1+2t+a-2c'$ on all four variables. Both sizes are nonnegative for small $t$. These operations are addition in the closed entropy cone. Every set containing $A$ or $B$, and also $CD$, gains $2p+b=3-a$. Each short singleton gains $p+b=2+t-c'$. The new profile is within $O(R)$ of $h(t,t)$. Section 1 proves the second bound.

### An equivalent exponent problem

For $0<\alpha\le1$, the estimate $D(t)=\Theta(t/\log^\alpha(1/t))$ is equivalent to the same order for $\psi(t)$ by the two comparisons at rescaled arguments. Equivalently for integer $k\to\infty$, the least nonnegative constant $L_k$ in

$$
u\le 2^{-k}T'+L_k R
$$

on symmetric profiles must be $\Theta(k^\alpha)$. The existing estimates imply $c\sqrt k\le L_k\le Ck$. We give the two implications next.

<!-- page -->

## 4.2. Turning the exponent into a penalty

For a normalized symmetric profile, $H(A)=H(B)\ge u$ and $H(AB)=H(A)+u$ imply $u\le1/2$. Thus the original interval suffices.

By homogeneity we may maximize $(u-2^{-k})/R$ on profiles with $T'=1$, ignoring nonpositive numerators. More generally any profile with $T'\le1$ and positive numerator gives a lower bound for $L_k$ by this ratio.

Suppose $\psi(v)\asymp v/\log^\alpha(1/v)$ near zero. Taking $v=2^{1-k}$ yields $L_k\gtrsim k^\alpha$. For the upper bound take $u>2^{-k}$. When $u$ is small use the assumed lower bound for $R\ge\psi(u)$. For larger $u$, scaling down to a fixed small argument gives a uniform lower bound on $R/u$. Hence $L_k\lesssim k^\alpha$.

Conversely assume $L_k\asymp k^\alpha$. Using $k=\lceil\log(2/v)\rceil$ in the inequality gives $\psi(v)\gtrsim v/\log^\alpha(1/v)$. To bound $\psi$ above, take $k=\lfloor\log(1/v)\rfloor$. Some normalized profile then satisfies $u>2^{-k}\ge v$ and $R/u\lesssim k^{-\alpha}$ by the definition of the least constant. Scale it down to $u=v$.

The identical one-sided arguments give the stated range for $L_k$ from the prior bounds. Here the two conditional mutual informations involving $C,D$ are essential to the reduction as written. Dropping them loses the equation $s=2q+O(R)$ and allows the tilted construction from §3.

*Notes.* The exponent is unresolved. The next target is either a stronger inequality for this particular sum of errors or a construction satisfying all nine small-error conditions at once. The reduction supplies no new numerical exponent on the original diagonal.
