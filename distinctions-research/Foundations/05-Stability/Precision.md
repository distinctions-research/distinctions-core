# How many relationships buy a bit of probability?

*Distinctions · finite calibrated probability · research draft*

Suppose a measurement has three possible outcomes. A label always has the same probability, whichever measurement contains it. You know one label $S$ is certain. How many carefully chosen measurements suffice to pin another label $T$ to one half, within $\epsilon$?

Each listed triple must be realizable as an orthogonal basis of rays in real three-space, with $S=e_z$ and $T=(1,0,1)/\sqrt2$. The **inference** uses only nonnegative shared weights and the sum equations. No continuity of the weights and no formula for them are supplied. Auxiliary labels may coincide geometrically. Identifying coincident rays only strengthens the bounds. We count rows as generated, including any repetitions.

## 1. Results and costs

Write $N(\epsilon)$ for the least number of triples in this model. With exact sums, as $\epsilon\downarrow0$,

$$
\Omega(\log(1/\epsilon))\le N(\epsilon)
\le O(\log(1/\epsilon)\log\log(1/\epsilon)).
$$

The earlier construction in this project used $O(1/\epsilon)$ rows. The change comes from repeatedly reducing a **signed difference** while moving the residual to rays with exponentially small squared height. A shared comparison bounds all residuals. The construction below supplies certified intervals, with no claim that these intervals are tight.

| Construction | Depth | Rows | Certified radius about 1/2 | Maximum mass of the two upper proofs |
|---|---:|---:|---:|---:|
| Earlier comparison, prior packet | 10 | 12,792 | 0.0009765625 | — |
| Compact | 16 | 6,226 | 0.00146483 | $1.38\cdot10^7$ |
| Compact | 32 | 12,532 | $7.153\cdot10^{-7}$ | $9.02\cdot10^{11}$ |
| Compact | 64 | 25,270 | $8.527\cdot10^{-14}$ | $3.87\cdot10^{21}$ |
| Noise-aware | 24 | 25,095 | $7.153\cdot10^{-7}$ | $5.83\cdot10^9$ |
| Noise-aware | 32 | 42,385 | $2.794\cdot10^{-9}$ | $1.56\cdot10^{12}$ |

Mass means the sum of absolute coefficients of the triple equations after normalizing the target coefficient to one. For approximate sums the bound is radius plus $(\text{mass}+2)\eta$ if every row can err by $\eta$ and calibration remains exact. The second schedule achieves worst-case order $\sqrt\eta$ using $O(\log^2(1/\eta))$ rows. No collection of such triples can force $o(\sqrt\eta)$ uniformly. Constants in this explicit implementation are large.

### The lower bound on the row count

A finite list admits $p(v)=z^2+2b xz$ on its unit representatives for all sufficiently small positive and negative $b$. Each orthonormal basis sums to one, $S$ stays certain, and nonnegativity follows by finiteness since the perturbation vanishes at height zero. Thus the upper endpoint strictly exceeds $1/2$. Take an optimal basic solution, keeping independent equality rows including calibration. Its denominator is at most $3^{(m+1)/2}$ by Cramer's rule and Hadamard's determinant inequality for $m$ triples. A rational of this denominator strictly above $1/2$ differs by at least $1/(2\cdot 3^{(m+1)/2})$. This establishes the lower bound.

## 2. Three reusable comparisons

A triple containing $S$ forces its two equatorial partners to zero. If $x,y$ are orthogonal and $z$ is the direction of the projection of $S$ onto their plane, the triples

$$
(S,E,W),\qquad (z,E,F),\qquad(x,y,F)
$$

give $p(z)=p(x)+p(y)$. Here $E$ is equatorial in their plane and perpendicular to $z$, $F$ is normal to the plane and $W$ completes the first triple. We only use nonzero projections.

This gives a second operation. Project a positive-height ray $x$ onto a vertical plane through $S$, obtaining $z$. The plane spanned by $x,z$ for distinct rays contains the equatorial residual $x-(x\cdot z)z$ after normalization of $z$. Thus $z$ is the projection direction of $S$ into that plane. Complete $x$ to an orthogonal pair there and use the three triples. Then $p(x)\le p(z)$. For an unchanged ray one can keep two labels and use an equatorial second member in the same formula.

Finally, write $h(v)=v_z^2$ for a unit ray, and write $r(h)=\sqrt{(1-h)/h}$ for its horizontal length at vertical coordinate one. Turning the vertical plane by angle $\theta$ multiplies this slope by $\cos\theta$. To get from height $a$ to height $b>a$, with a signed azimuth change $\phi$ of magnitude at most $\pi$, it suffices that

$$
R=r(b)/r(a)\le\cos(\phi/N)^N,\qquad |\phi/N|<\pi/2.
$$

Begin with $N$ equal turns. Change the final two to $\phi/N\pm t$. Their product becomes $\cos^2(\phi/N)-\sin^2 t$, covering all required positive values before either cosine reaches zero. This compares the two weights using $3N$ rows. When $a\le b/2$, $R\le1/\sqrt2$, and $N=18$ suffices by $\cos(\phi/N)^N\ge 1-\pi^2/(2N)$.

## 3. The signed recursion

Let $U=(-1,0,1)/\sqrt2$. The two initial rows force $p(T)+p(U)=1$ using their equatorial common complement. For a ray $v=(x,y,z)$ introduce the signed combination

$$
D(v)=\tfrac14\left[p(x,y,z)-p(-x,y,z)+p(x,-y,z)-p(-x,-y,z)\right].
$$

We include all four reflected copies of every triple used in the recursion. Repeated members of the same reflection orbit are identified as appropriate for unoriented rays. Thus $D$ is odd under flipping $x$ or $z$, even under flipping $y$, and zero if $xz=0$. The signed terms on any included orbit of a basis sum to zero. In particular $D(T)=p(T)-1/2$.

Choose integer $K\ge4$. Begin at $v_0=T$ in the $xz$-plane. At stage $i=0,\ldots,K-1$ let $t=h(v_i)$ and

$$
n_i=\left\lceil\frac{K-i}{1+2i}\right\rceil.
$$

1. Replace $v_i,e_y$ by the orthogonal pair $(v_i\pm e_y)/\sqrt2$ in the same plane. Subtract the two bases with shared normal to get $D(v_i)=2D(w)$ for $w=(v_i+e_y)/\sqrt2$.
2. Let $T_b$ send a ray to the normalized projection of $e_b$ onto its perpendicular plane for $b=x,z$. The third member has zero $b$ coordinate. Thus $D(T_b w)=-D(w)$. Apply $T_x$ once followed by $n_i$ repetitions of $T_z$ then $T_x$. Write $f$ for the last ray. The odd number of sign changes gives $D(v_i)=-2D(f)$.
3. Project $f$ into the $xz$-plane, obtaining $v_{i+1}$. In the plane of $v_{i+1},e_y$ complete $f$ by an orthogonal sibling $u_i$. Subtract bases again to get $D(f)+D(u_i)=D(v_{i+1})$.

The resulting recurrence is

$$
D(v_i)=-2D(v_{i+1})+2D(u_i).
$$

### Why the discarded rays are small enough

Use $X,Y,Z$ for the squared coordinates. Each $T_x$ sends them to $(1-X, XY/(1-X), XZ/(1-X))$, with the analogous formula for $T_z$. Both preserve $XZ$, which equals $t(1-t)/4$ after the split. Just after the first $T_x$,

$$
X=(1+t)/2,\qquad Z=t(1-t)/(2(1+t))\le t/2.
$$

In a cycle, $T_z$ gives $X'=XZ/(1-Z)\le Z$ and $T_x$ then gives $X_{\rm new}=1-X'\ge1-t/2$, $Z_{\rm new}\le X'\le t/2$. The multiplier of $Y$ is

$$
\frac Z{1-Z}\frac{X'}{1-X'}\le t^2.
$$

Every stage has at least one cycle. At the end $X^2\ge1-t$ and $1-Y\ge X$. Therefore

$$
t'=h(v_{i+1})=\frac Z{1-Y}=\frac{t(1-t)}{4X(1-Y)}\le t/4,\qquad
h(u_i)=Yt'\le t^{2n_i}t'.
$$

From $t_i\le2^{-1-2i}$ and the choice of $n_i$, every $h(u_i)\le2^{-2K-3}$. The last planar height satisfies $t_K\le4^{-K}/2$. These conclusions hold for all the reflected copies.

## 4. One comparison for all the remaining errors

Take one common ray $B$ at height $H=4^{-K}$. By the 18-turn comparison each of the $4K+2$ terminal or discarded labels has weight at most $p(B)$. As $D$ contains two positive and two negative terms with coefficient magnitude $1/4$, each such $|D|$ is at most $p(B)/2$.

From a ray of height $h\le1/4$ choose an orthogonal sibling of height $(1+d)h$, $0<d\le1/4$. Its azimuth relative to the initial ray satisfies

$$
\cos\phi=-\sqrt{\frac{h(1+d)h}{(1-h)(1-(1+d)h)}}.
$$

The absolute cosine is at most $\sqrt{5/33}<0.4$, so $|\phi|<2.2$. Compare the original weight to the sibling's using slope ratio at most $(1+d)^{-1/2}$. For the compact schedule $d=1/4$, 25 turns suffice since $1-2.2^2/50>1/\sqrt{1.25}$. Add the orthogonal pair by projection. The new height is $(2+d)h$, and its weight is at least twice that of the original.

After $L$ such steps, stopping at the first height above $1/4$, the final weight is at most one. Hence $p(B)\le2^{-L}$. Unroll Section 3 to obtain

$$
|p(T)-1/2|\le \left(2^K+\sum_{i=0}^{K-1}2^{i+1}\right)2^{-L-1}
=\frac{3\cdot2^K-2}{2^{L+1}}=:E_K.
$$

For the compact schedule $L=K\log(4)/\log(9/4)+O(1)$, so the exponent in the error decreases by about $0.7095$ bits per stage. The number of rows is

$$
2+4\sum_{i=0}^{K-1}(5+2n_i)+54(4K+2)+78L=O(K\log K).
$$

This proves the claimed upper bound. A choice $K$ proportional to $\log(1/\epsilon)$ suffices.

**Where the extra logarithm enters.** Within this particular recursion, requiring every discarded height to be at most $2^{-K}$ already forces $\Omega(K\log K)$ cycles. Indeed $t'\ge t(1-t)/4$, so $t_i\ge 4^{-i}/6$ by $\prod_{j<i}(1-t_j)\ge1-\sum_j t_j\ge1/3$. Just after the first flip $Y=(1-t)/(2(1+t))\ge1/6$. Each later cycle multiplies it by at least $t^2/64$, since $Z,X'\ge t(1-t)/4\ge t/8$. Consequently $h(u_i)\ge(t/48)(t^2/64)^{n_i}$. For $i\le K/4$ this forces $n_i=\Omega(K/(i+1))$ for sufficiently large $K$. An improvement needs a change to the proof or a way to control those discarded terms collectively. This lower bound does not apply to all possible lists.

## 5. Fewer equations and more fragile inference

**A lower bound on proof mass.** Let $A$ be the incidence matrix. Take any upper certificate $A^\top y+\beta e_S\ge e_T$ with $a=\sum y_j$ and $a+\beta=1/2+\epsilon$. Replace each unit label by its rank-one projector and sum with these nonnegative slack coefficients. Each triple resolves the identity, hence

$$
a I+\beta P_S-P_T\succeq0.
$$

Its $xz$ minor has diagonal entries $a-1/2,\epsilon$ and off-diagonal $-1/2$. Its determinant proves

$$
\sum |y_j|\ge a\ge\frac12+\frac1{4\epsilon}.
$$

The same argument holds at $U$. This uses the drawing to constrain the possible algebraic proofs. With independent deterministic residual budgets $|(Ap)_j-1|\le\eta$, applying a given upper certificate costs an extra $\|y\|_1\eta$. The lower bound on $T$ uses the upper certificate at $U$ and $p(T)+p(U)\ge1-2\eta$ from the initial two triples. This explains the two additional units of error in Section 1. One may always intersect with the known probability range.

**A noise-aware schedule.** At comparison step $j=0,1,\ldots$ take

$$
D_j=\min(K,(j+2)^2),\qquad d_j=1/D_j,\qquad N_j=6D_j.
$$

The comparison works since $1-1/\sqrt{1+d}\ge d/2.4$ for $0<d\le1/4$, while $2.2^2/(2N_j)<d_j/2.4$. Replace $78L$ by $\sum_{j<L}3(N_j+1)$. There are at most $2K$ steps and $\sum_{j<L}d_j\le \sum_{j\ge0}(j+2)^{-2}+2$. Since the product of height factors is $2^L\prod(1+d_j/2)$ with the last product bounded above and below by constants, $L=2K-O(1)$. We get $O(K^2)$ rows and $E_K=O(2^{-K})$.

For completeness, the certificate mass is $O(2^K)$. Before dividing by four, the reflected rows cost at most a constant times $\sum_i 2^i(1+n_i)=O(2^K)$ because $n_i\le K-i$. The fixed-length comparisons to $B$ have total coefficient mass $O(2^K)$ by the same geometric series. In the doubling proof, the coefficient on the next label halves at every step. Thus the cost there is at most a constant times $2^K\sum_j2^{-j}(1+(j+2)^2)=O(2^K)$. The final cap and initial comparisons fit the same bound. This matches the mass lower bound in order for the noise-aware family.

With $K$ within a constant of $\log_2(1/\sqrt\eta)$, the radius is $O(2^{-K}+2^K\eta)=O(\sqrt\eta)$. This rate uses exact calibration and exact incidence, with adversarial errors only in the triple sums. It is not a sampling theorem, and it does not address angular misalignment of the apparatus.

**Intrinsic floor, even with all bases.** For $0<\eta<1$ use the squared projections onto either of the two unit directions $\sqrt{1-\eta}\,e_z\pm\sqrt\eta\,e_x$. Change the weight at $S$ to one and every equatorial weight to zero. Each basis through $S$ now sums exactly to one. Every other basis loses at most $\eta$ since the squared projections of $e_x$ sum to one. Both assignments have the same exact calibration and the target values

$$
p_\pm(T)=1/2\pm\sqrt{\eta(1-\eta)}.
$$

This proves the lower bound on any uniform inference rule. The apparent square root has a simple source. A small angular tilt costs quadratically at the calibrated pole and changes the diagonal measurement to first order.

## 6. Reproduction

The [stored table](half32.json) carries two lists of signed rational multipliers. Each aggregate after substituting $p(S)=1$ dominates four times the indicated target with all other coefficients nonnegative. [precision.py](precision.py) checks this directly by exact rational arithmetic. It needs no optimization package. The comparison with the previous 12,792-row system uses its published-in-packet interval $[511/1024,513/1024]$. At 12,532 rows the certified radius is smaller by a factor of approximately 1,365. This is an improvement to the earlier construction, with no claim of a record across the literature.

[Drawing code](drawing.py) constructs all vectors and checks directions, lengths and orthogonality at high precision. This is a numerical check of the exact geometric argument in Sections 2–4. It does not certify symbolic coordinates. Counting equations leaves out the precision needed to lay out nearly coinciding directions.

For the constructive finite Gleason setting see Hrushovski and Pitowsky. Our count concerns a single calibrated half-probability and a chosen list of complete bases. Approximating every state, reconstructing angles from incidence, and minimizing the bit length of a drawing are different problems.
