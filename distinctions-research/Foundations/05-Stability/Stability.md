# What survives imperfect pooling?

*Distinctions · approximate emergence · research draft for mathematical review*

A room full of observers can almost agree that two descriptions are interchangeable. A subsequent experiment can still subtract those descriptions and magnify the remainder. This distinction between preparing an object and amplifying a contrast determines which version of approximate emergence is true.

## 1. The result

Each label $i$ is both a preparation and a binary test. Write $v_i(j)=2P_i(j)-1$ and $e_j(x)=x(j)$. Use the response norm $\|x\|=\sup_j |e_j(x)|$. Thus a unit of probability error counts as two units of response error. Assume sharpness $v_i(i)=1$, a compact set of pure rows $D$ with $-D=D$, and the usual linear mixing of response rows. The inherited norm of every $e_j$ is one. We use finite sums, allowing arbitrary finite support. The original finite-dimensional setting suffices.

For every pair $x,y$ of pure rows with $m=(x+y)/2\ne 0$ require a single label $k$ and $\lambda\in[-1,1]$ for which

$$
\|m-\lambda v_k\|\le\varepsilon,\qquad
|e_k((x-y)/2)|\le\ell.
$$

The first error measures how well a lottery between two opposites reproduces the mixture. The second measures how well **that very same test** forgets the input, in ordinary probability units. At zero midpoint only reproduction is required and is automatic. A pairing of opposite preparations does not assume that their tests are negatives.

Write $K_{ij}=e_j(v_i)$, $w_c=\sum_i c_i v_i$, $M_c=\sum_i|c_i|$ and $Q(c)=c^\top Kc$. Let $\delta=\sqrt{\varepsilon}+\ell$.

**Theorem.** There are absolute constants, independent of dimension, number of labels and support size, such that

$$
\sigma:=\sup_{i,j}|K_{ij}-K_{ji}|\le C\delta,\qquad
\left|\|w_c\|^2-Q(c)\right|\le C'\delta M_c^2.
$$

In particular every physical mixture has $M_c=1$. For two such mixtures $x,y$, the absolute defect in the parallelogram identity is at most $12 C'\delta$, by applying the estimate to the four terms and cancelling the quadratic forms. Pairwise squared distance differs from $2-K_{ij}-K_{ji}$ by at most $4C'\delta$. The rates in both parameters are necessary. This is a uniform additive estimate. The proof does not assert that $K$ is positive semidefinite, or furnish a near-isometry of the entire span.

**A sharper certificate for measured data.** Suppose $M_c\le1$, $t=\|w_c\|$, and $\|w_c-t v_z\|\le\rho$. Then

$$
|\|w_c\|^2-Q(c)|\le 2\rho+\sigma.
$$

Indeed $F_c=\sum c_i e_i$ has norm at most one, $Q(c)=F_c(w_c)$ and $|F_c(v_z)-e_z(w_c)|\le\sigma$. Finally $|e_z(w_c)-t|\le\rho$. This uses actual errors and avoids the large constants in the existence proof. For this particular $c,z$, one may replace $\sigma$ by $\sum_i|c_i||K_{zi}-K_{iz}|$.

## 2. Why cancellation does not wreck the proof

We need two geometric lemmas. The first uses only reproduction.

**Lemma A.** Any weighted sum $\alpha x+\beta y$ of two pure rows with $\alpha,\beta\ge0$ lies within $C_0\varepsilon(\alpha+\beta)$ of $t v$ for some $v\in D$, with $t=\|\alpha x+\beta y\|$.

*Proof.* First handle a sector where $w_s=(1-s)x+sz$ satisfies $\|w_s\|\ge b=3/13$ throughout $[0,1]$, with $x,z\in D$. Its unit arc consists of $w_s/\|w_s\|$. We show that this arc lies within $O(\varepsilon)$ of $D$. Assume throughout that $\varepsilon$ is sufficiently small, since otherwise a larger absolute constant suffices.

Begin with exact endpoints. At each subdivision let proxies $a_i v_i$ satisfy $\|a_i v_i-w_{s_i}\|\le E$ at the two endpoints, $a_i>0$. Use weights proportional to $1/a_i$ to choose the interior parameter. Pool $v_1,v_2$ and rescale the average by $2/(1/a_1+1/a_2)$. The new error is at most $E+(1+E)\varepsilon$. Orient the result positively using an opposite. For any fixed number of rounds and sufficiently small $\varepsilon$, all scales lie in $[b/2,2]$ by the reverse triangle inequality. Each interval therefore shrinks by a factor at most $1-b/8$. Normalizing the ideal segment is $4/b$-Lipschitz in $s$. After an absolute number of rounds each subarc has diameter at most $R_0=1/8$, and its ideal endpoints lie within $e_0=O(\varepsilon)$ of pure rows.

Refine this estimate without adding an error at each subsequent depth. On one subarc put

$$
E_*=\sup_u\inf_{v\in D,\,a\ge0}\|v-a u\|\le R_0+e_0.
$$

Each unit $u$ on the subarc is the direction of $x_0+y_0$ for one endpoint $x_0$ and a point $y_0$ on that same arc. Indeed varying $y_0$ from one endpoint to the other with each choice of $x_0$ covers the two parts meeting at the normalized endpoint sum. The one-point case is immediate. Choose pure $x',y'$ with $\|x'-x_0\|\le e_0$, $\|y'-a y_0\|\le E_*$. Compactness gives a minimum, and $|1-a|\le E_*$. Then $x'+y'$ differs from $(1+a)(x_0+y_0)/2$ by at most $e_0+(1+R_0/2)E_*$. Pool to $2\lambda v$ with $\lambda\ge0$ at additional cost $2\varepsilon$. Its length is at least $2-R_0-e_0-2E_*-2\varepsilon>1.4$. Dividing by this length yields

$$
E_*\le \frac{e_0+(1+R_0/2)E_*+2\varepsilon}{1.4}.
$$

Hence $E_*=O(\varepsilon)$, and ordinary distance to $D$ is at most $2E_*$.

For the general case take $\alpha\ge\beta$ by exchange. Replace $(x+y)/2$ by $\lambda z$ with $z\in D$, $\lambda\ge0$. The new sum is $(\alpha-\beta)x+2\beta\lambda z$, at cost $2\beta\varepsilon$. If $\lambda\le4\varepsilon$, discard the second term at additional cost at most $8\beta\varepsilon$. Otherwise the sharp test at $x$ gives $e_x(z)\ge-\varepsilon/\lambda\ge-1/4$, since $e_x(x+y)\ge0$. Thus

$$
\|(1-s)x+sz\|\ge\max(1-5s/4,\,2s-1)\ge3/13.
$$

Apply the short sector result and rescale. Changing a proposed length to the true norm costs at most the error already made. This proves Lemma A. ∎

**Consequence.** In the plane of independent pure $x,y$, set $d=\min(\|x+y\|,\|x-y\|)$. Every unit point is within $\rho=C_1\varepsilon/d$ of a pure row, possibly outside the plane. Indeed absorb signs into opposites and order the two coefficients $\alpha\ge\beta\ge0$. Then $\alpha-\beta\le1$ and $\beta d\le2$ by subtracting $(\alpha-\beta)$ times the first row. The total mass is at most $6/d$. This is the only small denominator we will need.

## 3. The planar estimate

Let $B$ be the unit disk of a normed plane. Suppose for every boundary chord with midpoint $M$ and half-difference $w$ there is a linear functional $f$ of dual norm at most one with

$$
f(M)\ge\|M\|-e,\qquad |f(w)|\le l.
$$

These hypotheses hold in the preceding plane for $e=2\varepsilon+2\rho$, $l=\ell+\rho$. Approximate both endpoints within $\rho$, pool, and restrict the signed functional $\operatorname{sgn}(\lambda)e_k$ to the plane. Take a positive sign at zero. If the approximants cancel, use zero.

**Lemma B.** In suitable Euclidean coordinates, $B_2\subset B\subset(1+\beta)B_2$ with $\beta\le C(\sqrt e+l)$. Moreover every exact norming functional $g$ at a boundary point in radial direction $u$ satisfies $|g(u^\perp)|\le C(\sqrt e+l)$ for Euclidean unit $u$.

*Proof.* First put the uniform area measure of $B$ in coordinates of covariance $I$. Then $B_2\subset B\subset R B_2$ with $R=\sqrt6$. To see this, choose any Euclidean normal $n$ with support $h$. The coordinate $s=n\cdot x$ has second moment one, so $h\ge1$. Its density is proportional to the even concave half-width $a(s)$. The ratio $a(s)/(1-s/h)$ is increasing for $0\le s<h$ by concavity. Weighting the triangular density by this ratio increases its second moment, since two increasing functions have nonnegative covariance. Thus $1\ge h^2/6$.

Let $n=(\cos\theta,\sin\theta)$, $\tau=n'$, and $h=h(\theta)$. At almost every angle $h$ is differentiable, with contact point $hn+h'\tau$ since differentiating the support inequality at a contact gives its tangential coordinate. For $0<s<h$ write the slice midpoint as $M=sn+b\tau$ with half-width $a$ and $r=\|M\|$. Set

$$
\Delta=rh-s\ge0,\qquad D=|b-rh'|.
$$

The functional satisfies $|f(\tau)|\le l/a$. If $f(n)<1/(2R)$, use $s\le Rr$ and $|b|\le R$ to obtain $r\le2e+2Rl/a$. As $D\le2Rr$, this yields $aD\le4Rae+4R^2 l$. In the other case compare $f(M)\ge r-e$ to $f(r(hn+h'\tau))\le r$. Then $\Delta\le2R(e+lD/a)$.

For $0<\alpha\le1$ put $A_\alpha=h(\theta+\alpha)+h(\theta-\alpha)-2h(\theta)\cos\alpha$. Both support gaps relative to the contact point are nonnegative. Evaluate the shifted supports also at $M/r$ and take the sign of $b-rh'$. This gives $D\sin\alpha\le A_\alpha+\Delta$. If $\alpha\ge8Rl/a$, then $\sin\alpha\ge\alpha/2$ yields

$$
D\le 4(A_\alpha+2Re)/\alpha.
$$

We bound the integral of $saD$ over all angles and positive slices. The first case above contributes $O(e+l)$. In the second case group widths into $W/2<a\le W$ for $W=R,R/2,\ldots$ and set $\alpha=\sqrt e+16Rl/W$. Take $0<\sqrt e\le1/2$, using a limit at zero. Larger errors are trivial. For each angle the length of the $s$-set in a bin is at most $RW$, since $a(s)\ge 1-s/h$. Also $\int_0^{2\pi} A_\alpha\,d\theta\le 2\pi R\alpha^2$ by translation. Thus bins with $\alpha\le1$ contribute individually at most

$$
C W^2(\alpha+e/\alpha)\le C' W^2(\sqrt e+l/W).
$$

The series sums to $O(\sqrt e+l)$. In all remaining bins $a\le32Rl$ and $D\le2R$, giving $O(l)$ in total.

Isotropy gives $\int_0^h s a b\,ds=0$ in each direction, by integrating the product of the two coordinates. Also $\int_0^h s a r\,ds\ge\pi/(16R)$ using $r\ge s/R$ and the inscribed disk. Subtracting the zero integral gives $|h'|\pi/(16R)\le\int_0^h saD\,ds$. Thus $\int |h'|\le C(\sqrt e+l)$. The support is Lipschitz, so its total variation bounds its entire range. Rescale by its minimum to obtain the claimed annulus.

We still need the direction of **every** support. Work in the rescaled disk. Write a boundary point as $x=u/q(u)$ with $q(u)=\|u\|$ for a Euclidean unit vector. A chord with midpoint $x/2$ exists because the two exit lengths from that interior point vary continuously and swap under reversing direction. Its half-vector $w$ has Euclidean length at least $1/2$ by the reverse triangle inequality in the given norm. Subtract the squared Euclidean lengths of its endpoints to see $|u\cdot w|\le((1+\beta)^2-1)/2$. Consequently the selected functional satisfies $f(x)\ge1-2e$ and $|f(u^\perp)|\le C(\beta+l)$, since its Euclidean norm is at most one. We need only consider small $\beta$.

For any exact supporter $g$ at $x$, rotate $u$ by $\pm t$ to $u'$. Apply the preceding approximate supporter at $u'$ to $u$. This gives

$$
q(u)\cos t\ \pm g(u^\perp)\sin t=g(u')\le q(u'),\qquad
(1-2e)q(u')\cos t\le q(u)+C(\beta+l)\sin t.
$$

Subtract $q(u)\cos t$ and divide by $\sin t$. Taking both signs gives $|g(u^\perp)|\le C(\beta+l+t+e/t)$. Choose $t=\sqrt e$ or take a limit. This proves Lemma B. In particular $q$ is $O(\sqrt e+l)$-Lipschitz in angle, since at differentiability points its derivative is the tangential value of a supporter. ∎

**Finish reciprocity.** For independent $x,y$, reverse $y$ and its functional together if needed to make their Euclidean angle $\phi\le\pi/2$. This sign change preserves the absolute discrepancy and uses no relation between opposite tests. In the annulus $\phi\le C d$ since both sum and difference have Euclidean length at least $2\sin(\phi/2)$. Write the radial directions as $u,u'$. The two cross-evaluations have radial parts $q(u)\cos\phi/q(u')$ and $q(u')\cos\phi/q(u)$, plus tangential terms bounded by $C(\sqrt e+l)\sin\phi$. Lemma B gives

$$
|e_x(y)-e_y(x)|\le C d(\sqrt{\varepsilon/d}+\ell+\varepsilon/d)
\le C'(\sqrt\varepsilon+\ell).
$$

If the local errors are too large to use the small-error proof, use $|e_x(y)-e_y(x)|\le2d$ by sharpness and the norm bound. Collinear rows give zero discrepancy. This explains why the bad conditioning at a nearly cancelling pair disappears from the final rate.

## 4. How to remove the dependence on the number of ingredients

Normalize $M_c=1$ by homogeneity. A balanced binary tree with $m$ leaves, padded with zeros, compresses $w_c$ within $\rho_m=C_0\varepsilon\lceil\log_2 m\rceil$ of a single scaled pure row. Absorb signs into opposite rows for compression only. At each merge use the norm of the incoming sum as its outgoing length. Total lengths never grow, so each level costs at most $C_0\varepsilon$. Changing the last length to the exact norm of $w_c$ costs at most another $\rho_m$. Write $r_m=2\rho_m$. The measured certificate in Section 1 gives error $2r_m+\sigma$.

To cover arbitrarily many leaves sample $k$ independent rows with probabilities $|c_i|$, giving each its original sign. Write $b$ for the resulting signed frequencies, $W=w_b$, $t=\|W\|$, $a=\|w_c\|$, $Q=Q(c)$. Independence off the diagonal and sharpness on the diagonal give

$$
\mathbb E W=w_c,\quad \mathbb E Q(b)=(1-1/k)Q+1/k,\quad
a^2\le \mathbb E t^2\le Q+2/k+2r_k+\sigma.
$$

The lower bound uses convexity of the squared norm. For the other direction, compress each realization to $t v_z$ within $r_k$. Reciprocity gives $F_c(v_z)\le a+\sigma$. Hence

$$
Q=\mathbb E F_c(W)\le r_k+\sigma+\tfrac12(a^2+\mathbb E t^2)
\le r_k+\sigma+\tfrac12(a^2+Q+2/k+2r_k+\sigma).
$$

Rearrange and choose $k=\lceil1/\sqrt\varepsilon\rceil$ for $0<\varepsilon<1$. Both $1/k$ and $r_k$ are $O(\sqrt\varepsilon)$. At zero take $k\to\infty$. This finishes the theorem. The argument avoids assuming dimension-free concentration in a sup norm. ∎

## 5. Two sharp examples and a failed stronger conjecture

**A tiny preparation error permits a much larger test error.** Begin with all $(u,0)$ for planar unit $u$ and tests $(a,t)\mapsto u\cdot a$. Add $v_*=(e_1,\varepsilon)$ and its negative, with test

$$
f_*(a,t)=(1-\varepsilon)a_1+\sqrt{2\varepsilon-\varepsilon^2}\,a_2+t
$$

and the negative test. Here $e_1,e_2$ denote the usual planar basis. All responses are in range, and the new test is sharp. Pool every pair by the direction of its planar mean, with length equal to the planar mean's length. At zero planar mean take a perpendicular test and length zero. This forgets the two constituents exactly since their planar lengths are equal. The omitted last coordinate has magnitude at most $\varepsilon$.

Yet $v_*$ sees zero at the second coordinate test and $(e_2,0)$ scores $\sqrt{2\varepsilon-\varepsilon^2}$ on the star test. The equal mixture of these two rows has squared norm $1/2$ for sufficiently small $\varepsilon$, while $Q=1/2+\sqrt{2\varepsilon-\varepsilon^2}/4$. Both square-root losses are real. In ordinary probabilities at $\varepsilon=10^{-4}$, the pooling error is at most **0.005 percentage points** and the reciprocal gap is about **0.707 percentage points**.

**Leakage costs at least linearly.** Use the planar $\ell^p$ sphere for $p=2+\gamma$, $0<\gamma\le1$, with sharp functionals $f_u(z)=\sum_i u_i|u_i|^\gamma z_i$. Their supremum realizes the given norm. Pool exactly in the direction $w=(x+y)/\|x+y\|_p$. Since $t(1-t^\gamma)\le\gamma/\mathrm e$ for $0\le t\le1$, the error of replacing $f_w(x-y)$ by $w\cdot(x-y)$ is at most $4\gamma/\mathrm e$. The latter product equals

$$
\frac{G(x)-G(-y)}{\|x+y\|_p},\qquad
G(z)=\sum_i(z_i^2-|z_i|^p).
$$

Each partial derivative on the unit box is at most $(1+2/\mathrm e)\gamma$ in magnitude, so even near cancellation the leakage is $O(\gamma)$. At $e_1$ and a positive unit vector with first coordinate $1/2$ the asymmetry is $(1-2^{-\gamma})/2$. The squared norm of their equal mixture is also separated from its $Q$ by order $\gamma$. Indeed with $A=(3/2)^p+1-2^{-p}$ it equals $A^{2/p}/4$, whereas $Q=1/2+(1/2+2^{1-p})/4$. Their derivatives at $p=2$ differ by $(3\log3-6\log2)/16\ne0$.

**A nearly invisible direction can remain far from Euclidean.** For angles $\theta,\phi$ use

$$
K(\theta,\phi)=(1-a)\cos(\theta-\phi)+a\cos(3(\theta-\phi)),\qquad 0<a<1/8.
$$

This is sharp, antipodal, reciprocal and positive semidefinite by the sine and cosine addition formulas. Pool $r\pm\psi$ at $r$ with $\lambda=\cos\psi$. The leakage vanishes exactly. The defect is at most $a|\cos3\psi-\cos\psi|\le4a|\cos\psi|$. Even relative to the midpoint norm the error is at most $4a/(1-4a)$ away from zero.

The span contains $f(\phi)=\cos\phi$ and $g(\phi)=\cos3\phi$ separately by Fourier projection, or finite summation over 12 equally spaced inputs. Both have norm one. At zero $f+g=2$, and at $\pi/3$ the difference is $3/2$. Thus

$$
\frac{\|f+g\|^2+\|f-g\|^2}{2\|f\|^2+2\|g\|^2}\ge25/16
$$

for arbitrarily small $a$. A Euclidean distortion factor must be at least $5/4$ by comparing the numerator and denominator to the exact Euclidean identity. On a finite grid of $N$ equally spaced labels, $12\mid N$, rounding the midpoint angle adds at most $(1+2a)\pi/N$ to both tolerances. The same lower bound persists. The third harmonic in any one row has amplitude $a$, so isolating a unit third harmonic requires signed coefficient mass at least $1/a$. Any ordinary mixture has amplitude at most $a$.

## 6. A way to state the conditioning requirement

Define the preparation cost $m(x)=\inf\{\|c\|_1:w_c=x\}$. This is the gauge of the symmetric convex hull of pure responses in finite dimension. If $m(x)\le L\|x\|$ throughout a subspace, the theorem implies for $x,y$ there

$$
\left|\|x+y\|^2+\|x-y\|^2-2\|x\|^2-2\|y\|^2\right|
\le6C'\delta L^2(\|x\|^2+\|y\|^2).
$$

Use nearly minimal coefficient lists and bound $(M_x+M_y)^2$ by $2(M_x^2+M_y^2)$. This gives a relative parallelogram estimate where the observer has adequate coverage. Passer's approximate Jordan–von Neumann theorem is relevant to conversion into a near-isometry at fixed finite dimension. The conditioning and dimension dependence matter.

For recursive observers, if the next operations have Lipschitz constants $L_i$ in the chosen response metrics and each layer introduces a uniform error $b_i$ there, substitution gives $E_{i+1}\le L_i E_i+b_i$. The contribution of any error is multiplied by all gains after it. The squared-norm theorem bounds a specific statistic. It cannot automatically be inserted as a bound on every downstream response.

**Next experiments.** Compare models with equivalent passive behavior. Estimate the least contrast needed to isolate each discrepancy, then test whether the permitted interventions actually amplify it. For finite measured tables, minimizing $\sum |c_i|$ subject to a response target and a sup-norm residual budget is a linear program. A noisy table with entrywise error $\nu$ incurs at most $\nu\|c\|_1$ additional sup error for that contrast. High-cost directions are the ones to hold out and stress test. Uniform pooling over all pairs remains a strong premise, and an average over a sample does not establish it.
