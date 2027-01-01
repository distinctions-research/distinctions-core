# The critical case of a simple top eigenvalue

*Analytic addendum to the spectral note, 16 December 2026. This proof has not been checked in Lean.*

Use the setting and notation of the spectral note, with a fixed finite connected graph, positive weights, an inconsistent cycle, and fixed embedding dimension $n\ge2$. Suppose $\lambda=1$ and every optimum at exponent two is binary up to a common rotation. The second assumption is equivalent to a zero right derivative in Section 5 of that note. We obtain a sharp leading term under a condition on the top eigenspace. The condition holds automatically when that eigenspace is one-dimensional modulo constants.

## Statement

Write $P=Q_C-Q_U$. This quadratic form is positive semidefinite, and we extend it to vector fields by summing over coordinates. For a vector field $v$ put $b(v)_i=\|v_i\|^2$. Define

$$
\mathcal F=\left\{v_i\in\mathbb R^{n-1}:\ 
 \sum_i v_i=0,\quad Q_C(v)=1,\quad P(v)=0\right\},
\qquad
\kappa=\min_{v\in\mathcal F}P(b(v)).
$$

The set is compact since the satisfied edges connect the graph. It is nonempty by the maximizing scalar eigenvector. Its fields have zero quadratic penalty $P(v)$, but lifting them to unit vectors requires a correction in the common radial direction. The constant $\kappa$ measures the smallest penalty of that correction.

**Theorem.** If $\kappa>0$, then as $\epsilon\downarrow0$,

$$
\boxed{G(2+2\epsilon)\sim
       \frac{\epsilon^2\ln^2(1/\epsilon)}{4\kappa}.}
$$

**Simple eigenvalue criterion.** Let $f$ be a centered scalar maximizing field with $Q_C(f)=1$. If the top generalized eigenvalue is simple on the centered space, then $\ker P=\operatorname{span}\{\mathbf1,f\}$ for scalar fields. Consequently every eligible vector field has $v_i=f_i u$ for some unit $u\in\mathbb R^{n-1}$. Thus $\kappa=P(f^2)$, with squaring entrywise. If this vanished, $f^2$ would be an affine function of $f$, so the nonconstant $f$ would take exactly two values. Assigning two orthogonal unit vectors to those two classes in the sign-adjusted coordinates would then give $P(y)=0$, since each coordinate would be affine in $f$. This would be a nonbinary optimum at two, contrary to hypothesis.

For the critical triangle in the spectral note, take $f=(-1,0,1)/\sqrt2$ in path order. The two path differences must agree for a maximizing field, hence the eigenvalue is simple. The unit-vector constraint forces any optimizer at two to be constant in adjusted coordinates, since its middle vector would have to be the average of its two unit neighbors. Here $P(f^2)=1/2$, giving precisely the coefficient $1/2$ found by direct calculation.

## Proof of the theorem

The optimum at two is unique modulo rotations in adjusted coordinates. Indeed if two sign patterns $s,s'$ were optimal and distinct up to overall sign, the vectors $(s_i,s'_i)/\sqrt2$ in the original coordinates would also be optimal by additivity of squared loss across coordinates. They would not all lie on one line. Thus any sequence of maximizing configurations for the gain as $p\downarrow2$ converges along a subsequence, after sign adjustment, to a constant unit vector. In particular $S\to0$.

Write $L=\ln(1/\epsilon)$ and $r=\epsilon L$. Recall that $d_e=\|y_i-y_j\|/2$ in the adjusted coordinates, $S=\sum_C w_e d_e^2$, $T=\sum_U w_e d_e^2$, and $S-T=P(y)/4$.

### Lower bound

Fix a minimizing field $v\in\mathcal F$. Put $s=r/(2\kappa)$ and lift it by

$$
y_i=\left(\sqrt{1-4s b(v)_i},\ 2\sqrt{s}\,v_i\right).
$$

The first coordinate is $1-2s b(v)_i+O(s^2)$, and $P$ kills constants. The remaining coordinates have zero penalty. It follows that

$$
S-T=\kappa s^2+O(s^3).
$$

For squared edge losses $z_e=d_e^2$ on $C$ and $z_e=1-d_e^2$ on $U$, the gain of this configuration is

$$
g_{2+2\epsilon}=-(S-T)+\epsilon\sum_e -w_e z_e\ln z_e+O(\epsilon^2).
$$

The expansion is uniform since $z^{1+\xi}(\ln z)^2$ stays bounded for $0\le z\le1$ and $0\le\xi\le1$, with the continuous convention at zero. On $C$ we have $d_e^2=s\|v_i-v_j\|^2+O(s^2)$. If the difference vanishes the lifted vectors coincide. Hence the entropy contribution from $C$ is $s\ln(1/s)+O(s)$ because $Q_C(v)=1$. The contribution from $U$ is nonnegative. Since $\ln(1/s)\sim L$ and $\epsilon^2=o(r^2)$,

$$
G(2+2\epsilon)\ge-\kappa s^2+r s+o(r^2)
=\frac{r^2}{4\kappa}+o(r^2).
$$

### Upper bound

Choose a maximizing configuration. Bernoulli's inequality on $U$ and $1-x^\epsilon\le-\epsilon\ln x$ on $C$ yield

$$
G(2+2\epsilon)\le -(S-T)+\epsilon S\big[\ln(1/S)+O(1)\big].
$$

Indeed $T\le S$, and writing $d_e^2=S u_e$ on $C$ gives $\sum_C w_e u_e=1$ and $0\le u_e\le1/w_e$, so $\sum_C -w_e u_e\ln u_e$ is uniformly bounded. The lower bound and $G\le(1+\epsilon)T\le2S$ imply $S\ge c r^2$ for some $c>0$. Thus $\epsilon\ln(1/S)\to0$, and the preceding upper bound forces $T/S\to1$.

Let $\bar y$ be the arithmetic mean and put $v_i=(y_i-\bar y)/(2\sqrt S)$, now as an ambient $\mathbb R^n$ field. These fields are centered and bounded since $Q_C(v)=1$. Also $P(v)=1-T/S\to0$. The unit constraints give an exact identity,

$$
\bar y\cdot(y_i-\bar y)
 =-2S\left(b(v)_i-\frac1{|V|}\sum_j b(v)_j\right).
$$

Along any converging subsequence, $\bar y$ tends to a unit vector. Dividing the identity by $2\sqrt S$ shows that the limiting field takes values in its orthogonal hyperplane. Identifying that hyperplane with $\mathbb R^{n-1}$ gives a field in $\mathcal F$. Consequently $P(b(v))\ge\kappa-o(1)$.

Since $P$ is positive semidefinite and $\|\bar y\|\le1$, projection onto $\bar y$ cannot increase $P$. This follows by choosing an orthonormal basis with first direction parallel to $\bar y$ and summing nonnegative coordinate penalties. The identity above gives

$$
S-T=\tfrac14 P(y)\ \ge\ \tfrac14 P((\bar y\cdot y_i)_i)
     = S^2 P(b(v))\ \ge\ (\kappa-o(1))S^2.
$$

Finally $S\ln(r/S)\le r/\mathrm e$ for every $S>0$, and $\ln(1/r)=L-\ln L$. Substituting in the upper bound gives

$$
G(2+2\epsilon)
 \le-(\kappa-o(1))S^2+(1+o(1))rS+o(r^2)
 \le\frac{r^2}{4\kappa}+o(r^2),
$$

by maximizing the quadratic over $S$. This matches the lower bound.

The proof leaves open the zero-derivative case with $\kappa=0$ and a higher-dimensional top eigenspace.
