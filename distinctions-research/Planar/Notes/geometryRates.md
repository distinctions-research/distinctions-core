# A dimension-uniform extension of the first transition

*Research draft, 16 December 2026. This extends the earlier first-transition argument. The calculations have a companion exact-rational checker. The analytic proof is a proposal for independent review. Priority has not been established.*

## Main result

Let $m=2q+1\ge3$, $n\ge2$ and $x_1,\ldots,x_m\in S^{n-1}$. Write
$$
E_p(X)=\sum_{i<j}\left(\frac{1+x_i\cdot x_j}{2}\right)^{p/2}
       =\sum_{i<j}\left\|\frac{x_i+x_j}{2}\right\|^p.
$$
A repeated antipodal pair with multiplicities $q,q+1$ has cost $q^2$. Let $p_n(m)$ be the last exponent through which it minimizes the cost. Then

1. $p_n(m+2)>p_n(m)$ for every $n\ge2$ and odd $m\ge3$.
2. Uniformly in $n$, $m(2-p_n(m))\to1/\ln 2$.
3. There is an absolute $m_0$ so that for odd $m\ge m_0$ all nontrivial minimizers at the transition are planar and identical up to orthogonal transformations and reordering. Consequently $p_n(m)=p_2(m)$ for all such $m$ and every $n\ge2$.

The circle case is the real planar line problem by doubling angles. The ordinary sphere gives the **complex two-dimensional line problem**. Indeed a unit vector $(a,b)\in\mathbb C^2$ maps to
$$
x=(2\operatorname{Re}(a\bar b),2\operatorname{Im}(a\bar b),|a|^2-|b|^2).
$$
The map is onto the unit sphere. One can take $a=\sqrt{(1+x_3)/2}$ and solve for $b$ unless $x_3=-1$, where $(0,1)$ works. Expansion gives $|\langle v,w\rangle|^2=(1+x_v\cdot x_w)/2$. A common phase leaves $x$ unchanged. The claim for general spheres concerns the displayed cost. Higher-dimensional real or complex projective frame energies have a different embedding.

## 1. Entropy and the extra transverse dimensions

Set $u_{ij}=x_i\cdot x_j$, $z_{ij}=(1+u_{ij})/2$, $S=\sum_i x_i$, $\delta=1-\|S\|^2$, $\ell=\ln 2$ and $H=-\sum_{ij}z_{ij}\ln z_{ij}$, using ordered pairs and $0\ln0=0$. Then
$$
E_2=q^2-\delta/4,\qquad E_p\ge E_2+(2-p)H/4.
$$
The latter follows by the exponential tangent. If $0<p<2$ and a configuration other than the repeated optimum costs at most $q^2$, then $\delta>0$ and $H\le\delta/(2-p)$. Indeed a fractional overlap costs strictly more at $p$ than at 2, and a configuration without one is a repeated antipodal pair.

Choose a principal unit eigenvector of $\sum_i x_ix_i^\top$ and write $x_i=(a_i,b_i)$ in the corresponding orthogonal splitting. Define
$$
t=\sum_i\|b_i\|^2,\quad M=\sum_i b_i b_i^\top,\quad
\Delta=t^2-\|M\|_F^2\ge0,\quad C=\sum_i a_i^2\|b_i\|^2.
$$
Then $\sum_i a_i b_i=0$, and the top eigenvalue is $m-t$. Odd parity gives $\delta\le t$. At fixed sum $s=\sum_i a_i\in(-1,1)$, moving two interior entries apart until one reaches an endpoint can only increase the sum of squares. At its maximum the other $m-1$ entries are endpoints with even sum, necessarily zero. Thus $m-t\le m-1+s^2\le m-\delta$.

The scalar support inequality from the earlier proof is
$$
-z\ln z\ \ge\ (1-u^2)\left[\ell/2-(1-\ell)u/2+(3/4-\ell)u^2\right],
\quad z=(1+u)/2.
$$
For completeness, divide by $1-u^2$ in the interior. The quotient is $f(u)=\frac14\int_0^1[1-v(1-u)/2]^{-1}\,dv$. Its second derivative decreases. Hence the first-order Taylor remainder at zero divided by $u^2$ is smallest at 1, where it is $3/4-\ell$. Extend the product by continuity.

Write $A=\sum(1-u^2)$, $B=\sum u(1-u^2)$ and $W=\sum u^2(1-u^2)$, again over ordered pairs. The following bounds replace the planar identities:
$$
\begin{aligned}
A &= 2t(m-t)+\Delta \quad\text{and}\quad A\ge mt,\\
B &\le \min(2t,1-\delta),\\
W &\ge 2(m-4t)C-\Delta.
\end{aligned}
$$

For $A$, use $\sum u^2=(m-t)^2+\|M\|_F^2\le m(m-t)$, by the top eigenvalue bound. For $B$, subtract $\|\sum_i x_i^{\otimes3}\|^2$ from $\|S\|^2$. The tensor norm dominates that of its contraction $\sum_i a_i^2x_i$, within $t$ of $S$. Since $\|S\|<1$, this proves both bounds.

For $W$, expand $\sum_{ij}(a_i a_j+b_i\cdot b_j)^4$. The five terms, before their binomial coefficients, are bounded above by
$$
(m-t-C)^2,\quad C(t-C),\quad C^2,\quad C(t-C),\quad (t-C)^2.
$$
Indeed $\sum_i a_i^3b_i=-\sum_i a_i\|b_i\|^2 b_i$. Both odd-power tensor norms are bounded by $\sum_i|a_i|\|b_i\|^3\le\sqrt{C(t-C)}$, using $\sum_i\|b_i\|^4=t-C$. The even terms follow by the triangle inequality. Subtracting the binomially weighted sum from $\sum u^2$ proves the bound for $W$.

**The dimension-dependent loss cancels.** The coefficient of $\Delta$ after substitution into the entropy inequality is $\ell/2-(3/4-\ell)>0$. Consequently
$$
H\ge \ell t(m-t)-\tfrac{1-\ell}{2}\min(2t,1-\delta)+2(3/4-\ell)(m-4t)C.\tag{1}
$$
We may also drop the entire $W$ term before substitution to get
$$
H\ge t\big[\ell\max(m-t,m/2)-(1-\ell)\big].\tag{2}
$$
This step deals with the possibility $t>m/2$ in high dimension.

## 2. The first tie and its rate

The right side of (2) is at least $\delta(m\ell-1)$. On $[\delta,m/2]$ use concavity and check the two endpoints. At $t=\delta$ this follows from $\delta\le1$. At $t=m/2$ the excess above $m\ell-1$ is $(m-2)(m\ell-2)/4\ge0$. Above $m/2$ the bound increases. Hence
$$
p_n(m)\ge 2-1/(m\ell-1)>0.
$$

For an upper bound, place $q$ copies at each $(c,\pm\sqrt{1-c^2})$ in a fixed plane and the last point at $(-1,0)$. Its cost is
$$
J_p(q,c)=q(q-1)+q^2c^p+2q((1-c)/2)^{p/2}.
$$
At $c=1/(2q)$ and $p=2$ this costs $q^2-1/4$, so $p_n(m)<2$. At $p=2-b/m$, fixed $b>0$, the excess over $q^2$ tends to $(b\ell-1)/4$. Indeed $q^2c^p\to1/4$ and the last term is $(q-1/2)\exp[(b/(2m))\ln(2/(1-c))]$. Taking $b<1/\ell$ and using the lower bound proves the claimed uniform limit.

By continuity and monotonicity in $p$, the repeated optimum minimizes at the threshold. There is also a nontrivial tying configuration. Approach from above by strictly winning minimizers at exponents bounded by some fixed $p_0<2$ and take a convergent subsequence. A limit equal to the repeated optimum is impossible. Near it split the points into clusters $U,V$ of sizes $q,q+1$. Write $T=\sum_{i\in U,j\in V}\|x_i+x_j\|^2$ and $R=\max_{i\in U,j\in V}\|x_i+x_j\|$. The within-cluster savings are at most a quarter of the sum of squared within distances, hence at most $T/2$ by the usual variance identity and $(q+1)/q\le2$. Cross costs are at least $2^{-p_0}R^{p_0-2}T$ for $0<R\le1$. These dominate as $R\to0$.

## 3. Strict monotonicity in every ambient dimension

For size three the equiangular triple of original lines gives $p_n(3)\le\ln 3/\ln 2<1.59$, whereas $p_n(5)\ge2-1/(5\ell-1)>1.59$.

Fix odd $m\ge7$. Suppose $p=p_n(m)\le p_n(m-2)$ and take a nontrivial tie at size $m$. We first establish $p_n(m-2)<2-1/k$ with the following constants. All finite decimals denote exact rationals.

| $m$ | $1/k$ | $A_0$ | $B_0$ |
|---|---:|---:|---:|
| 7 | 13/60 | 1.4744 | 1.0995 |
| 9 | 3/19 | 1.3887 | 1.0675 |
| 11 | 1/8 | 1.3336 | 1.0512 |
| 13 | 5/48 | 1.2955 | 1.0415 |
| at least 15 | $4/(3m)$ | | |

Let $u=(m-3)/2$ and $L=J_{2-1/k}(u,c)-u^2$. For the finite rows choose $c=1/(m-1)$. If $1/k=i/j$, the listed rationals satisfy $A_0^j>(m-1)^i$ and $B_0^{2j}>[2(m-1)/(m-2)]^i$. Hence
$$
4L<[(m-3)/(m-1)]^2A_0+2(m-3)[(m-2)B_0/(m-1)-1]<0.
$$

For $m\ge15$ put $x=1/m=c$, $\gamma=3/4$, $a=1/24+2.18x$, $b=.694+.306x$, $P=2\gamma-a$, $Q=4\gamma(1-x)-xb$. Then
$$
4L=(1-3x)^2m^{x/\gamma}+2(m-3)[(1-x)(2/(1-x))^{x/(2\gamma)}-1].
$$
The tangent of $\ln$ at 24, $\ln24<3.18$, and $-\ln(1-x)\le x/(1-x)$ bound the two exponential arguments by $a/\gamma$ and $xb/[2\gamma(1-x)]$. Use $e^v\le1+2v/(2-v)$ for $0\le v<2$, by the power series. Both denominators are positive. Expansion gives
$$
\begin{aligned}
4LPQ&\le(-1+9x^2)PQ+2(1-3x)^2aQ+4(1-3x)(1-x)bP\\
&\le-.076+2.74x-32x^2+101x^3\\
&\le-.076+2.74x-25x^2<0.
\end{aligned}
$$
The second inequality follows coefficientwise, the last by the discriminant.

**Concentration.** We have $H<k\delta$. First $t<6/5$. Otherwise use the scalar entropy bound with $W$ dropped and $B\le1-\delta$. Since $k>.1535$, this gives
$$
.693t\max(m-t,m/2)<(k-.1535)\delta+.1535\le k,
$$
contradicting its value at $6/5$ and monotonicity of the left side. Let $X$ be the point with largest transverse square $h=\max_i\|b_i\|^2$. Write $c=\sqrt{1-h}$, $y=c^2$, $e=.16-.075y$. Thus $C\ge ty$ and $m-4t>0$.

We claim
$$
\delta/t>D=1-e\min(t,1).\tag{3}
$$
Indeed let $F=.693(m-t)+.113(m-4t)y-kD$. If $\delta/t\le D$, (1) with $B\le2t$ implies $F-.307<0$, and (1) with $B\le1-\delta$ implies $t(F+.1535D)-.1535<0$. The latter uses $k-.1535>0$.

The first polynomial is positive on $[0,3/8]$ and the second positive on both $[3/8,1]$ and $[1,6/5]$. To check, use linearity in $y$ and its endpoints $1,\max(0,1-t)$. For $m\ge15$ it suffices to test $m=15$. The slope of $F$ in $m$ at $y=1$ is at least .056, at $y=0,t\ge1$ it is .063, and at $y=1-t$ it is $.056-.04925t+.05625t^2>0$. For each interval $[a,b]$ and its corresponding polynomial $f$ of degree at most three, expand
$$
(1+s)^3 f((a+bs)/(1+s)).
$$
All four coefficients exceed .008. The rational checker verifies these 120 comparisons. This proves (3).

**Deletion.** Set aside $X$ and write $R=S-X$, $D_0=\sum_{i\ne X}(1-|a_i|)\le(t-h)/(1+c)$. The sum of the remaining signs is even, with arbitrary sign at zero, so $|S_1|\ge c-D_0$ for the principal component. We show this sign sum vanishes and $\|R\|^2>2.4D_0$.

If $t\ge1+c$, then $c<.2$, $t-h<.24$ and $\|S\|<.4$ by (3). Thus $D_0<.24/(1+\sqrt{.76})<.13$, using the sum of remaining transverse squares. The absolute sign sum is at most $\|S\|+c+D_0<2$, and $\|R\|\ge\sqrt h-\|S\|>\sqrt{2.4\cdot.13}$.

Otherwise put $r=(t-h)/t$. Then $c-D_0\ge1-t/(1+c)>0$. Write $S_\perp$ for the entire transverse projection. Squaring and subtracting gives
$$
\|S_\perp\|^2/t<e\min(t,1)-tr/(1+c)^2\le e-r/(1+c)^2.
$$
For $t\le1$ the last inequality uses positivity after factoring out $t$. Consequently $r<e(1+c)^2$, $D_0<.32t$, and the absolute sign sum is bounded by $\|S\|+c+D_0<1-.42t+1+.32t<2$. Cauchy gives
$$
\frac{\|S_\perp\|+\sqrt{2.4D_0}}{\sqrt t}
<\sqrt{e[1+2.4(1+c)]}<\sqrt{1-r}=\sqrt{h/t},
$$
using $e[1+2.4(1+c)+(1+c)^2]<1$ on $[0,1]$. This last quartic is checked by the same positive-coefficient substitution for its complement, split at .64. The reverse triangle inequality for the transverse projection proves the claim.

There are now two groups of size $q$. Let $L_0$ be the total within-group loss from perfect overlap and $C_0$ the total cross-group cost. Comparison with squares gives
$$
C_0-L_0\ge\|R\|^2/4,\qquad L_0\le qD_0/2-\|R\|^2/8.
$$
For the latter, the two sums are $A=q e_1+a$, $B=-q e_1+b$, with $-a_1+b_1=D_0$ and $\|a\|^2+\|b\|^2\ge\|R\|^2/2$. The squared overlap loss is $(2q^2-\|A\|^2-\|B\|^2)/4$. As $2.4\ge4q/(2q-1)$, it follows that $(q-1)(C_0-L_0)>L_0$.

Delete one uniform point from each group independently. The costs within groups, between them, and to the singleton are removed with respective probabilities $2/q, 2/q-1/q^2,1/q$. The last category has total cost $q+L_0-C_0$ by the tie. The expected saving is
$$
2q-1+[(q-1)(C_0-L_0)-L_0]/q^2>2q-1.
$$
Some deletion therefore beats $(q-1)^2$ at exponent $p$, a contradiction. This proves strict increase.

## 4. Eventual rigidity via chord sums

Consider any sequence of nontrivial tying minimizers as odd $m\to\infty$, allowing the ambient dimension to vary. Write $\epsilon=2-p$. From (2) and $m\epsilon\to1/\ell$, first $t=O(\delta)$, then $t/\delta\to1$ by reinserting $t=O(1)$ in (2). Thus the gap between $\delta/\epsilon$ and the right side of (2) is $o(mt)$. Equation (1) implies $C=o(t)$. Hence
$$
\max_i\|b_i\|^2\ge \frac{\sum_i\|b_i\|^4}{t}=1-C/t\to1.
$$
Since $\delta\le1$, it follows that $t,\delta\to1$ and $S\to0$ in norm. Set aside the point $X$ of largest transverse square. The remaining transverse squares sum to $o(1)$. Replacing each remaining $a_i$ by its sign changes the sum by $o(1)$. Their integer sign sum thus vanishes eventually. The two groups of size $q$ approach opposite poles.

Let $U,V$ denote those groups and $a,b$ their Euclidean centroids. Set
$$
T=\sum_{u\in U}\|u-a\|^2+\sum_{v\in V}\|v-b\|^2=o(1).
$$
Indeed the centroids minimize squared distance, and total squared distance to the corresponding poles is bounded by twice the transverse sum of squares. Put $a'=a/\|a\|$ and $b'=b/\|b\|$. Replacing each group by its normalized centroid changes $S$ by at most $T$, since
$$
q(1-\|a\|)\le q(1-\|a\|^2)=\sum_{u\in U}\|u-a\|^2,
$$
and likewise for $b$. The squared energy can therefore rise by at most $o(T)$, meaning a bound of the form $o(1)T$, also when $T=0$.

Separate off the squared cost and let
$$
G(w)=(\|w\|/2)^p-\|w\|^2/4.
$$
For unit vectors the excess per pair is $G(x_i+x_j)$. Within-group excess vanishes after replacement and was nonnegative. For pairs involving $X$, the gradient and operator norm of the Hessian of $G$ are $O(\epsilon)$ on a fixed annulus about $\sqrt2$. Taylor expansion around each unnormalized centroid cancels the linear terms, and the change from normalization costs at most $O(\epsilon)T$. The constants are dimension-free since the function is radial.

For the cross pairs take $\rho>0$ tending to zero and bounding all the relevant chord sums in norm, including $a+b$ and $a'+b'$. On $0<\|w\|\le\rho$, the smallest Hessian eigenvalue of $G$ is radial and equals
$$
\frac{p(p-1)(\|w\|/2)^{-\epsilon}-2}{4}
\ge \lambda=\frac{\epsilon}{4}\left[p(p-1)\ln(2/\rho)-(p+1)\right].
$$
This uses $p>1$ eventually. By continuity of the gradient through zero, $G(w)-\lambda\|w\|^2/2$ is convex throughout that ball. Jensen gives
$$
\sum_{u,v}G(u+v)\ge q^2 G(a+b)+\tfrac12\lambda q T.
$$
The gradient is uniformly $O(\epsilon)$ there. Indeed, for $s=\|w\|/2\in[0,1]$, the derivative with respect to $s$ of $s^p-s^2$ is $p s^{p-1}-2s$, and its variation from $p=2$ is $O(\epsilon)$ uniformly for $p\ge3/2$ by boundedness of $s^{1/2}|\ln s|$. Replacing $a+b$ by $a'+b'$ in the Jensen bound costs at most $O(q\epsilon)T=O(T)$. But $q\lambda\to\infty$ because $q\epsilon\to1/(2\ell)$. Thus any positive $T$ would contradict minimality eventually.

Now $U,V$ each consist of a single repeated point. Rotate the two points to $(c,\pm\sqrt{1-c^2})$ in their plane with $c\ge0$. As $S\to0$ in norm we have $2qc\to1$, so the plane is genuinely two-dimensional. The singleton must be in the plane. In dimension greater than two, its projection onto that plane may range over the full closed unit disk. Its variable energy is a strictly concave function of this projection, the sum of positive multiples of two independent affine forms raised to the power $p/2\in(0,1)$. No interior point can minimize it. This proves eventual planarity.

The remaining calculation takes place in the plane. Write $X=(-\cos\phi,\sin\phi)$ with $\phi\to0$. The squared part of the energy has second derivative $qc\cos\phi$. The variable excess is
$$
q[h(z_+)+h(z_-)],\quad h(z)=z^{p/2}-z,\quad
z_\pm=(1-c\cos\phi\pm\sqrt{1-c^2}\sin\phi)/2.
$$
On the arc from zero to $\phi$, uniformly $z_\pm\to1/2$, their first derivatives tend to $\pm1/2$, and their second derivatives tend to zero. Also $h'=O(\epsilon)$ and $h''/\epsilon\to-1$. The full second derivative therefore tends to $1/2-1/(4\ell)>0$. Evenness forces $\phi=0$.

With $v=(1-c)/2$, equality of costs and stationarity give
$$
q c^p+2v^{p/2}=1,\qquad 2q c^{p-1}=v^{p/2-1}.
$$
Thus
$$
\epsilon(c)=\frac{2\ln(1-c/2)}{\ln((1-c)/2)},\qquad
\frac1{2q}=c^{1-\epsilon(c)}(1-c/2),\qquad p_n(m)=2-\epsilon(c).
$$
The function on the right of the middle equation has derivative tending to one as $c\downarrow0$, since $\epsilon(0)=0$, $\epsilon'(0)=1/\ell$ and $c\ln c\to0$. There is a unique small root. The sequence argument permits arbitrary varying dimensions, proving a uniform, though unspecified, cutoff. Expansion at $r=1/(2q)$ gives the same second-order term as in the supplied manuscript,
$$
2-p_n(2q+1)=\frac r\ell+r^2\left[\frac{3}{4\ell}+\frac{\ln r-1}{\ell^2}\right]+O(r^3\ln^2r).
$$

## 5. Audit of the original analytic steps

I found no blocking gap in sections 01–04 and 08–10 of the earlier manuscript after checking the following points.

* The general rank proof works over the complex numbers. Simultaneous row and inverse column scaling differentiates an exponential multiple of each fixed modulus power, so zero entries cause no problem even when $p<1$. At equality, Cauchy gives $Ae_i=s_iPe_i$, as the diagonal fixes the phase. Symmetry of the support follows from the Hermitian projection. On each nonzero pair the two unit moduli force $s_i=s_j$, so the diagonal scaling commutes with $P$. This justifies the final Gram representation.
* The entropy factor $1/4$ in the tangent inequality uses ordered entropy sums and unordered energies. The support coefficient $3/4-\ln 2$ follows from $f(1)=1/4$, $f(0)=\ell/2$, $f'(0)=-(1-\ell)/2$.
* The original angular curvature proof at zero should explicitly state that subtracting the curvature lower bound times the quadratic leaves a continuous derivative monotone on both open sides and hence on the whole interval. The chord-sum argument above removes the angular parameterization until the singleton step.
* The series inversion is consistent. Specifically $\epsilon(c)=c/\ell+[1/(4\ell)-1/\ell^2]c^2+O(c^3)$ and $r=c-c^2/2-c^2\ln c/\ell+O(c^3\ln^2c)$. Since the derivative of the right side tends to one, substituting $c=r+r^2(1/2+\ln r/\ell)$ and estimating the residual gives the claimed error.
* The sequence argument gives no explicit cutoff. A separate quantitative proof in `rigidity-cutoff.md` proposes 1,001 as a sufficient cutoff. It settles neither the precise optimizer for every small odd size nor subsequent phase transitions. The dimension-uniform result does imply $p_n(m)=p_2(m)$ eventually. Whether equality holds at every odd size is a natural further question.

### Reproducibility

Run `python sphere_check.py` with Python 3.9+ and assertions enabled. It uses integer and rational arithmetic throughout to verify the base inequalities, comparison bounds, positivity coefficients and auxiliary quartic. It performs no numerical optimization. It is not a formal proof assistant.

### Sources

The starting point was the [first transition paper](../../Foundations/14-CampaignReadings/research/sources/first-transition.pdf), especially sections 03–10, its corrected note 231 and the pencil calculation. The original real planar conjecture is Ben-Av et al., Conjecture 3.3. The extension above does not claim publication priority.
