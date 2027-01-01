# A finite cutoff for the first nontrivial tie

*Research addendum to the sphere extension. This is an analytic argument for independent review. It is outside the Lean development.*

The eventual rigidity argument can be made quantitative. The estimates below give a sufficient cutoff of **1,001 vectors**, uniformly in the ambient dimension. This number comes from convenient inequalities. The argument gives no reason to expect it to be sharp.

## Claim and assumptions

Let $m=2q+1\ge1001$, $n\ge2$ and $x_i\in S^{n-1}$. Use the unordered energy
$$
 J_p=\sum_{i<j}\left\|\frac{x_i+x_j}{2}\right\|^p.
$$
At its first transition $p=p_n(m)$, the repeated antipodal optimum costs $q^2$. Take any nontrivial tying minimizer. Up to orthogonal transformation and relabeling it consists of one point $(-1,0)$ and $q$ copies of each of $(c,\pm\sqrt{1-c^2})$ in a plane. The equations determining $p,c$ below have a unique solution in the indicated small interval. In particular $p_n(m)=p_2(m)$ for these sizes.

In this proof $\ell=\ln2$, $\epsilon=2-p$, $S=\sum_i x_i$, and $\delta=1-\|S\|^2$. In the principal splitting $x_i=(a_i,b_i)\in\mathbb R\oplus\mathbb R^{n-1}$, write $t=\sum_i\|b_i\|^2$, $C=\sum_i a_i^2\|b_i\|^2$. We use the following conclusions of the sphere argument, with its ordered entropy $H$.

$$
\begin{gathered}
 0<\delta\le\min(t,1),\quad
 \epsilon H\le\delta,\quad
 \epsilon\le1/(m\ell-1),\\
 H\ge t[\ell\max(m-t,m/2)-(1-\ell)],\\
 H\ge t[\ell(m-t)-(1-\ell)]+.113(m-4t)C
 \quad\text{for }4t\le m.
\end{gathered}\tag{1}
$$

The real planar line case follows by doubling angles. The proof below does not require the strict monotonicity theorem.

## 1. A sharper comparison at all these sizes

Write $s=m-1$, $A=\ln s$, $B=\ln(2s/(s-1))$ and set
$$
 K=m\ell+\ln m+.05.
$$
The planar competitor with singleton $(-1,0)$ and two clusters $(1/s,\pm\sqrt{1-1/s^2})$ strictly improves on $q^2$ at exponent $2-1/K$ exactly when
$$
 e^{A/K}-1+2(s-1)(e^{B/(2K)}-1)<1.
$$
Using $e^v-1\le v/(1-v)$ for $0\le v<1$, it suffices that
$$
 A+\frac{A(A-B/2)}{K-A}+(s-1)B+B/2<K.
$$
Indeed this is the bound after multiplication by $K-B/2$. Since $K-A>m\ell$, the fraction is at most $\ln^2 m/(m\ell)<.069$. Also $(s-1)B<(m-2)\ell+1$ and $B/2<.348$. The remaining margin follows from $1+.069+.348-2\ell<.05$. This proves
$$
 \epsilon>1/K,\qquad .71<q\epsilon<.723,\qquad 1.998<p<2.
 \tag{2}
$$
For the numerical bounds here and below, use $.693<\ell<.6932$, $\ln1000<6.91$, and monotonic decrease of $\ln m/m$ and $\ln^2 m/m$ for $m\ge1000$.

## 2. Concentration with explicit errors

From (1) and $H<K\delta$, first $t<3$ by using $m/2$ in the maximum. Set
$$
 \alpha=1-\delta/t,\quad
 h=\max_i\|b_i\|^2,\quad
 \beta=1-h.
$$
Both $\alpha,\beta$ are nonnegative. Since $C/t\ge\beta$, (1) gives
$$
 K\alpha+.113(m-4t)\beta
 <\ln m+.05+1+\ell(t-1).
 \tag{3}
$$
Using $t<3$ gives $\alpha<.014$, so $t\le1/(1-\alpha)<1.015$. Reinsert this in (3). We obtain
$$
 1.02\alpha+\beta
 <\frac{\ln m+.05+1.011}{.113(m-4.1)}
 <.071.
$$
The first inequality uses $K>1.02\cdot.113(m-4.1)$. For the second, the quotient decreases with $m$, and the claim already holds at 1000. Since $t\ge h$ and $\alpha/(1-\alpha)\le1.02\alpha$,
$$
 t-h<.071,\qquad \|S\|^2=1-\delta<.071,\qquad \|S\|<.267.
 \tag{4}
$$

Set aside the point $X$ realizing $h$. Its first coordinate has magnitude $\sqrt\beta<.267$. Round every other point's first coordinate to its sign. The sum changes by at most $(t-h)/(1+\sqrt{1-.071})<.037$. Thus its rounded absolute sum is at most $.267+.267+.037<2$, so the signs split evenly. Call the two groups $U,V$ and the first unit axis $e_1$. We also have
$$
 \sum_{u\in U}\|u-e_1\|^2+
 \sum_{v\in V}\|v+e_1\|^2
 \le\frac{2(t-h)}{1+\sqrt{1-.071}}<.073.
 \tag{5}
$$

## 3. Collapse both groups to their normalized means

Let $a,b$ be the group centroids, $a',b'$ their normalizations, and
$$
 T=\sum_{u\in U}\|u-a\|^2+\sum_{v\in V}\|v-b\|^2.
$$
Then $T<.073$. The contribution of $U$ to $T$ is $q(1-\|a\|^2)$, and likewise for $V$. As $q\ge500$, both mean lengths exceed .999. Consequently
$$
 q(\|a-a'\|+\|b-b'\|)\le.501T.
 \tag{6}
$$

Replace each group by copies of its normalized mean. We compare the squared part $J_2$ and the pairwise excess $G(w)=(\|w\|/2)^p-\|w\|^2/4$, evaluated at chord sums $w=x_i+x_j$. Put $r=\|w\|/2$. The replacement changes the total vector sum by at most $.501T$. Since $J_2=q^2+(\|S\|^2-1)/4$, the squared part rises by at most
$$
 \left(.267\cdot.501/2+.501^2\cdot.073/4\right)T<.072T\quad(T>0).
$$

**Within groups.** By (5), two points in one group have squared distance at most $2\cdot.073$. Hence $r^2\ge.96$ for their chord sum. The excess satisfies
$$
 G(w)\ge\epsilon r^2\ln(1/r)
      \ge \epsilon\frac{.96}{8}\|x_i-x_j\|^2 .
$$
The unordered squared distances in the two groups sum to $qT$. All within-group excess disappears, saving at least $.12q\epsilon T$.

**Across groups.** For $u\in U,v\in V$ we have $\|u+v\|^2\le2\cdot.073$, hence $r<.192$. On that ball away from zero the smallest Hessian eigenvalue is radial, with value
$$
 \frac{p(p-1)r^{-\epsilon}-2}{4}
 \ge\frac{\epsilon}{4}
       \left[p(p-1)\ln(1/r)-(p+1)\right]
 \ge .07\epsilon.
$$
Here $\ln(1/.192)>1.65$. Continuity of the gradient through zero extends convexity of $G(w)-.035\epsilon\|w\|^2$ to the whole ball, by restriction to line segments. Since $\sum_{u,v}\|u+v-a-b\|^2=qT$, Jensen's inequality saves at least $.035q\epsilon T$ when replacing the cross terms by $q^2G(a+b)$.

It remains to replace $a+b$ by $a'+b'$. Both sums have norm at most $(1.267+.501\cdot.073)/q$ by (4), (6) and $q(a+b)=S-X$. Throughout this segment $r<.0014$. For $0<r\le1$, differentiating with respect to the exponent and applying the mean value theorem yields
$$
 \|\nabla G(w)\|
 \le \epsilon r^{.998}\bigl(|\ln r|+1/2\bigr).
 \tag{7}
$$
For $r\le.0014$ the right side is at most $.02\epsilon$, including the continuous extension at zero. Indeed $r^{.998}(\ln(1/r)+1/2)$ is increasing up to .0014, and $\ln(1/.0014)<7$. Thus normalizing the centroids costs at most $.02\cdot.501q\epsilon T$.

**Pairs involving $X$.** The group points, their centroids, the normalized centroids and the segments used in each group all lie within $\sqrt{.073}$ of their corresponding pole. For the normalized centroids this follows because normalizing increases their projection on that pole. Since $|X\cdot e_1|<.267$, adding $X$ gives $r\in[.46,1]$ on all these segments. There $\|\nabla G\|\le\epsilon$ by (7) and $\max_{0<r\le1}r^{.998}\ln(1/r)=1/(.998\exp(1))$. Also $\|\nabla^2G\|_{\rm op}\le2\epsilon$. To see the latter, differentiate the radial and tangential eigenvalues $(p(p-1)r^{p-2}-2)/4$ and $(p r^{p-2}-2)/4$ in $p$, using $1.998\le p\le2$. Taylor expansion about each centroid cancels the linear terms and costs at most $\epsilon T$. Normalization costs at most $.501\epsilon T$. Together these are bounded by $2\epsilon T$.

For $T>0$ the two guaranteed savings sum to at least $.155q\epsilon T>.110T$. The three possible increases sum to at most $(.072+.02\cdot.501\cdot.723+2\cdot.002)T<.084T$. This contradicts minimality. Thus $T=0$.

## 4. Locate the singleton and identify the root

The groups now consist of two unit vectors $u,v$. Write them as $(c,\pm\sqrt{1-c^2})$ in their plane, with $c=\|u+v\|/2$. Since $\|S\|<.267$, we have $.733<2qc<1.267$, in particular $0<c<.002$. The two vectors span a plane. If $n>2$, the projection of $X$ to that plane can range over its unit disk. The variable cost is strictly concave in that projection, since it is a positive linear combination of powers with exponent $p/2\in(0,1)$ of two independent nonnegative affine forms. A minimum cannot occur in the interior. Thus $X$ lies in the same plane.

Write $X=(-\cos\phi,\sin\phi)$, reflecting the second axis if necessary so that $0\le\phi<\pi/2$. This range and $\sin\phi<.267$ follow from (4) and $2qc>.733$. Along $0\le\theta\le\phi$ the squared part has second derivative $qc\cos\theta$. At the endpoint $2qc\cos\phi=(1+(2qc)^2-\|S\|^2)/2\ge1-\|S\|$, so this derivative exceeds $.733/2$ throughout.

Set $f(z)=z^{p/2}-z$ and
$$
 z_\pm=(1-c\cos\theta\pm\sqrt{1-c^2}\sin\theta)/2.
$$
The variable part of the excess is $q(f(z_+)+f(z_-))$. On this arc $z_\pm>.36$ and $(z_\pm')^2=z_\pm(1-z_\pm)$. Therefore
$$
 \sum_\pm f''(z_\pm)(z_\pm')^2
 =-\frac{\epsilon p}{4}\sum_\pm z_\pm^{-\epsilon/2}(1-z_\pm)
 \ge -\frac{\epsilon}{2}\cdot1.002\cdot1.002.
$$
Also $f'(z)\ge-\epsilon/2$ for $0<z\le1$. Since $f'$ decreases, $z_+\ge z_-$ and $\sin\theta\ge0$, the terms involving $\sin\theta$ in $\sum_\pm f'(z_\pm)z_\pm''$ have a nonnegative sum. The remainder is at least $-\epsilon c/2$. Thus the full second derivative exceeds
$$
 .733/2-.504q\epsilon>.733/2-.504\cdot.723>0.
$$
The function is even, so a minimum forces $\phi=0$.

With $v_0=(1-c)/2$, equality of costs and stationarity with respect to $c$ give $qc^p+2v_0^{p/2}=1$ and $2qc^{p-1}=v_0^{p/2-1}$. Equivalently,
$$
 \epsilon(c)=\frac{2\ln(1-c/2)}{\ln((1-c)/2)},\qquad
 c^{1-\epsilon(c)}(1-c/2)=1/(2q),\qquad p=2-\epsilon(c).
$$
The determining system has a unique solution with $0<c<.002$. For $N=-2\ln(1-c/2)$, $D=-\ln((1-c)/2)$, one has $0<N<.003,\ N'\ge1,\ D>.693,\ D'<1.003$. Hence $\epsilon=N/D<.005$ and $\epsilon'>0$. The logarithmic derivative of the middle left side, multiplied by $c$, is
$$
 1-\epsilon-c\epsilon'\ln c-c/(2-c)>0.
$$
Existence follows from the tie. The determining equations are independent of dimension, completing the argument.

## Scope

The bounds above depend on the entropy, parity and existence-of-tie arguments in the sphere note. The constants cover all odd $m\ge1001$ simultaneously. A lower cutoff or a proof at every odd size would require further work. This argument concerns the first transition of the displayed sphere energy. It does not classify the subsequent minimizers.

The companion script `cutoff_check.py` verifies the scalar margins with integer and rational arithmetic, including Taylor bounds on exponentials. The geometric steps require the argument above.
