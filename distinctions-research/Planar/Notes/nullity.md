# The first transition of repeated-basis energy for $d<N<2d$

*Research note for the Distinctions project, 16 December 2026. Candidate proof, pending independent verification and priority review.*

## Abstract

We obtain a sharp off-diagonal moment inequality for orthogonal projections by associating a probability distribution with each active row. Applied to a projection onto a nullspace, the inequality gives a dimension-independent transition exponent $p_0=\log_2 3$ for every $d<N<2d$. In this range the repeated orthonormal basis minimizes the $p$-frame energy through $p_0$, and a better configuration exists at every larger exponent. We classify equality, including for real or complex matrices with no assumed symmetry. The result treats the first multiplicity in Glazyrin and Park’s Conjecture 5.1. It is independent of the planar argument in the companion manuscript.

## 1. Statement and consequences

For a real or complex $N\times N$ matrix count ordered pairs and set
$$
 F_p(A)=\sum_{i\ne j}|A_{ij}|^p,\qquad
 p_0=\frac{\log 3}{\log 2}.
$$
Write $L_k=(kI_k-\mathbf1\mathbf1^*)/(k-1)$. This is the Gram matrix of a regular simplex of $k$ unit vectors in dimension $k-1$. The two-point simplex is a repeated line with opposite signs. Throughout, equivalence of matrices allows simultaneous row and column permutation and conjugation by a diagonal unitary, with signs in the real case.

**Theorem.** Suppose $1\le d<N$, $r=N-d$, $A_{ii}=1$ and $\operatorname{rank} A\le d$. For $0<p\le p_0$,
$$
                             F_p(A)\ge 2r .
$$

- At $p=p_0$, equality holds exactly for matrices equivalent to a direct sum of $r$ blocks, each $L_2$ or $L_3$, with the unused coordinates forming an identity block.
- At $0<p<p_0$, equality holds exactly for $r$ blocks $L_2$ and an identity block, up to the same equivalence.

When $d<N\le2d$ the repeated-line construction fits, so the bound is sharp. When $d<N<2d$, at least one singleton accompanies the $r$ repeated pairs. Replace one pair and one singleton by $L_3$. The rank stays the same and the bill changes by
$$
                         6\,2^{-p}-2.
$$
This vanishes at $p_0$ and is strictly negative at every $p>p_0$. Thus the threshold is exact throughout the open range. For $N>2d$ the inequality still holds, but the indicated equality configurations do not fit.

**Interpretation.** A factorization through $d$ coordinates allows one vector for each item and a separate linear reader for each item. Then $A_{ij}$ is reader $i$’s response to item $j$, normalized to one on the diagonal. The minimum aggregate interference in the sharp range is attained by a Gram matrix even when readers and items are allowed to differ. The theorem describes the response matrix, leaving freedom in its factorizations.

## 2. An envelope on the probability simplex

Use the conjugate exponent and parameters
$$
 \alpha=\frac{p_0}{p_0-1}=\frac{\log 3}{\log(3/2)},\quad
 a=\alpha-2,\quad
 \tau=\frac{a}{2(1+a)},\quad b=\frac{a(1+a)}{a+2}.
$$
In particular $12/17<a<1$. The lower bound is equivalent to $3^{29}<2^{46}$, and the upper bound follows from $3<(3/2)^3$.

For $0\le x\le1$ define
$$
 g(x)=x\max_{x\le y\le1}\{(xy)^{a/2}-y^{1+a}\},\qquad f(x)=x^{1+a}(1-x).
$$
If $x>0$ the unconstrained maximizer is $y_*=\tau^{2/(a+2)}x^{a/(a+2)}$, by differentiation. It is at most one, and at least $x$ precisely when $x\le\tau$. The constrained maximizer is unique. Consequently
$$
 g(x)=
 \begin{cases}
 (1-\tau)\tau^{a-b} x^{1+b}, & 0\le x\le\tau,\\
 f(x), & \tau\le x\le1 .
 \end{cases}
$$
The formulas and their first derivatives agree at $\tau$, since $b=a-\tau/(1-\tau)$. On the upper branch the maximizing $y$ is $x$.

**Lemma 1.** For any finite probability vector $z$ with at least two available coordinates,
$$
                      \sum_j g(z_j)\le 2^{1-\alpha}.
$$
Equality holds precisely for uniform probability on two or three entries, when available.

*Proof.* First consider $\sum_j f(z_j)$. Write $u=1+a\in(1,2)$. On the positive axis,
$$
 f^{(4)}(x)=u(u-1)(u-2)(u-3)x^{u-4}
 -(u+1)u(u-1)(u-2)x^{u-3}>0 .
$$
At any local maximum two unequal positive entries $v<w$ would satisfy $f'(v)=f'(w)$ and $f''(v)+f''(w)\le0$, by transferring mass between them. Strict convexity of $f''$ gives
$$
 0=\frac{f'(w)-f'(v)}{w-v}
 =\frac1{w-v}\int_v^w f''(x)\,dx
 <\frac{f''(v)+f''(w)}2,
$$
a contradiction. Thus every maximizer is uniform on its support. The value on $k$ equal entries is $(k-1)/k^{1+a}$. As a function of real $k\ge1$ this increases up to $1+1/a\in(2,3)$ and decreases thereafter. At integers 2 and 3 the values agree because $(3/2)^{1+a}=2$. Both give $2^{1-\alpha}$.

Now take a maximizer of $\sum_j g(z_j)$, which exists by compactness. If every positive entry is at least $\tau$, the preceding bound and equality classification apply. Suppose instead that $0<x<\tau$ is an entry. There can be at most one such entry and every other positive entry exceeds $\tau$. Indeed $g$ is strictly convex up to and slightly beyond $\tau$, since its lower branch is a strictly convex power, the derivatives match, and $f''>0$ below $a/(a+2)>\tau$. A mass transfer between two entries in this interval contradicts maximality.

All remaining positive entries must therefore be equal by the same two-coordinate argument for $f$. Write them as $k$ entries $y=(1-x)/k>\tau$. The remaining objective is $G(x)=g(x)+k f(y)$. Put $M=(1+a)/(2+a)$. For $k=1$ we have $y>1-\tau>M$, so $G'(x)=g'(x)-f'(y)>0$. For $k\ge2$ we have $y\le1/2<M$, and both derivatives in the quotient below are positive. Using $f'(y)=y^a[(1+a)-(2+a)y]$ gives
$$
 \frac{d}{dx}\log\frac{g'(x)}{f'(y)}
 =\frac b x+\frac{a}{1-x}-\frac{1}{kM-1+x}>0.
$$
For the last sign,
$$
 \frac{x}{kM-1+x}
 \le \frac{\tau}{2M-1+\tau}
 =\frac{a+2}{3a+4}
 <\frac{23}{52}<\frac{174}{391}< b .
$$
The first rational bound uses the decreasing fraction at $a=12/17$, and the last uses the increasing function $a(1+a)/(a+2)$ there. Any stationary point of $G$ in this open region is therefore a strict local minimum, since $G'$ changes from negative to positive. This excludes the last case. $\square$

## 3. A sharp projection inequality

**Lemma 2.** If $Q=Q^*=Q^2$ is an orthogonal projection of rank $r$, then
$$
                   \sum_{i\ne j}|Q_{ij}|^\alpha\le r\,2^{1-\alpha}.
$$
Equality holds exactly for a direct sum of rank-one projections onto constant vectors on supports of size two or three, and zero on unused coordinates, up to equivalence.

*Proof.* Let $t_i=Q_{ii}=\|Qe_i\|^2$ and $s_{ij}=|Q_{ij}|^2=s_{ji}$. Then
$$
 \sum_j s_{ij}=t_i,\qquad s_{ij}\le t_i t_j,\qquad \sum_i t_i=r.
$$
The middle inequality follows by Cauchy–Schwarz applied to $Qe_i,Qe_j$. Omit all zero rows and their corresponding columns. On an active row put $z_{ij}=s_{ij}/t_i$, so each row is a probability vector with $z_{ii}=t_i$ and $z_{ij}\le t_j$. If only one row is active the bound is strict for $r>0$ by inspection.

For each pair of active coordinates,
$$
 s_{ij}^{a/2}
 =\sqrt{(z_{ij} t_j)^{a/2}(z_{ji}t_i)^{a/2}}
 \le\frac{(z_{ij}t_j)^{a/2}+(z_{ji}t_i)^{a/2}}2 .
$$
Multiply by $s_{ij}$ and sum over all ordered pairs, including the diagonal. Subtract the diagonal exactly using
$\sum_j t_j^{2+a}=\sum_{i,j}s_{ij}t_j^{1+a}$.
By symmetry of $s$ and the definition of the envelope,
$$
\begin{aligned}
 \sum_{i\ne j}|Q_{ij}|^\alpha
 &\le \sum_{i,j}s_{ij}\big[(z_{ij}t_j)^{a/2}-t_j^{1+a}\big]\\
 &\le \sum_i t_i\sum_j g(z_{ij})
 \le r\,2^{1-\alpha}.
\end{aligned}
$$

In equality, every active row is uniform on two or three indices, including itself. Every positive $z_{ij}$ exceeds $\tau<1/4$, so the unique maximizer in the envelope requires $t_j=z_{ij}$. Thus $s_{ij}=t_i t_j$ whenever positive. The nonzero vectors $Qe_i$ are pairwise either parallel or orthogonal. Their parallel classes give the blocks after permutation. Each block has rank one and diagonal $1/k$ on its $k$ coordinates, hence becomes $\mathbf1\mathbf1^*/k$ by phase conjugation. Conversely each such block attains the bound. $\square$

## 4. Proof of the theorem

Choose an orthogonal projection $Q$ of rank $r$ onto an $r$-dimensional subspace of $\ker A$. Then $AQ=0$ even when $A$ is neither Hermitian nor positive semidefinite. In particular
$$
 r=\left|\sum_{i\ne j} A_{ij}Q_{ji}\right|
 \le F_{p_0}(A)^{1/p_0}
       \left(\sum_{i\ne j}|Q_{ij}|^\alpha\right)^{1/\alpha}
 \le F_{p_0}(A)^{1/p_0}\left(r2^{1-\alpha}\right)^{1/\alpha}.
$$
The first equality follows from the trace, including the diagonal $\sum_i Q_{ii}=r$. Hölder uses $Q_{ji}=\overline{Q_{ij}}$. Raising to $p_0$ gives $F_{p_0}(A)\ge 2r$.

For equality, use Lemma 2 to put $Q$ in block form with positive entries within each nonzero block. Transform $A$ by the identical permutation and phase conjugation. Equality in Hölder forces all off-diagonal entries of $A$ outside those blocks to vanish. The moduli of the off-diagonal entries within a block are constant. Equality in the triangle inequality and the negative trace sum force their phases to be negative real. The equation $AQ=0$ makes each row sum within the block zero, so the common off-diagonal entry is $-1/(k-1)$. Conversely $F_{p_0}(L_2)=F_{p_0}(L_3)=2$, proving sufficiency.

For smaller $p$, entrywise comparison with $p_0$ is immediate for Gram matrices of unit vectors. For general unit-diagonal rank-constrained matrices, minimize $F_p$ on that set. A minimum exists since the constraint is closed and finite sublevel sets are bounded. At a minimizer the row and column sums of $p$th powers of moduli agree at each index $i$. To see this, multiply row $i$ by $e^t$ and column $i$ by $e^{-t}$ and differentiate the resulting energy at zero. Denote the common total, including the diagonal, by $h_i>0$.

If $w=|A_{ij}|^p>0$, replace column $i$ by column $j$ divided by $A_{ij}$. This preserves the diagonal and cannot increase rank, so $h_i\le h_j/w$. Replacing row $j$ by row $i$ divided by the same entry similarly yields $h_j\le h_i/w$. Hence $w\le1$. At a minimizer, therefore, $F_p\ge F_{p_0}\ge2r$. Equality for $p<p_0$ forces each modulus to be zero or one and excludes every triangle block. $\square$

## 5. Scope and relation to earlier results

- Park, *Frame Potentials and Orthogonal Vectors*, Conjecture III.1 and Glazyrin and Park, *Repeated minimizers of p-frame energies*, Theorem 3.2 and Conjecture 5.1 formulate the surrounding problem. Theorem 3.2 gives a sufficient range depending on excess. In the notation $N=qd+s$, $0<s<d$, the present argument gives the exact transition for $q=1$. The repeated configuration has ordered cost $d q(q-1)+2qs$ by counting. We use that count in interpreting the threshold question.
- Glazyrin, *Moments of isotropic measures and optimal projective codes*, Theorem 7 records the Bukh–Cox duality used here. Rescaling the kernel projection as the Gram matrix of a tight frame gives the same Hölder inequality. The step to scrutinize for originality is Lemma 2, the off-diagonal bound at a particular dual exponent.
- Xu and Xu, *The minimizers of the p-frame potential*, Theorem 1.2, Lemma 2.1 classify the phases for $N=d+1$. Their proof uses a unit null vector. Here the rank-$r$ projection, row probabilities, edge inequality and scalar envelope supply the arbitrary-nullity argument. No claim of priority is made for the nullspace method or the simplex competitors.
- Ben-Av et al., *Phase transitions for the minimizers of the p-frame potentials in the real plane*, Conjecture 3.3 ask about $d=2$ and increasing odd cardinalities. The present theorem intersects their family at $N=3$. The higher planar cardinalities require a different argument.

This note does not establish the dimension-independent exact threshold for $q\ge2$. A focused search located the precedents above but does not settle whether the projection inequality or the stated generalization has appeared elsewhere. Independent mathematical review remains necessary.
