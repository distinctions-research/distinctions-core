# Addendum · Later simplex phases when the blocks fit

*This argument uses the notation and the proof of the companion note on the first transition for $d<N<2d$. It is a research draft.*

## A wider range of exponents

For $1<p<2$ and $r=N-d$, the following bound extends the first-transition argument:
$$
             F_p(A)\ \ge\ r\min_{2\le k\le N} k(k-1)^{1-p}.
$$
Equality occurs exactly for a direct sum of $r$ simplex Gram blocks $L_{k_j}$ of minimizing sizes, plus singleton coordinates, up to simultaneous permutation and phase conjugation. Thus the bound is sharp whenever $r$ times the smallest minimizing size is at most $N$. This includes all $N=d+1$, recovering the phases of Xu and Xu's Theorem 1.2. For arbitrary excess the bound need not give the exact optimum once the blocks no longer fit.

For example, if $3r\le N$, then immediately above $p_0=\log 3/\log 2$ the optimal configuration consists of $r$ equilateral triangles and $N-3r$ independent singleton directions. The triangle phase extends through $p=\log 2/\log(3/2)$. At that endpoint tetrahedral blocks can also tie if there is room. In general the neighboring costs for sizes $k,k+1$ cross at
$$
 p_k=\frac{\log((k+1)/(k-1))}{\log(k/(k-1))}.
$$
The cost $x(x-1)^{1-p}$ decreases and then increases for $x>1$, changing direction at $x=1/(2-p)$. Hence at a tie of adjacent integers all other sizes have strictly higher cost.

## The only extra estimate needed

For $1<p\le p_0$ the conclusion follows from the companion theorem and the fact that the minimizing block size is 2 below $p_0$, with size 3 joining at $p_0$ if available. For $p_0<p<2$ put
$$
 \alpha=p/(p-1),\quad a=\alpha-2,\quad
 C=\max_{2\le j\le N} (j-1)j^{-1-a}.
$$
We prove Lemma 1 of the companion note with $2^{1-\alpha}$ replaced by $C$. In fact the argument works for $0<a<1$. Keep
$$
 \tau=\frac{a}{2(1+a)},\quad b=\frac{a(1+a)}{a+2},\quad
 M=\frac{1+a}{2+a},\quad H(x)=x^a(1-x),\quad f(x)=xH(x).
$$
The envelope $g$ is unchanged. The maximizers of $\sum f(z_j)$ are uniform on maximizing supports by the strict convexity of $f''$ proved in the note. It suffices to exclude a maximizer of $\sum g(z_j)$ having a positive entry below $\tau$.

**Small available supports.** Suppose $w=1/N\ge 2\tau$. The tangent $T$ to $f$ at $w$ has $T(0)=w^{1+a}[(1+a)w-a]\ge0$. Since $f$ is strictly concave above $a/(2+a)<2\tau$, the tangent dominates there, with equality only at $w$. On the interval from zero to $a/(2+a)$ the function $f$ is convex. Endpoint comparison therefore gives the same domination throughout. In particular $T(\tau)>f(\tau)=g(\tau)$. Convexity of $g$ on $[0,\tau]$ gives $T>g$ on $(0,\tau]$. Summing the tangent bound rules out a maximizer with any such positive entry.

**All other supports.** Now $1/N<2\tau$. We have $H(\tau)< C$, since for $j=\lceil1/(2\tau)\rceil\le N$ the reciprocal $1/j$ lies strictly above $\tau$ and at most $2\tau$, the maximizer of $H$. In particular $g(x)/x<H(\tau)<C$ for $0<x<\tau$.

As in the companion proof a maximizing vector with a small positive entry must consist of a single $x\in(0,\tau)$, followed by $k$ copies of $y=(1-x)/k>\tau$ and any number of zeroes. The case $k=1$ is excluded by the first derivative. For $k\ge2$ consider
$$
 D=\frac{d}{dx}\log\frac{g'(x)}{f'(y)}
   =\frac b x+\frac a{1-x}-\frac1{kM-1+x}.
$$
Whenever $D>0$ a stationary point is a strict local minimum.

- For $k\ge4$ it suffices that $b>\tau/(4M-1+\tau)$. On clearing positive denominators, this reduces to $a^2(7a^2+18a+12)>0$.
- For $k=3$ and $a\ge1/3$, similarly $b>\tau/(3M-1+\tau)$ reduces to $5a^3+12a^2+6a-2>0$. For $a<1/3$, $y>(1-\tau)/3>1/4\ge2\tau$, hence $H(y)<H(1/4)\le C$. Since $g(x)/x<C$ too, the weighted average of the two ratios is below $C$.
- For $k=2$ and $a\ge4/7$, the sign of $D$ is that of
  $$
  (2a+4)x^2+(a^2+2a-4)x+a^2.
  $$
  The discriminant $a^4-4a^3-20a^2-16a+16$ decreases on $(0,1)$ and equals $-752/2401$ at $4/7$. Thus $D>0$. For $a<4/7$, $y>(1-\tau)/2>9/22>2\tau$. Hence $H(y)<H(9/22)<H(1/3)\le C$. The middle comparison follows from $(39/44)^7(27/22)^4<1$. Again the weighted average is below $C$.

These alternatives exclude every maximizer with a small positive entry. The bound is attained on a maximizing uniform support of $f$ since $g\ge f$. A positive common entry on such a support exceeds $\tau$, by the same bound on $H(\tau)$ or by the small-support tangent argument.

## Conclusion

Pad each row distribution with zeros for the inactive columns so that the available support size in the bound is always $N$. Lemma 2 of the companion proof now gives $\sum_{i\ne j}|Q_{ij}|^\alpha\le r C$, with rank-one blocks of the maximizing sizes as the equality cases. The trace and Hölder argument gives $F_p(A)\ge r C^{1-p}$. This is the claimed finite minimum. The equality analysis is unchanged because each block has diagonal $1/k$ and every off-diagonal term is paired with the transposed entry of the projection in the trace. Direct calculation verifies sufficiency, including mixtures at an adjacent tie. Across tied sizes the Hölder proportionality factor is the same, since $k^\alpha/(k-1)^p=[k(k-1)^{1-p}]^\alpha$.

This describes a range of exact minima while $N\le 2d$. It does not solve the higher-multiplicity threshold question of Glazyrin and Park.
