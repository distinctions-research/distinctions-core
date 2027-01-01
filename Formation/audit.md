# Joint reliability under many parity inspections

This note uses the notation, free comparison state and bounded commutator identity of Sweep.md. The work consists of one charge, with a smooth packet supported on $w\ge cN$ consecutive active cells as in Theorem U. The following bound concerns a stronger test than inspecting one selected date.

## Claim

Set $T=Ng$, $g\to\infty$, $g=o(N)$, $\lambda g^2\to0$, and take $m$ alternating parity inspections, each at a predicted extremum $3\lambda t_j\in(\pi/2)\mathbb Z$, up to time $T$. The inspections can be any subsequence of the predicted tests with the corresponding color kept. If

$$
 \lambda^3 g\sqrt m\longrightarrow0,
 \tag{A1}
$$

the probability that **every** inspection is correct tends to one. At every intermediate time the unnormalized state of the branch passing all tests so far converges in norm to the original undisturbed comparison state, uniformly in the date. Thus the same branch retains the limiting table distribution and the large chart. Each projection here asks only for the color, leaving location unresolved. In the dressed realization these projections implement the tests of the prepared parity banks of LXVII. The tests are an optional external audit and are absent from the ordinary closed dynamics.

For all $m=\lfloor6\lambda T/\pi\rfloor$ extrema the extra sufficient condition is $\lambda^7 N g^3\to0$. In particular with $g=N^\alpha,\ \lambda=N^{-\beta}$, the conditions for arbitrarily many successful checks include

$$
 0<\alpha<1,\qquad
 \max\{2\alpha,(1+3\alpha)/7\}<\beta<1+\alpha .
$$

For $\alpha\ge1/11$ the extra lower bound on $\beta$ adds nothing. The estimates are sufficient only. A shorter variant of the proof below already gives the weaker additional condition $\lambda^3T\to0$.

## 1. Carry the loss explicitly

As in Sweep, use the integer line with $H=D+W$ after freezing the outer work blocks at $\pm\lceil12T\rceil$, with $D=S+S^*$, $b=\lceil40(g+1)\rceil$ and $\|W\|\le3\lambda$. The comparison with the cycle is uniform even with inspections. In the series ordered by table hops, each insertion of a color projection has norm at most one and does not change the table. The time integrals for $n$ hops distributed among the subintervals still sum to $T^n/n!$. Terms that can leave the common interval have exponentially small total norm. The same reasoning applies on any prefix.

Write $z(t)$ for the exact, unnormalized all-correct branch, starting from the localized table and the prescribed input. Its evolution is unitary between tests. At a test with correct-color projection $P_j$ set $z_j^+=P_j z_j^-$, $d_j=\|(1-P_j)z_j^-\|$. Then

$$
 \sum_j d_j^2\le1,\qquad \sum_j d_j\le\sqrt m .
 \tag{A2}
$$

The square of the norm at any time is the unconditional survival probability. These equalities of interpretation use the projection postulate for the audit, or an isometric copy of each binary outcome. No outcome probability is renormalized during the proof.

## 2. A smoothing estimate that tolerates the jumps

Fix $0<\delta<1/5$, $\nu=2-\delta$. Take a real smooth $f$, between zero and one, supported in $[-2+2\delta,2-2\delta]$, equal to one on $[-2+3\delta,2-3\delta]$. For $n\ge0$ define

$$
 f_n(x)=(x/\nu)^n f(x),\qquad w_n(t)=f_n(H)z(t).
$$

On the support of $f$ the absolute ratio is strictly below one. Consequently all derivatives through any fixed order of the $f_n$ are bounded uniformly in $n$ at fixed $\delta$. Fourier inversion and three integrations by parts give $\sup_n\int |s|\,|\widehat f_n(s)|ds<\infty$. Duhamel comparison of the two unitary groups gives

$$
 \|f_n(H)-f_n(D)\|\le C_\delta\lambda,\qquad
 \|P_j f_n(H)(1-P_j)\|\le C_\delta\lambda .
 \tag{A3}
$$

The second inequality uses commutation of $D$ with the color projection. Between tests $w_n$ evolves under $H$, with $Hw_n=\nu w_{n+1}$ at all dates away from jumps.

Use the observable $B_a=(C_aV+VC_a)/2$ from Sweep, $\|B_a\|\le2$. It commutes with every color projection, since $C_a$ depends on table and cell, and $V=i(S^*-S)$ shifts only the table. For $G=f_n(H)$, the operator $G B_a G$ has norm at most two and its off-diagonal color block has norm $O_\delta(\lambda)$ by (A3). Thus dropping the wrong component of $z_j^-$ changes $\langle w_n,B_a w_n\rangle$ by at most

$$
 2d_j^2+C_\delta\lambda d_j .
 \tag{A4}
$$

This estimate charges the actual loss, including the cross term. A bound of order $\lambda$ at every test irrespective of loss would be too large.

Set $I_a(w)=\int_0^T\langle w(t),R_a w(t)\rangle\,dt$ and

$$
 M_*=\sup_{n\ge0,a}\{I_a(w_n)+I_{a+1}(w_n)\}.
$$

This supremum is finite since $\|w_n\|\le1$. Integrate the commutator identity (S2) separately on each subinterval, then sum. Its positive term is $2(I_a+I_{a+1})$. The cross term with $H$ is bounded by $\nu M_*$ using Cauchy–Schwarz on $w_n,w_{n+1}$. The remaining estimates in section 2 of Sweep use only the row and column bounds and the integrated local masses. They give $8T/N+C\lambda b(M_*+T/N)$. The two outer boundaries cost at most four. The **total** cost of interior jumps is at most $2+C_\delta\lambda\sqrt m$ by (A2) and (A4). Taking the supremum and absorbing $C\lambda b M_*$ for large size gives

$$
 M_*\le C_\delta(1+g+\lambda\sqrt m).
 \tag{A5}
$$

This replaces the use of a single invariant spectral interval. The measured state need not remain in any such interval.

## 3. Keep the comparison away from the energy cutoff

Write $U$ for the isometry from the table times a two-dimensional color space into the one-charge work space that places the two respective colors on $u_B,u_W$. Define

$$
 H_c=D\otimes I+I\otimes
 \begin{pmatrix}0&3i\lambda\\-3i\lambda&0\end{pmatrix}.
$$

The fixed-table bounds in section 4 of Sweep give a uniform operator estimate, including the frozen exterior,

$$
 \|HU-UH_c\|\le C\lambda(b/w+1/\sqrt w)=:\epsilon .
 \tag{A6}
$$

Here the exceptional term always occupies a single white mode, though in the frozen region it need no longer be at relative index zero. On the entire line Fourier inversion as above gives
$\|f(H)U-Uf(H_c)\|\le C_\delta\epsilon$.

Take another smooth filter $r$ between zero and one, supported on $[-2+4\delta,2-4\delta]$, equal to one on $[-2+5\delta,2-5\delta]$. Define

$$
 y_r(t)=Ue^{-itH_c}[r(D)|0\rangle\otimes |B\rangle].
$$

It differs uniformly from the unfiltered comparison $y(t)$ of (S4) by $O(\delta^{1/4})$, since the free table spectral measure at zero is the law of $2\cos p$ with uniform $p$. For large $N$ we have $3\lambda<\delta$, so $f(H_c)$ is the identity on this auxiliary trajectory. It follows that

$$
 \|(f(H)-I)y_r(t)\|\le C_\delta\epsilon .
 \tag{A7}
$$

At every predicted test $P_j y_r=y_r$. Therefore the **sum** of the absolute jumps of $\langle y_r,w_0\rangle$ is at most
$C_\delta\epsilon\sum_j d_j\le C_\delta\epsilon\sqrt m$.
Indeed a jump is the inner product of $-f(H)y_r$ with the discarded component. This costs less than the general off-diagonal estimate because the comparison packet sits strictly within the retained spectral interval.

The slightly spread input $r(D)|0\rangle$ causes no boundary problem. Its table coefficients are Fourier coefficients of the smooth periodic function $r(2\cos p)$, so outside $|k|\le T$ their total norm is $O_{\delta,p}(T^{-p})$ for every fixed power $p$. Free propagation of the remaining part up to $T$ into the frozen region costs an exponentially small tail by counting hops. These estimates apply at all intermediate dates.

## 4. Integrate the overlap

Between tests the derivative of the overlap $\langle y_r,w_0\rangle$ is controlled by the residual of $y_r$. Its distributed part costs $C\lambda bT/w$. Its exceptional part of norm at most $C\lambda/\sqrt w$ is supported at relative index zero on the unfrozen region. Cauchy–Schwarz in time bounds its cost by $C\lambda\sqrt{T M_*/w}$. Include the jump estimate and the negligible exterior term to obtain the following bound on the entire change on any prefix,

$$
 C\lambda bT/w+C\lambda\sqrt{T M_*/w}
       +C_\delta\epsilon\sqrt m+o(1)
 \le C_{\delta,c}\left[
 \lambda g^2+\lambda\sqrt{g(1+g+\lambda\sqrt m)}
 +\lambda(g/N+N^{-1/2})\sqrt m\right]+o(1).
$$

The first term vanishes by hypothesis, the second by (A1) together with $\lambda g^2\to0$. For the last term the number of extrema is $O(1+\lambda T)$. Thus it is bounded by a constant times
$\lambda(g/N+N^{-1/2})+\lambda^{3/2}(g^{3/2}/\sqrt N+\sqrt g)$, which tends to zero already under the basic hypotheses of Sweep.

By (A7), replacing $w_0=f(H)z$ with $z$ **in this overlap** costs at most $C_\delta\epsilon$ at any chosen date. Replacing $y_r$ with $y$ costs at most $O(\delta^{1/4})$. The initial unfiltered overlap equals one. Taking the size limit followed by $\delta\downarrow0$ gives $\operatorname{Re}\langle y,z\rangle\to1$ uniformly. Since $\|z\|\le1=\|y\|$, this proves the claim.

For the shorter variant, use $y$ throughout and (A3) at each jump, costing $C_\delta\lambda\sqrt m$. The initial spectral tails of $y$ under $H_c$ have the same small bound used above. This suffices when $\lambda^3T\to0$. The inner cutoff in the main proof improves the range of validity.

At a chosen extremum the ideal mass per cell is at most $2/(w+1)=O(1/N)$. Hence a vanishing excluded fraction of roots also gives vanishing probability of finding the operating packet at an excluded root, by the same norm comparison. This is a joint geometry and work statement about a chosen test date. A simultaneous location measurement during the sequence would refine the color projections and is outside the proof.

