# Transport with matter present from the start

This supplement contains the analytic core of Recursion LXVIII. Take a family of time-independent Hamiltonians on the unprimed single-cone branch of LXVII. Choose units κ=1, denote the ratio h/κ by λ>0 and take N even for the two-bank test. In the undressed charge-q space
$$
 H=D+W,\qquad D=S+S^*,\quad S|k\rangle=|k+1\rangle,\qquad
 W_k=\lambda\,d\Gamma(A_k).
$$
Here $A_k$ has upper-right block $i(P+M_k)$, lower-left its adjoint and zeros on the diagonal blocks. $P_{ij}=[j=i]+[j=i+1]$ and $M_k$ is the partial permutation for the mobile claimants. Thus $\|A_k\|\le3$. Use the antisymmetric subspace of q tensor factors with $d\Gamma(A)=\sum_j A^{(j)}$. The physical dressing is a controlled unitary diagonal in table and occupation labels. All statements allow spectator factors, including purifications for estimates only.

**Theorem S.** Suppose $T=Ng,\ g\to\infty,\ g=o(N)$, $q\ge1$ and $\lambda qg^2\to0$. Start at table 0, with arbitrary matter in that sector. At time T the signed table displacement divided by T converges in distribution to $-2\sin P_0$, with $P_0$ uniform on a full turn. The sign can be reversed by Fourier convention. This holds uniformly over initial matter. A uniform root then supports the affine honeycomb chart to radius $R=o(\min(g,N/g))$ with probability tending to one.

## 1. Work on the line

Lift the table to the integers. Freeze its diagonal blocks beyond $K=\lceil 12T\rceil$ at the corresponding boundary values. This cut precedes the period boundary $N(N-1)/2$ for large N. In the interaction picture of the diagonal operator, hopping still has norm at most two and changes k by one. The cost of truncating both evolutions at fewer than K hops is at most twice $\sum_{j\ge K}(2T)^j/j!$, exponentially small. This controls probability comparisons by identifying the internal interval. From now on use the extended operator.

Write $k=s(N-1)+r$, $0\le r<N-1$. The contact of $B_i,\ i\ne0$, has W index $i+s+[i+r\ge N]$ modulo N. The vacancy is at $-k$ modulo N. Set $b=\lceil40(g+1)\rceil$. All contact lengths in the original index metric are ≤b even on the frozen regions. Each nonzero difference $W_{k+1}-W_k$ involves only sites with relative index $k+i$ within b of zero modulo N. The W sites have relative indices 0 and −1. The claimant index is $N-r-1$, hence relative index $-s-1$.

For a region J of relative indices let $R_J(k)=\sum_{j=1}^q[\,k+x_j\in J\pmod N\,]$ on the occupation basis with cell indices $x_j$ of either color. Write $R_a$ for a singleton. For fixed $0<\delta<1$ let $\Pi$ be the spectral projection of H to $[-2+\delta,2-\delta]$. Define
$$
 I_a(u)=\int_0^T\langle u(t),R_a u(t)\rangle\,dt,\quad
 M=\sup_{u\in\operatorname{ran}\Pi,\ \|u\|\le1,\ a}
 [I_a(u)+I_{a+1}(u)],\quad u(t)=e^{-itH}u .
$$
The key estimate is
$$
                 M\le C_\delta q(1+T/N).
\tag{S1}
$$
Here and below this is for sufficiently large N at each fixed δ. We only need $C\lambda q b<\delta/2$ in this step.

## 2. A bounded comparison observable

Choose a periodic real sawtooth $f_a$ with magnitude at most one and $f_a(z+1)-f_a(z)=[z=a]-1/N$. Set $C_a=\sum_j f_a(k+x_j)$ and $V=i[D,X]=i(S^*-S)$ for $X|k\rangle=k|k\rangle$. The bounded observable $B_a=(C_aV+VC_a)/2$ has norm at most $2q$. Put $G_k=C_a(k+1)-C_a(k)=R_a(k)-q/N$. For a vector with table components $u_k$, use $(i[D,C_a]u)_k=i(G_ku_{k+1}-G_{k-1}u_{k-1})$. Direct expansion gives
$$
 \langle i[D,B_a]\rangle =
 2\sum_k (\langle u_{k+1},G_k u_{k+1}\rangle+
 \langle u_{k-1},G_{k-1}u_{k-1}\rangle)
 -\Re\sum_k\langle G_k u_{k+1}+G_{k-1}u_{k-1},(Du)_k\rangle .
\tag{S2}
$$
The constant subtraction costs at most $8qT/N$ in the integrated lower bound. The positive part is $2(I_a+I_{a+1})$, since $R_a(k-1)=R_{a+1}(k)$. In the cross term replace D by H−W. For H, Cauchy–Schwarz on the two terms together, including the time integral and k sum, bounds its magnitude by
$$
 \sqrt{I_a(u)+I_{a+1}(u)}\sqrt{I_a(Hu)+I_{a+1}(Hu)}
 \le (2-\delta)M.
$$
The second input is legitimate because H preserves its own spectral interval.

Here are explicit estimates for all other terms. Work first on ordered q-tuples, with the sum of the q one-body matrices, then restrict. Each row and column has absolute sum ≤$3\lambda q$. For a matrix of absolute row and column sums bounded by d supported between subsets U and V, its quadratic contribution is bounded by d times half the sum of probabilities on U and V. This follows by applying $2|xy|\le |x|^2+|y|^2$ entrywise. A set with at least one particle in J has projection dominated by $R_J$, with integrated mass ≤$|J|M$.

* For the W cross term of (S2), expand $R_a=\sum_j R_a^{(j)}$ by particle. For each j one endpoint has particle j at the prescribed relative position (up to the one-table shift), and the other has j within b+1 of that position. Use the row and column estimate and sum the projected masses over j before bounding them by $(2b+3)M$ each. The result is at most $C\lambda q b M$.
* For $[W,C_a]V$ and its adjoint, one hop changes a single summand of the sawtooth. The change is at most $b/N$ plus the indicator of crossing its cut. In the second case the moving particle at both ends is within b+1 of a, accounting for V. The cost is $C\lambda q(bT/N+bM)$.
* For $C_a[W,V]$ and its adjoint, each nonzero table difference acts on one replaced edge. The changed one-body matrix has bounded rank and absolute entries, with endpoints at relative distance ≤b+1 from zero. In the fermion basis each one-body hop between two specified sites has at most one output per input with matrix element of magnitude one. Thus the difference has row and column sums ≤$4\lambda$, independent of q. Multiplying by $C_a$ costs at most q. The integrated bound is $C\lambda q b M$. Equivalently one may sum the ordered-tuple estimate over j, restricting the changed j at both ends, with row sum $4\lambda$ per j.

Integrate (S2) including $i[W,B_a]$. The boundary expectation difference costs at most $4q$. On taking the supremum,
$$
 \delta M\le4q+8qT/N+C\lambda qb(M+T/N).
$$
Absorption gives (S1). All bounds are independent of the dimension of the charge sector.

## 3. The limiting distribution

For a fixed real ξ differentiate the expectation on u(t) of the bounded product
$$
 F_t=e^{i\xi X/T} e^{i\xi(1-t/T)V}.
$$
Since D commutes with V, free evolution cancels the derivative up to norm $O_\xi(T^{-2})$. Indeed the first commutator with the left exponential has leading term $e^{i\xi X/T}(i\xi/T)V$ after multiplication by i, by expanding the two shift phases to first order. The remaining integrated cost is a commutator of W with the right exponential.

Expand the right exponential as a series in shifts $S^l$. The absolute coefficients have a summable majorant with every fixed polynomial moment, uniformly on the interval, by the exponential series for $i(S^*-S)$. The matrix $[W,S^l]$ telescopes through $|l|$ changed edges. For each such difference both endpoints of every nonzero entry lie on tuples with a particle at relative distance at most $b+|l|+1$ from zero. The absolute row and column bound is $4\lambda$ per difference in the fermion basis. The extra phase on the left has modulus one. The preceding estimate thus bounds the integrated absolute contribution by
$$
 C\lambda |l|(b+|l|+1) M.
$$
Summation gives
$$
 |\langle u(T), e^{i\xi X/T}u(T)\rangle
  -\langle u,e^{i\xi X/T}e^{i\xi V}u\rangle|
 \le C_\xi/T+C_{\xi,\delta}\lambda q b(1+g)=o(1).
\tag{S3}
$$
For the actual initial vector z at table zero, first take $u=\Pi z$. The discarded weight is uniformly small as δ tends to zero after the size limit. Indeed $\|H-D\|\le3\lambda q\to0$, so initial expectations of any continuous function on a common compact spectral interval agree up to o(1), by polynomial approximation. Majorize the discarded set by a continuous cutoff supported on $|E|\ge 2-2\delta$; the free table-zero energy law is $2\cos P_0$, giving $O(\sqrt\delta)$ weight. This bounds the cost in norm by $O(\delta^{1/4})+o(1)$ for both expectations. On z the left factor in the initial expectation acts trivially on the bra. The remaining characteristic function is exactly that of the stated sine law. Characteristic-function convergence gives the claim. Mixed preparations follow by uniformity.

With high probability $|s|$ is of order g up to an arbitrarily small lower quantile and a fixed upper cutoff. More precisely $|s|/g$ converges to $2|\sin P_0|$, which has no atom at zero. Thus for the stated R, $2R+4\le |s|$ and $(2R+4)(|s|+2)<N$ hold with probability tending to one. The coordinate map $i+u+b'v$ modulo N with $b'=s$ or $s+1$ is injective in the required lifted ball. The excluded seam fraction is $O((R+3)(|s|+2)/N)=o(1)$. The same estimates apply at any fixed positive fraction of T.

## 4. A functioning operation on the same run

Take q=1, even N, and an interval I of w consecutive active black sites centered opposite cell zero with $cN\le w\le N/2$ for a fixed $c>0$. The normalized real envelope on its successive sites j=1,...,w is $u_j=\sqrt{2/(w+1)}\sin(\pi j/(w+1))$, zero outside. Denote the same vector placed on black or white by $u_B,u_W$. Prepare the one-defect input at table zero, dressed as in LXVII. The comparison state in undressed variables is
$$
 y(t)=e^{-itD}|0\rangle\otimes
 [\cos(3\lambda t)u_B-\sin(3\lambda t)u_W].
\tag{S4}
$$
The common old register state is implicit. Both columns of the comparison use fixed cell labels and no alternating sign. Consecutive amplitudes reinforce all three contacts rather than cancelling two of them.

**Theorem U.** Under the conditions of Theorem S, the supremum of the norm error from (S4) on $[0,T]$ tends to zero. If $\lambda T\to\infty$, arbitrarily many operations occur. This includes dates of order T on formed patches.

To prove this, at each k compare $P+M_k$ and its transpose acting on u with multiplication by 3. Differences of nearby entries within b indices cost $C b/w$ in vector norm, since the zero-extended envelope has pointwise first differences $O(w^{-3/2})$ and the affected region has size $O(w+b)$. On B the missing term at zero multiplies zero. On W the missing term at the vacancy costs $O(1/\sqrt w)$ but only on that single site. Thus the residual $(H-i\partial_t)y$ splits into a part of norm $C\lambda b/w$ and a part of norm $C\lambda/\sqrt w$ supported at relative index zero. On a frozen block beyond the cutoff this last site need not have relative index zero. There the freely evolved table vector has exponentially small norm, by the same series tail, so add $O(\lambda e^{-c'T})$ to the first error.

Let z denote the exact initial vector. Differentiate the overlap of y with the exact evolution of $\Pi z$, keeping the energy cutoff of (S1) only on the exact vector. The change from its initial value on any prefix of the interval is bounded by
$$
 C\lambda bT/w + C\lambda\sqrt{TM/w}+O(T\lambda e^{-c'T})
 \le C_c\lambda g^2+C_{c,\delta}\lambda g+o(1).
\tag{S5}
$$
This follows by Cauchy–Schwarz in time on the exceptional term and (S1). Remove the cutoff by the same norm estimate as in (S3). Both full vectors have unit norm, so overlap tending to one proves the assertion including relative phase. The estimates do not multiply a fixed-time error by the number of cycles.

In the registered realization the old even-bank logical operand and odd-bank comparison flip on every white component and stay put on black. At white maxima $3\lambda t=\pi/2\bmod\pi$, the old job has been changed and the witness reads use. At black returns the initial relation and packet are restored up to the known phase and the independent table motion. The odd receipt and the predicted logical operation agree exactly in the one-charge sector, including when amplitudes have leaked. The estimates are for a closed unobserved run, uniformly in the date of one test. They do not assert joint reliability under repeated invasive measurements at every maximum.

For a stronger audit choose $g=N^\alpha$, $\lambda=N^{-\beta}$, $0<\alpha<1/2$ and $1/2+\alpha<\beta<1+\alpha$. Direct integration of both residual terms in norm gives $O(\lambda g^2+\lambda g\sqrt N)=o(1)$, without the spectral projection. A hypothetical audit that copies the odd parity into fresh external outcome bits only at alternating extrema fixes the ideal branches. The accumulated vector error is bounded by the integral of the residual over all intervals, by isometry and the triangle inequality. The probability that any check fails is bounded by its square. The audited experiment is an optional test of a Hamiltonian that acts without it. In this stronger regime $T\lambda\to\infty$ as well.
