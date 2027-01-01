# What an active gas does to the vacancy

Recursion LXVIII · Finite statements for the unchanged generator of LXVII

## Scope

A gas can have the same density matrix in every fixed table and still affect the motion between tables. The distinction comes from the two different Hamiltonians on the two sides of a table coherence. Here are three consequences.

* Just one endpoint probability, as a function of time, rules out exact free motion at every strictly intermediate charge.
* Finite entropy density forces a measurable short-time disturbance averaged over possible starting edits. A fixed-charge trace shows it at the original table itself.
* For almost every pure vector at bulk charge the entire time-dependent table distribution is close to the fixed-charge trace distribution over long intervals. This reduces a typical pure-state question to one ensemble question.

These results leave open the long-time spreading rate of the trace ensemble. A changed short-time probability permits ballistic motion with a different speed and also permits much slower transport.

## 1. Generator and preparation

Use $N\ge3$, $L=N(N-1)$, $D=2N$ matter modes, $h,\kappa>0$. The localized assignment is initially zero. In the particle-hole convention of LXVII let $b_i,w_i$ be the orthonormal one-particle basis and set

$$
 X(u,v)=d^\dagger(u)d(v)-d^\dagger(v)d(u)
$$

for real vectors. The matter Hamiltonian is
$H_k=ih\sum_{ij\in E_k} X(b_i,w_j)$, counting parallel ports separately. The joint generator has diagonal blocks $H_k$ and two cyclic shifts of strength $\kappa$ times the matter identity. At an edit moving claim $i$ from $j$ to $j+1$,

$$
 H_{k+1}-H_k=ihX(b_i,w_{j+1}-w_j).
$$

Symbols $P_n(t)$ and $F_n(t)$ denote the probabilities of table $n$ with the joint and free vacancy dynamics respectively. All proofs apply to the registered Hamiltonian. Undo its initial table block of the dressing and take the resulting matter marginal $\rho$. The final dressing commutes with the table observable. Arbitrary entangled registers can instead be carried as a reference in a purification $\psi$ of $\rho$. For initially diagonal matter and independent registers, the marginal is unchanged by undoing the block. This includes the trace in any charge sector.

## 2. One probability excludes every active sector

**Theorem 1.** Equality $P_{N-1}(t)=F_{N-1}(t)$ on any nonempty open time interval holds exactly for matter supported on the span of the empty and full occupation words. Either word or a mixture suffices under charge superselection.

### A path expansion with signed weights

For $1\le n<L/2$ factor $(-i\kappa t)^n/n!$ out of the amplitude at $n$. The remaining vector is a sum over nearest-neighbor paths from zero to $n$ in the table cycle. Since $L$ is even their lengths are $m=n+2r$. Each path $\gamma=(k_0,\ldots,k_m)$ contributes

$$
 a_\gamma\,\mathbb E_u \Phi_\gamma(u),\qquad
 a_\gamma=(-1)^r(\kappa t)^{2r}\frac{n!}{m!},\qquad
 \Phi_\gamma(u)=e^{-itu_mH_{k_m}}\cdots e^{-itu_0H_{k_0}}\psi .
$$

The times $u$ are uniform on the simplex of $m+1$ nonnegative numbers summing to one. This follows by expanding only the vacancy shifts in the time-ordered integral. At finite $N$ the series converges absolutely. All vectors in the average have norm one. In the free evolution the vector is constant. Consequently the exact normalized probability difference is

$$
 \frac{F_n(t)-P_n(t)}{(\kappa t)^{2n}/(n!)^2}
 =\frac12\sum_{\gamma,\eta} a_\gamma a_\eta
 \mathbb E_{u,v}\|\Phi_\gamma(u)-\Phi_\eta(v)\|^2 . \tag{1}
$$

The simplex samples on the two paths are independent. The weights have signs, so (1) asserts no ordering at arbitrary time.

The shortest path is unique and visits $0,1,\ldots,n$. All other paths have weight $O(t^2)$, and the vector difference is $O(t)$. Its leading coefficient on the shortest path is a difference of two independent samples of $-i\sum_j u_j H_j\psi$. The simplex moment $\mathbb E[u_i u_j]=(1+\delta_{ij})/[(n+1)(n+2)]$ now gives

$$
 \frac{F_n(t)-P_n(t)}{(\kappa t)^{2n}/(n!)^2}
 = t^2\frac{\sum_{0\le i<j\le n}
  \operatorname{Tr}\rho(H_i-H_j)^2}{(n+1)^2(n+2)}
  +O_N(|t|^3). \tag{2}
$$

This is also the leading relative difference divided by $F_n$, since $F_n$ divided by the prefactor tends to one.

### The first lap already constrains all assignments

Put $n=N-1<L/2$. The quadratic coefficient vanishes precisely when every
$X(b_i,w_{i+1}-w_i)$, $1\le i<N$, kills $\psi$. The first lap moves each such claimant once at its original position. Define

$$
 U=\operatorname{span}\{b_1,\ldots,b_{N-1}\}\oplus
 \{w_0+\cdots+w_{N-1}\}^{\perp}_{W},\qquad
 V=U^\perp=\operatorname{span}\{b_0,\bar w\},
 \quad \bar w=N^{-1/2}\sum_j w_j .
$$

The differences of adjacent white vectors along this path span the white summand of $U$. The common kernel is exactly

$$
 {\cal K}=(\wedge^0 U\oplus\wedge^{2N-2}U)\wedge{\cal F}(V). \tag{3}
$$

To see this, commutators of successive edge generators yield, up to sign, $X(b_i,b_{i+1})$, since adjacent white differences have inner product $-1$. The commutator rule follows from $[d^\dagger_a d_b,d^\dagger_c d_d]=\delta_{bc}d^\dagger_a d_d-\delta_{da}d^\dagger_c d_b$. The black rotations generate every black pair by chaining, then their commutators with the original generators give every black-to-white-difference pair. A vector killed by the original generators is killed by these commutators. In an orthonormal basis of the white summand, $-X(b_i,u_j)^2=(n_{b_i}-n_{u_j})^2$ forces all the occupations of $U$ equal. Conversely either common occupation kills every generator. References simply tensor onto (3).

All edits anywhere on the cycle couple a nonzero black label to a white difference. Thus **all** $H_k\psi$ equal $\chi=H_0\psi$ on (3). This does not guarantee that $\chi$ remains in (3).

### The next coefficient removes the two spectator modes

On (3) every path has the same first derivative at zero. The shortest path vector has expansion

$$
 \Phi(u)=\psi-it\chi-t^2\sum_{j=0}^n
 \left(\tfrac12u_j^2+u_j\sum_{i<j}u_i\right)H_j\chi+O_N(|t|^3).
$$

In (1) the leading term is now $t^4$ times the Hilbert-space variance of this quadratic sum on the shortest simplex. A continuous polynomial of zero variance is constant everywhere on the closed simplex. At its vertices the sum is $\tfrac12 H_j\chi$. Equality of all vertices forces $\chi\in{\cal K}$ by the same first-lap argument.

The one-particle block of $H_0$ from $V$ to $U$ is injective. Up to phases and $h$, its two columns are $w_0+w_1-2\bar w/\sqrt N$ and $3\sum_{i=1}^{N-1}b_i/\sqrt N$. Both are nonzero and orthogonal. In singular bases a state empty on $U$ leaks under $H_0$ with squared norm $\sum_{j=1}^2 s_j^2\langle n_{v_j}\rangle$ from the two cross terms, with $s_j>0$. If $U$ is full the expression uses $1-n_{v_j}$. Leakage from these two branches has respectively one and $2N-3$ occupied modes in $U$, hence cannot cancel. Remaining in (3) forces the entire matter to be empty or full. In either extreme all $H_k$ vanish. Finite matrix probabilities are real analytic, completing the proof for any open interval.

This is a test of exact equality. At large $N$ the first-lap probability at tiny $t$ is exceptionally small. The following tests concern the first adjacent step and avoid that small prefactor.

## 3. A finite short-time cost at fixed density

Set $\Delta=H_1-H_0$, $\alpha=\sqrt2 h$, $p=\operatorname{Tr}\rho\,\Delta^2/(2h^2)$. This is the probability of unequal occupation between the moving black mode and the normalized difference of old and new white recipients. For the adjacent endpoint, (2) has coefficient $h^2p/6$. Uniformly in $N$ and $\rho$, for $0<\kappa|t|\le1$,

$$
 \left|\frac{F_1-P_1}{(\kappa t)^2}
 -\frac{h^2p}{6}t^2\right|
 \le 2\alpha c |t|^3+2c^2t^4+10e^4\alpha^2 t^2(\kappa t)^2,
 \qquad c=(6\sqrt2+1)h^2. \tag{4}
$$

Indeed multiply each path output by $e^{itH_0}$. On a length $m$ path the difference Hamiltonians have norm at most $m\alpha$ by telescoping the edits. The transformed vector is within $m\alpha|t|$ of the input. On the shortest path it equals $\psi-itu_1\Delta\psi$ up to $ct^2$. The second integral remainder is bounded by $\alpha^2t^2/2$, and rotation of the perturbation costs at most $\|[H_0,\Delta]\|t^2/2$. The one-particle $H_0$ has norm at most $3h$ by row and column sums. The one-particle difference has trace norm $2\alpha$. The commutator lift has norm bounded by its one-particle trace norm, hence at most $12h\alpha$. Squaring the shortest path difference in (1) gives the first two errors. For the others, bound path counts by $2^m$, extract $(\kappa t)^2$, and use
$\tfrac12\sum_{m,l\ge0}2^{m+l}(m+l)^2/(m!l!)=10e^4$.

**Fixed charge.** In the uniform trace at charge $q$, any orthonormal mode pair has mismatch probability

$$
 p_q=\frac{2q(D-q)}{D(D-1)}.
$$

Thus at $q/D\to\nu\in(0,1)$, there is a fixed sufficiently small time interval bounded away from zero on which the first-hop deficit stays strictly positive uniformly in large $N$. In fact along the first lap the coefficient of $t^2$ in (2) is exactly $h^2p_q\,n/[3(n+1)]$. Distinct edits use distinct black labels, so the cross term has zero trace by flipping the sign of one such label. The sum of $j-i$ over all pairs is $n(n+1)(n+2)/6$. An arbitrary mixture of sector traces uses the average of $p_q$. A mixture of vacuum and full can have mean density one half while every coefficient vanishes.

## 4. How much disorder is consistent with an undisturbed first step?

Compare experiments starting at each of the $N-1$ first-lap edits with the **same undressed matter marginal** $\rho$. These are different possible initial states of the table. There is no intermediate measurement in a single run. Put

$$
 z_i=(w_{i+1}-w_i)/\sqrt2,\qquad
 p_i=\operatorname{Tr}\rho[-X(b_i,z_i)^2],\qquad
 \bar p=(N-1)^{-1}\sum_{i=1}^{N-1}p_i .
$$

**Theorem 2.** With von Neumann entropy measured in bits, for $1\le\ell<N$,

$$
 \frac{S(\rho)}{2N}\le
 \frac{2}{\ell+1}+\frac{\ell}{N}
 +3(1+2\pi)^2\ell^5\bar p . \tag{5}
$$

In particular $\bar p\to0$ requires vanishing entropy per mode. Conversely an entropy density bounded below forces a positive average coefficient and hence a positive average first-hop probability deficit on a fixed small interval by (4). This concerns averages over initial edits. Translation-invariant matter makes every $p_i$ equal and gives the result at the initial table zero. A special inactive neighborhood can defeat a test at one selected root.

### Proof by local rotations

Take $\ell$ consecutive edits in the first lap. The block contains their $\ell$ black modes and $\ell+1$ white modes. Write $e=\sum_{\rm block}p_i$. Purify the state if needed. The normalized adjacent generators have norm one, and their commutator gives half the black rotation, up to sign. Therefore

$$
 \|X(b_i,b_{i+1})\psi\|\le2(\sqrt{p_i}+\sqrt{p_{i+1}}).
$$

Exponentiating this black rotation by $\pi/2$ interchanges the black basis vectors up to signs. It changes $\psi$ by at most $\pi(\sqrt{p_i}+\sqrt{p_{i+1}})$ by integration. A sequence of adjacent exchanges taking label $j$ to $a$ changes $\psi$ by at most $2\pi\sqrt{\ell e}$, by telescoping on the same input and Cauchy. Conjugating $X(b_j,z_j)$ then gives

$$
 \sum_{a,j}\|X(b_a,z_j)\psi\|^2\le(1+2\pi)^2\ell^3 e.
$$

The Gram matrix of the $z_j$ is tridiagonal with diagonal one and adjacent entries $-1/2$. The sine vectors give minimum eigenvalue $1-\cos(\pi/(\ell+1))\ge1/(2\ell^2)$. Replacing $z_j$ by an orthonormal basis of their span therefore gives a sum at most $2\ell^2$ times the preceding one. The new sum counts the expected number of mismatched black-white pairs among two groups of size $\ell$. With $a,b$ occupied in the respective groups the count is $a(\ell-b)+b(\ell-a)$. Unless all $2\ell$ occupations agree it is at least $\ell$, by minimizing over $b$ at an endpoint for fixed interior $a$ and checking $a=0,\ell$ separately.

The weight $\delta$ outside the all-equal space is thus bounded by $2(1+2\pi)^2\ell^4 e$. The all-equal space has dimension four including the remaining uniform white mode. Resolving this two-outcome projection and maximizing entropy within either outcome bounds the block entropy by $3+(2\ell+1)\delta$.

Pack $r=\lfloor N/(\ell+1)\rfloor$ disjoint blocks starting at claimant $1+j(\ell+1)$, $0\le j<r$. Use a Fock ordering grouped by these disjoint blocks. Every operator tested within a block is even, so its expectation is given by the corresponding block marginal in that ordering. Subadditivity and one bit per unused mode give

$$
 S(\rho)\le 3r+(2\ell+1)\sum \delta+2N-r(2\ell+1).
$$

The leftover term is at most $2\ell+r$. Sum the block estimates, use $2\ell+1\le3\ell$, and divide by $2N$ to obtain (5). First fixing a large $\ell$, then taking $N$ large proves the assertion. The polynomial estimate is sufficient here. Optimal exponents are open.

**Density alone fails.** Fill both modes in each of a contiguous fraction of cells, empty all others, and randomize the domain position. Only the two domain boundaries can contribute to the mismatch average. At a boundary the mismatch is one half. This has bulk filling and entropy at most $\log_2 N$, and $\bar p=1/N$ after translation averaging. Small leading loss gives no long-time guarantee.

## 5. Typical pure gases reduce to the trace question

Fix a charge $q$, a localized table and any independent register state. Let $d=\binom{2N}{q}$. Pick one unit vector uniformly in the complex charge space, once at launch. Write $p_\psi(t)$ for its table law and $p_*(t)$ for the law of the sector trace, with the same physical registers. For $T>0,\epsilon>0$,

$$
 \Pr_\psi\left\{\sup_{0\le t\le T}
 \|p_\psi(t)-p_*(t)\|_{\rm TV}>\epsilon\right\}
 \le \left(2+\frac{8\kappa T}{\epsilon}\right)
 \frac{L}{(d+1)\epsilon^2}. \tag{6}
$$

At fixed time the law is the outcome of a POVM $M_k$ on the initial charge space. Unitary invariance gives
$\mathbb E(|\psi\rangle\langle\psi|)^{\otimes2}=(I+\mathrm{Swap})/[d(d+1)]$. One elementary check uses independent basis phases to eliminate unmatched indices. Exchange of coordinates gives a common diagonal fourth moment and a common mixed second moment. A balanced two-coordinate rotation makes the former twice the latter. Normalization fixes both. Thus the variance of outcome $k$ is at most $\operatorname{Tr}(M_k^2)/[d(d+1)]\le p_{*,k}/(d+1)$. Summation and Cauchy bound the expected squared total variation by $L/[4(d+1)]$.

An event of tables is a projection commuting with the entire diagonal part of the generator. Its probability is $2\kappa$-Lipschitz in time, since the off-diagonal block of the hopping operator across the event cut has norm at most $2\kappa$, and the commutator has that same block norm. This remains true after dressing. The difference of two table laws in total variation is therefore $4\kappa$-Lipschitz. A time grid with spacing $\epsilon/(8\kappa)$, the squared bound and a union bound give (6).

At bulk filling the dimension is exponential, so this includes all polynomial formation windows and some exponentially long ones at vanishing error. The result transfers either successful formation or its failure from the trace law to Haar-typical pure vectors. It does not identify that law with the free vacancy distribution. Random occupation words, Slater determinants and states produced by a short local circuit are different ensembles.

## 6. Checks and limits

The companion program hot.py builds exterior-power generators directly. It checks the common kernel and its loss under one further action, the exact coefficients for charge traces, the second obstruction for a spectator mode, the block leakage bound, a phase-separated example and the pure-state variance inequality. It uses no large-$N$ fit.

The essential remaining question is the transport law of the vacancy coupled to the unprepared trace gas. Neither the impossibility of an exact free probability nor the concentration of typical initial states settles it.
