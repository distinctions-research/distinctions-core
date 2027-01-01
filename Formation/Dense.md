# An occupied population on the original ring

This is the full-density proof for Recursion LXVIII. The probability concerns a measurement of the actual assignment, with all working matter present from time zero. There is no measurement in the dynamics. The calculation stays on the exact finite cycle, even for intermediate inequalities.

## 1. The law and the statement

Use the single-vacancy assignment orbit with N cells, $L=N(N-1)$, shift $S|k\rangle=|k+1\rangle$, $D=S+S^*$, and let $H=D+W$. All angular frequencies are measured in units of κ. Take $J=0,\ h/\kappa=\lambda>0$. The diagonal blocks are
$$
 W_k=i\lambda\sum_{(a,b)\in E_k}(d_a^\dagger d_b-d_b^\dagger d_a).
$$
B precedes W in every ordered edge. Each cell has two permanent edges to its W and the following W. The mobile mapping is $f_k(i)=i+s+[i+r\ge N]\pmod N$, where $k=s(N-1)+r,\ 0\le r<N-1,\ i=1,\ldots,N-1$. A hop changes only one mobile claimant $i=N-1-r$ from the predecessor of the vacancy to the vacancy at $-k\pmod N$. Each edge is counted including parallel copies. The registered law is the LXVII conjugation by the binary edge-disagreement controlled X operations. It preserves the sign and table basis projectors. For diagonal initial occupations, arbitrarily prepared physical registers independent of the input do not change the table probabilities. Undoing the conjugation conditions the old registers on the occupations, after which they are spectators and can be traced out.

Let τ be normalized trace on the table and the entire occupation space, or on the table and any single fixed charge. Write $\|A\|_p=(\tau |A|^p)^{1/p}$. Each coefficient in the bound below is independent of the charge. Initial table zero with matter uniform in its sector has density $L|0\rangle\langle0|\otimes I$ relative to τ. Full occupation trace is exactly independent fair sign disorder. There is spatial order in the original assignment and permanent ring.

**Theorem D.** Suppose $T=Ng,\ g\to\infty,\ g=o(N)$, $p=2\lceil\log L\rceil$ (natural logarithm), and for an integer $1\le m<N-1$,
$$
 \mathcal E= \lambda m\sqrt{Np}+
 T\lambda\sqrt{p/m}+
 T\lambda^2m^2\sqrt{Np}\longrightarrow0.
\tag{D1}
$$
Then, at time T from the indicated initial state, the signed representative of k divided by T converges in distribution to $2\sin P$, P uniform on a circle. For a uniform root the probability of a honeycomb chart of radius $R=o(\min(g,N/g))$ tends to one. The same conclusions hold at any fixed positive multiple of T. The charge may be N on $2N$ sites.

A concrete choice is $g=N^{1/25}$, $\lambda=N^{-24/25}$ and $m=\lceil N^{9/50}\rceil$ . The three powers, ignoring square roots of logarithms, are −0.28, −0.01 and −0.02 respectively. Thus $\lambda T=N^{2/25}\to\infty$ and $\lambda N=N^{1/25}\to\infty$. The rate per contact decreases across the family. The material has time for an unbounded amount of local dynamics during formation.


## 2. A correction to the translation operator

Let $\mathcal Q(A)=S^{-1} A S^{-1}$. This is an isometry for every Schatten norm. It is not conjugation. Since left and right multiplication by S commute,
$$
 [D,A]=(1-\mathcal Q)[S,A].
$$
Take the auxiliary operator $B=\sum_{j=0}^{m-1}(1-j/m)\mathcal Q^j(W)$. Multiplying the finite sum by $1-\mathcal Q$ telescopes, giving the exact identity
$$
 [H,S+B]=F+[W,B],\qquad
 F=\frac1m\sum_{j=1}^m\mathcal Q^j([W,S]).
\tag{D2}
$$
No term B is added to H. The correction is in the proof of how the shift observable evolves. The two factors of the inverse shift in $\mathcal Q$ are essential.

### A trace count for the force

Put $p=2r$. In $\tau (F^* F)^r$, choose an initial table k and expand the m choices at each step, reading factors from the right. A forward term with choice j takes the current table k to $k+1-2j$ with block $W_{k-j+1}-W_{k-j}$. Its adjoint takes k to $k-1+2j$ with block $W_{k+j}-W_{k+j-1}$. The sign of each difference is immaterial to the following count.

Each block has norm at most $2\lambda$. It changes the occupation parity of exactly one black site and commutes with all other black parities. For each current table and fixed step type the m possible black sites are distinct, because the edited black site cycles with period $N-1$. A term with an unpaired black site has zero trace by conjugating with its local parity. This works on each fixed-charge space. It also works if a starting table lacks some possible return paths. Paths failing to return to their starting table have zero trace already.

Partition the $2r$ steps into pairs having equal black labels. There are at most $(2r-1)!!$ possible pairings, with overcount harmless. For a given pairing expose steps in order. At the first occurrence there are at most m choices. At the second there is at most one, even though the current k depends on earlier choices. Thus
$$
 \tau(F^* F)^r\le(2\lambda)^{2r}(2r-1)!!\,m^{-r},
 \qquad \|F\|_p\le 2\lambda\sqrt{p/m}.
\tag{D3}
$$
The cancellation is conditional on a trace in the matter estimate. There is no averaging over an external random sequence of steps.

### The remaining commutator

For each fixed k group $W_k$ by black site. The group has norm at most $3\lambda$, and again changes just one black parity. The same pairing argument on $W_k^{2r}$ gives $\|W\|_p\le 3\lambda\sqrt{Np}$. In particular $\|B\|_p\le3m\lambda\sqrt{Np}$.

For the j-th summand of B the commutator sends input k to $k-2j$ through the block
$$
 W_{k-2j}W_{k-j}-W_{k-j}W_k
 =(W_{k-2j}-W_{k-j})W_{k-j}
 +W_{k-j}(W_{k-j}-W_k).
$$
Each difference has operator norm at most $2j\lambda$ by telescoping single edits. Multiplying by such a block diagonal operator costs its maximum block norm. Hence
$$
 \|[W,B]\|_p\le C\lambda^2m^2\sqrt{Np}.
\tag{D4}
$$
Integrating (D2) in the Heisenberg picture and removing the two endpoint corrections now gives
$$
 \sup_{0\le t\le T}\|S(t)-S\|_p\le C\mathcal E .
\tag{D5}
$$
Unitarity makes this bound uniform in time on the stated interval. Neither a random-phase approximation nor a stochastic interaction is involved.

## 3. From a nearly conserved shift to the physical table

Use $V=i(S^*-S)$. For each real ξ choose a multiple $a=2\pi l/L$ nearest $\xi/T$, so $aT\to\xi$. The periodic phase $Z_a|k\rangle=e^{iak}|k\rangle$ satisfies
$$
 i[H,Z_a]= Z_a(iaV+O(a^2))
$$
in operator norm, by expanding the two scalar shift phases. By (D5) the Heisenberg derivative of $Z_a(t)e^{-iatV}$ is bounded in p-norm by $C(|a|\mathcal E+a^2)$ over this interval. Thus the p-norm difference between $Z_a(T)$ and $Z_a e^{iaTV}$ tends to zero.

For an observable A, Hölder bounds the expectation at the indicated table-zero preparation by $L^{1/p}\|A\|_p$, a bounded factor times the norm. The initial left factor $Z_a$ acts trivially on the table-zero bra. The initial expectation of $e^{iaTV}$ is exactly a Riemann sum over uniform momentum. This proves convergence at the quantized frequencies. To remove rounding, outside $|k|\le12T+1$ the state has exponentially small mass by the interaction-picture series in table hops alone. On this interval the rounding costs $O(T/L)$. The limiting characteristic function is that of the stated velocity. The chart argument is given at the end of section 3 of Sweep.md.

The calculation also controls all but a vanishing fraction of *individual* random sign words. Indeed for the error A in the phase comparison, the average over starting words of the absolute diagonal error at table zero is bounded by $L^{1/p}\|A\|_p$, by choosing a diagonal phase for each word in the same Hölder estimate. The comparison function is independent of that word. Apply the bound to any finite collection of frequencies. The exponential tail makes the rescaled distributions tight uniformly, so uniform approximation on a compact interval by finite trigonometric sums extends the result to each bounded continuous test, in probability over the starting word. Equivalently, approximate the indicator of any continuity interval from above and below. Chart failure has nonnegative probability with a vanishing mean, so Markov suffices. No assumption of freshly drawn disorder at later dates is needed.

## 4. What resource is spent?

Even at the example parameters in section 1 the proof has a vanishing rate ratio. D1 is sufficient, not necessary, and its logarithmic factors make it a poor small-device estimate. It allows many work periods and a positive density of initial excitations, including independent fair occupancy on every site. It does not give a fixed positive hopping ratio, exact persistence in the presence of extra noise, a signal retrieved at a prescribed remote destination, or full Lorentz symmetry. See Service.md for operations and witnesses in this population. Sector trace here is an initial distribution, not a thermostat. Thermal stationarity of the evolving joint state is false because the initial table is localized.
