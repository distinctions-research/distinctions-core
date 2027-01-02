# Which splittings can survive actual turnover?

Gravity XXXV · 2 January 2027

A third body can take a kick without becoming a fresh supply of timing or energy coherence. There is a cost when the **charge difference between the two alternatives** changes in transit. The distinction matters. An arbitrarily large *common* recoil need not change this difference at all.

We give three tests. The first applies to every use of a protected job, even when another observer can lend a coherent reserve. The second bounds errors on a single correlated run. The third attains the optimal one-contact fidelity for reversing a split current with a finite reserve. Its three currents are occupied. The contact can undo its own error on alternate visits. These are conditional statements about cuts at which the job must work.

## 1. What counts as a usable cut

Let a logical space of dimension D be maximally entangled with an inaccessible reference. It can include several independent jobs. At a tested cut i, identify the actual local degrees that are to work, allowing a different physical holder and basis on each history. One conserved additive observable Q, such as energy or one momentum component, acts there as

$$
 Q_i=G_i\otimes I+I\otimes B_i,\qquad
 \operatorname{tr} G_i=0.
$$

The first factor is the working space. Scalar offsets move into the rest B, which includes *everything else*, including motion, batteries, records, and old holders. The factorization is on the occupied sector. For one qubit write $G_i=\mathbf g_i\cdot\boldsymbol\sigma$. The eigenvalue gap is $2|\mathbf g_i|$. For example a circulating pair can have energies $E_i\pm g_i$. The sign of $g_i$ is in the local current basis, not sorted by energy. If different momenta have different splittings they must be treated as distinct sectors or the hypothesis must be changed. A decoder supplied with a charge-carrying reference must include it in this account. A compressed qubit with arbitrary logical and auxiliary interaction terms in Q need not obey this particular test.

Each physical outcome o of an encounter has an intended reversible action $U_o$ on the jobs, including any permutation of their owners. The output may have a different Q decomposition. The actual instrument conserves Q when all matter is included. For the exact unbounded case assume conservation of its spectral measure. For example this holds for a unitary intertwining initial and final Q, followed by resolution of commuting orthogonal flags. Include fallback and all other outcomes. Outcomes used for conditioning are records physically resolved through the period under study. Alternative paths that will still interfere cannot be used as histories. Deterministic cuts require no record.

The desired test is maximal entanglement after the intended action, conditional on the history. If it passes exactly, the joint job and reference are pure and hence factor from all residual degrees. Equivalently the residual state on the branch is independent of the logical input. This follows by expanding the maximally entangled state in its reference basis, so it includes independence of the probability of the branch. An arbitrary external partner can replace the reference. The test does not require an inserted measurement.

### A bridge from a single eventual use

The factorization of charge above can itself follow from the terminal test in [Tests.md](Tests.md). Use C here for the conserved charge. Its reachable subspace S has a job factor and a residual factor. In the order residual then job, the physical future isometry there is $R|_S=W\otimes I$, with W an isometry into the space of remaining records. Suppose the outgoing comparison doublet always has the same traceless charge matrix H in its working basis, including on exits of different lengths. Suppose the complete future intertwines charge, including all history, apparatus, and outgoing material. The outgoing charge is $B\otimes I+I\otimes H$. Then

$$
  P_S e^{isC}|_S=(W^\dagger e^{isB} W)\otimes e^{isH}.
$$

Indeed transport the unitary through R and use $R^\dagger R=I$ on S. A complementary never-exit sector is harmless if charge respects the exit decomposition. Differentiation when the means exist gives

$$
             P_S C|_S=(W^\dagger BW)\otimes I+I\otimes H.
$$

If S is invariant under the charge group, as for full occupied support, this is the actual restricted charge. Otherwise it is a compression. That suffices for comparing opposite job expectations on S, but exponentiating the compressed generator need not reproduce the compressed group. The derivation does not require choosing a logical slot at every intermediate contact. It need not yield a *local* slot either. A physical count of the charge in the actual outgoing record is essential. Arbitrary Kraus labels alone need not carry a conserved charge. In particular a working doublet with nonzero H cannot emerge from a full reachable space on which C is scalar by this exact mechanism.

## 2. Exact transport and the role of recurrence

Suppose every cut including fallback passes exactly. Conditional on the incoming history let $p_o$ be the outcome probabilities. Then

$$
                 G_i=\sum_o p_o U_o^\dagger G_o U_o .              \tag{1}
$$

Indeed, write $\chi_i(s)=\operatorname{tr}(\rho_i e^{isB_i})$ for the residual characteristic function and similarly for each output. Conservation for all input states gives

$$
 e^{isG_i}\chi_i(s)=\sum_o p_o U_o^\dagger e^{isG_o}U_o\,\chi_o(s).
$$

Subtract the scalar trace part of each matrix, divide by $is$, then let s approach zero. All characteristic functions tend to 1. Bounded logical splittings suffice for dominated convergence, with no moment bound on B. Sums can be integrals. One can also obtain (1) by comparing expectations in opposite inputs when the means exist.

Let $V_t=U_t\cdots U_1$, $V_0=I$, and write $A_t=V_t^\dagger G_t V_t$ in the original job frame. Equation (1) says that $A_t$ is a matrix martingale. With $\|A\|_2^2=\operatorname{tr}(A^\dagger A)/D$, expansion of the square and conditional expectation give

$$
 \boxed{\quad\sum_{t<T}{\mathbb E}\|A_{t+1}-A_t\|_2^2
 ={\mathbb E}\|A_T\|_2^2-{\mathbb E}\|A_0\|_2^2 .\quad}              \tag{2}
$$

If all logical norms are bounded by M, the expected total number of changes at least d in norm is at most $(M^2-{\mathbb E}\|G_0\|_2^2)/d^2$. The same visit resources may be used repeatedly. This is a count of changes in the logical charge. It is not a count of fresh bits or impulses.

Consequences follow directly.

* If the incoming norm is already the largest allowed, *every* positive-weight output must preserve the charge matrix in the transported basis, even on the first use.
* In a stationary flow the right side of (2) vanishes. Every used gate obeys $G_o U_o=U_o G_i$ almost surely. The machinery selecting encounters may retain arbitrary memory. A finite graph with no stationarity assumption still allows only finitely many fixed nonzero jumps almost surely.
* Along any loop consisting of such matched gates, the initial G commutes with their product. For a current pair of definite energies, a loop that interchanges the two current eigenstates forces $g_i=0$. For general qubit G a single flip still allows a component along its rotation axis. Two rotations with distinct invariant axes remove this freedom. These statements require actual gates, or continuous extension from the support of the physical flow, rather than arbitrarily chosen zero-probability paths.
* A later operation on two occupied jobs mixing $|+,-\rangle$ and $|-,+\rangle$ while leaving their charge laws unchanged requires equal signed gaps on that matched edge. This allows a *relative* phase decision with a common nonzero gap. The measurement of a relational phase alone does not force degeneracy.

**One receiver and intact fallback.** Suppose A has signed half gap $g_A$, and B receives the same oriented signs with probability p at half gap $g_B$. Every other outcome retains exactly the original job with its original oriented gap. Then (1) reads $p(g_B-g_A)=0$. A single positive probability suffices. No assumption fixes a common energy offset or the magnitude of a common recoil. In Gravity XXXIV the unsplit triangle on A and the split receive mode on B would fail this test if the two low modes and this fallback exhaust the output. Excited extra outlets or a sign-dependent failure record would have to be included explicitly.

**Why the return condition matters.** A transient can split an exactly degenerate job without touching its phase. Write z for the input job sign, b for either sign of a coherent equal-amplitude reserve with charge b, and o for an output flag. Change basis by the permutation $(z,b)\mapsto(z,o=zb)$. The new sector charge is $oz=b$, and the two o branches both have weight one half and carry the identical original superposition. Their signed half gaps are opposite. Equation (2) is saturated in one step at the maximum possible norm. An equal incoherent mixture of the reserve signs would reveal z in its purification jointly with o. A later coherent inverse is possible if o remains unresolved. The martingale count cannot use both a permanently resolved o and a later coherent recombination of the same alternatives.

**Mobile test.** In any dimension let h and h' be actual resolved motional labels of successive holders, and let $G_i(h)=g_i(h)Z$. If the handoff of signs is preserving or reversing, denote its sign by $s=\pm1$. The jump cost is precisely $[g_i(h)-s g_j(h')]^2$. A recurrent flow must therefore live on the equality set. If the stationary joint flow for an edge and sign dominates $\alpha\,\mu(dh)\nu(dh')$, for probability measures on patches and $\alpha>0$, the expected step cost is at least

$$
 \alpha\big\{\operatorname{Var}_{\mu}g_i+
 \operatorname{Var}_{\nu}g_j+
 [\operatorname{mean}_{\mu}g_i-s\operatorname{mean}_{\nu}g_j]^2\big\}.    \tag{3}
$$

Thus both patches have constant matched gaps almost everywhere. Coverage by overlapping patches propagates the conclusion. Both signs on the same patches force zero. No externally randomized input is needed if the actual joint flow has the indicated weight. Ordinary angular deflection with fixed radii can evade the product bound. Singular recoil laws and coherently superposed unresolved velocities require their own tests.

**Inertia.** For clock pairs drawn from one material family $F(y,p)$, constancy of $F(y,p)-F(y_0,p)$ on a connected region containing rest for *all* tested y implies $F(y,p)=y+K(p)$ there, using $F(y,0)=y$. This permits inertia independent of the internal energy. A square-root family with different positive masses has a gap varying with speed and cannot undergo this broad, perfectly reusable local clock service. The inference concerns protected splittings, not the common part of the energy. Mobility by itself does not establish the coverage in (3).

## 3. Errors on a single correlated run

The following version needs no assumption that successive attempts start clean. Use one qubit and its original reference throughout, with actual persistent histories. Let $\mathbf a_t$ be the vector of $A_t$ in its intended frame. Write $1-\epsilon_t$ for the conditional Bell overlap of the actual qubit and its reference after correcting the intended gates mathematically. Take Q in a fixed spectral band of width W and subtract its midpoint. Here use an operator bound on the sectors including the Bell projection, not merely a band for the initial reservoir.

Define the actual conditional vector

$$
 \mathbf X_t=\langle\boldsymbol\sigma_R^{\,T}\otimes Q\rangle_t .
$$

Because the reference is untouched and Q is conserved in the sum over physical outputs, $\mathbf X_t$ is a martingale even for a malfunctioning instrument. Its norm is bounded by $W/2$ by testing along each unit vector. Project a purification of the conditional state onto the intended Bell state and normalize. Its trace norm distance from the actual pure state is $2\sqrt{\epsilon_t}$, from the two-dimensional span of the vectors. In the projected state the expectation is precisely $\mathbf a_t$ since the Bell reference is maximally mixed and the residual factors. Hence

$$
 |\mathbf X_t-\mathbf a_t|\le W\sqrt{\epsilon_t}.
$$

For zero Bell overlap the same bound follows from the two norm bounds. Applying (2) to the actual vector and the triangle inequality in the space of all weighted increments gives

$$
 \boxed{\ \sqrt{\sum_{t<T}\mathbb E|\mathbf a_{t+1}-\mathbf a_t|^2}
 \le\sqrt{W^2/4-\mathbb E|\mathbf X_0|^2}
 +2W\sqrt{\sum_{t=0}^T\mathbb E\epsilon_t} .\ }                      \tag{4}
$$

If a limiting fraction $\alpha$ of steps in expectation reverse a fixed nonzero signed splitting $2g$ on unchanged carriers, the limiting lower mean cut infidelity is at least $\alpha g^2/W^2$. Equation (3) divided by $4W^2$ likewise bounds the limiting lower mean loss when the specified flow frequencies persist. These are bounds on usability at intermediate cuts. They do not say small errors multiply independently or that a later reversal cannot undo them.

For one transfer with initially exact A, the conditional mean of $\mathbf X_1$ equals $\mathbf a_0$. In the two-outcome example of §2, the deviation of the mean intended vector has norm $p|g_B-g_A|$. Cauchy therefore gives $\mathbb E\epsilon_1\ge p^2(g_B-g_A)^2/W^2$ even when fallback also incurs some error. Here p is the actual transfer probability in the Bell test. The expected error includes both outcomes.

**Finite variance instead of bounded support.** Center Q at its initial mean and let its initial root mean square be S. With conservation of the full spectral distribution, $s_t^2=\langle Q^2\rangle_t$ has $\mathbb E s_t^2=S^2$ at each cut. Take a conditional purification $\psi$ and the unnormalized good part $\phi=P\psi$, where P projects the qubit and reference on their target Bell state. Since the rest of Q commutes with P and $\|[G,P]\|\le\|G\|\le M$ for Hermitian G in the two P blocks, $\|Q\phi\|\le s_t+M$. The difference of expectations on $\psi,\phi$ of any unit Pauli component times Q is at most $(2s_t+M)\sqrt{\epsilon_t}$, by adding the two terms with $\psi-\phi$. The good expectation is the corresponding component of $(1-\epsilon_t)\mathbf a_t$. Thus $\mathbb E|\mathbf X_t-\mathbf a_t|\le2(S+M)\sqrt{\mathbb E\epsilon_t}$. The martingale square bound on $\mathbf X$ uses $\mathbb E|\mathbf X_T|^2\le S^2$. Cauchy now gives

$$
 \sum_{t<T}\mathbb E|\mathbf a_{t+1}-\mathbf a_t|
 \le S\sqrt T+4(S+M)\sqrt{(T+1)\sum_{t=0}^T\mathbb E\epsilon_t}.
$$

This weaker bound still excludes a positive density of finite gap changes with vanishing mean error in one finite-variance closed system. Taking larger initial reserves for longer runs is a different limit.

## 4. The sharp cost of one deterministic reversed handoff

Let the old alternatives have charges $e_+,e_-$, and let the intended physical images have charges $f_+,f_-$, in the same logical order. Thus a sign reversal for identical energies $\pm g$ gives $f_\pm=\mp g$. Define

$$
 d=|(e_+-e_-)-(f_+-f_-)|>0 .
$$

The other incident material is independent of the old Bell pair and supported in an interval of charge width D (here D denotes a width). Arbitrarily many degeneracies and coherent superpositions inside it are allowed. Independent mixtures of different such intervals are allowed by linearity. In particular an occupied receiver tested with its own inaccessible Bell partner may be expanded as a mixture of its two definite energies after tracing that partner. Its energy difference need not be charged against D. Arbitrary later decoding operations must be included in the charge account up to the actual output doublet. With no postselection,

$$
 \boxed{\quad F_{\rm old}\le
 \tfrac12\left[1+\cos\frac{\pi}{\lfloor D/d\rfloor+2}\right].\quad}       \tag{5}
$$

To see this, purify the incident material. For each input sign project the output on the intended local state. Denote the subnormalized remaining vectors by $v_\pm$. The Bell overlap is $\|v_++v_-\|^2/4$. By conservation an initial residual charge x on a correct output contributes to residual charge $x+e_\pm-f_\pm$. Partition the occupied input interval, starting at its lower endpoint, into half-open cells of length d, including a last singleton if necessary. Let $p_j$ be their masses. Distinct output cells are orthogonal. Overlap between the two vectors is possible only in cells whose incident indices differ by one. Cauchy and contraction of each projection give

$$
 |\langle v_-|v_+\rangle|
 \le\sum_{j=1}^{L-1}\sqrt{p_jp_{j+1}}
 \le\cos\frac{\pi}{L+1},\qquad L=1+\lfloor D/d\rfloor .
$$

The last quadratic form has off-diagonal entries $1/2$ on a path. Its eigenvectors are the sine modes, with eigenvalues $\cos(k\pi/(L+1))$. Since $\|v_\pm\|\le1$, (5) follows. This argument also excludes perfect service at any nonzero d with an unbounded but normalizable charge distribution. Extend the cells in both directions and use strict Cauchy for a normalized square-summable vector and its shift. Equality would require constant moduli all along the line.

The test works separately for every conserved linear combination of energy and additive momentum. A perfectly returning orbital qubit needs agreement of the whole difference of the conserved charges, even if both of its alternative momenta undergo the same large shift. This statement concerns real additive observables. A periodic crystal momentum cannot be treated as an unbounded conserved momentum.

**Rare attempts with perfect fallback.** Equation (5) even bounds the *conditional* Bell overlap on a successful attempt of any positive probability, provided every other outcome returns the job perfectly with its original oriented gap. For the two incident signs, compare the outgoing total charge distributions after subtracting $e_\pm$, respectively. Conservation makes each equal to the same incident material measure. Each exact fallback contributes the same submeasure to both, since its output is the appropriate logical state times an independent residual and the common energy offset can be absorbed in that residual. Subtract these submeasures. The success branch is left with identical subtracted-charge measures of equal mass p. Normalize by p and apply the identical cell proof to this measure. With an initial mixture of width-limited preparations, purity of each exact fallback Bell pair ensures the same fallback condition separately on each component of nonzero fallback weight. Average the resulting bounds over successful weights. The argument allows multiple success records sharing the same transported signed gap. It would not survive a competing successful branch with the opposite gap change.

The intact fallback assumption has content. Take the same coherent sign reserve b used in the transient example, now with a zero-gap input z and a desired output charge z. Apply $(z,b)\mapsto(zb,b)$ on the zero-gap register and charged receiver respectively. This reversible controlled operation commutes with the charge. The zero-gap register now flags equality of z and b. The positive branch is a perfect transfer with probability one half. On disagreement the charged output carries the opposite logical orientation. One cannot count that branch as an intact zero-gap fallback. This is the same transient expressed using a single outgoing charged pair.

## 5. Saturation using three occupied currents

Here is a finite contact with no blank logical slot and a reusable supply of finite coherence. A and B each initially carry independent jobs in signs $a,b=\pm1$ with energies $ga,gb$, $g>0$. C carries a third job $\tau=\pm1$ in a six-cycle and a ladder $n=0,\ldots,2L$. Its Fourier label is $\tau+3n\pmod 6$ and its energy is $2gn$ on these modes. These assignments can be realized on small rings. For the two triangles use a hopping dispersion $-2J\cos(k+\phi)$ on $k=\pm2\pi/3$, subtracting the common $J\cos\phi$, with $0<\phi<\pi/3$, $g=\sqrt3 J\sin\phi$. The group currents have opposite signs. On C use $\kappa(2-2\cos k)$ plus a ladder offset $2gn-\kappa[2-(-1)^n]$. The physical C current is $\sqrt3\,\kappa\,(-1)^n\tau$.

Exchange the following basis pairs for every odd n in the ladder, fixing all unpaired states.

$$
                (a,b,n,\tau)\longleftrightarrow (b,-a,n+a,\tau).
$$

The odd states have distinct even partners. The map W is an involution, and $g(a+b)+2gn=g(b-a)+2g(n+a)$ exactly. The hexagon mode changes by three units. C's current reverses and its kinetic energy changes by a common amount on the first passage, while the ladder pays the rest. The arbitrary C job factors in the local coordinates $(\tau,n)$. The fixed cluster coupling $\pi(I-W)/2$ generates W in one unit of interaction time and commutes with free energy. Free phases can be tracked in the interaction picture. This is a supplied finite encounter unitary. The model does not derive a collision schedule, spatial recoil in free flight, translation symmetry, or a local two-site implementation of that composite coupling.

Prepare the ladder on the odd levels with amplitudes

$$
 c_{2j-1}=\sqrt{2/(L+1)}\sin[j\pi/(L+1)],\qquad j=1,\ldots,L .
$$

Its initial energy span is $4g(L-1)$. Both initial logical signs of the receiver B are transferred exactly to A, and C's job survives exactly. On B the old A alternatives reach their intended reversed states with residual ladder vectors shifted by one step either way. Their overlap is $\sum_j c_{2j-1}c_{2j+1}=\cos[\pi/(L+1)]$, saturating (5) at $d=4g$. Dephasing these amplitudes at fixed population reduces the Bell score to one half. Given equal prior probabilities for a definite incoming A sign, C can optimally guess it with probability $(1+\sin[\pi/(L+1)])/2$, by diagonalizing the difference of the two pure ladder densities.

A second use of the same W restores the complete original state, provided the ladder and its correlations are retained coherently. Thus finite errors need not accumulate. Waiting for exact restoration every second use evades a test that only checks those even cuts. A demand that another observer be able to use the original phase *between* contacts is operationally stronger. The initial ladder coherence is a paid resource. This comparison shows the inverse-square budget in (4) has the right order, without claiming that encounter dynamics have prepared this resource.

Run `python3 flux.py` with NumPy. The replay checks the path optimum, all basis-pair balances, coherence and guessing, the undo, a transient martingale example and the joint-flow cost. All arguments above are elementary and the replay is a consistency check.
