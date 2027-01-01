# Can the same machine supply its own no-work test?

Technical appendix · 29 December 2026

## 1. The question at a return

A live finite system has free Hamiltonian \(G\) and an unknown Hermitian contact \(C\). A native qubit with interaction \(X\otimes C\) and live term \(I\otimes G\) spends duration \(s\) in contact. Starting the qubit in a \(Z\) eigenstate and discarding it gives the live return channel
\[
 U_\pm=e^{-is(G\pm C)},\qquad
 \Phi_s(\rho)=\tfrac12(U_+\rho U_+^\dagger+U_-\rho U_-^\dagger).
 \tag{1}
\]
The qubit may be read at the end. Its display belongs to the rest of the machine when calculating the live marginal. We use \(\hbar=k_B=1\).

The target of this appendix is \([G,C]=0\). Turning that into \(C=\lambda G+\nu I\) requires further structure, such as the interaction and locality conditions in the main paper. A zero commutator by itself permits independent energies on distinct eigenspaces, including nontrivial matrices inside degeneracies.

Two different mechanisms force the commutator.

* **One disengaged return.** For a fixed nonresonant duration, exact native behavior as a quantum channel and additive energy conservation at the two ends are enough. The controller can have coherence, change state and retain output records. The result is specific to the two native branches. We give an exact counterexample if only a randomly timed, averaged instrument is specified.
* **Continuous service.** One autonomous apparatus repeatedly switches among its own contact states and an idle state with thermal relaxation. Positive sustained work is unavoidable for a noncommuting contact under stated switch and bath assumptions. No preparation of fresh live modules, elapsed-time selection or external thermal calibration experiments are needed in this second route.

These are conditional alternatives. In particular, the second result uses a physical heat bath. The first uses a well-defined return channel on a live subsystem, with no intervening energy hidden in a residual binding term.

## 2. The live energy loss is invisible to the rest of the machine

Define
\[
 W=U_+^\dagger U_-,\qquad
 \Delta=G-\Phi_s^*(G),\qquad C_+=U_+^\dagger C U_+ .
\]
The second quantity is the operator for **loss** of live energy. It can have either sign on a particular state. The two branches conserve their own generators. Hence
\[
 U_+^\dagger G U_+=G+C-C_+,\qquad
 U_-^\dagger G U_-=G-C+W^\dagger C_+W,
\]
and therefore
\[
 \boxed{\Delta=\tfrac12(C_+-W^\dagger C_+ W).}                    \tag{2}
\]
Let \(\mathcal P_W(A)=\sum_\alpha P_\alpha A P_\alpha\) be pinching onto the distinct spectral subspaces of \(W\). Equation (2) gives \(\mathcal P_W(\Delta)=0\).

The output available to the entire complement of a dilation of (1) has an opposite property. In the canonical two-branch dilation, the two diagonal entries of the complementary density are \(1/2\) and the off-diagonals are \(\operatorname{Tr}(\rho W)/2\) and its conjugate. Thus \(\rho\) and \(\mathcal P_W(\rho)\) give exactly the same complementary state. By uniqueness of minimal Stinespring dilations this is true in **every** dilation, including a purification of an initially mixed controller. Equivalently every outside observable pulls back into \(\operatorname{span}\{I,W,W^\dagger\}\). This follows directly by expanding in the two Kraus operators. If they are dependent the complementary state is constant.

There is a precise mismatch. The rest of the apparatus cannot tell those two preparations apart, whereas the loss of live energy on the pinched preparation is exactly zero. If there is any loss on the other preparation, a fully disengaged energy account cannot close.

## 3. One-return theorem

**Theorem 1.** Suppose a physical implementation of (1) begins with a fixed apparatus state independent of the live input. Count all exit degrees of freedom other than the live system as the apparatus, including detectors and every inaccessible sink. The live free energy measurement at both crossings is \(G\). Assume conservation of total mean energy at the two crossings, with the energy there additive and the initial apparatus mean a fixed finite \(e\). Thus the complementary output \(\Psi(\rho)\) has some observable \(R\) satisfying
\[
 \operatorname{Tr}(\rho\Delta)=\operatorname{Tr}(R\Psi(\rho))-e
 \quad\text{for all live inputs.}                              \tag{3}
\]
The controller need not return to the same state or the same energy level. Then
\[
 \Delta=0,\qquad [G,U_+]=[G,U_-]=0 .
\]
If the exponential is injective on the spectrum of either \(G+C\) or \(G-C\) at duration \(s\), then \([G,C]=0\). For instance \(0<s\,\operatorname{diam}(G\pm C)<2\pi\) on either nonscalar branch suffices. A scalar branch gives the conclusion immediately.

**Proof.** Apply (3) to \(\rho,\mathcal P_W(\rho)\). Their right sides agree. The left side for the second state vanishes by (2). Since this holds for every \(\rho\), \(\Delta=0\). Also
\[
 \operatorname{Tr}(G\Delta)=
 \tfrac14\big(\|[G,U_+]\|_2^2+\|[G,U_-]\|_2^2\big),            \tag{4}
\]
where \(\|\cdot\|_2\) is the Hilbert–Schmidt norm. This follows by expanding each square. Each commutator vanishes. For a nonaliased branch the spectral projectors of its generator are functions of its exponential, proving the last assertion.

If \([G,C]=0\), the unitary \(e^{-is(I\otimes G+X\otimes C)}\) commutes with \(I\otimes G\). A degenerate qubit therefore permits a charge-preserving unitary realization of the channel. This checks the conservation condition. Providing a clock, triggering that unitary, preparing the qubit and disengaging it still require a physical design.

### Why this does not need a library of calibrated inputs

Equation (3) follows, for example, from a unitary return intertwining the total free energies on the two sections, with fixed input state of the apparatus. All inputs are then a statement about the law of the channel. The proof does not draw work from test inputs or require their physical supply. It makes no assumption that \(C\) agrees with \(G\) on a selected equilibrium state.

One can also test the channel statement on one internal joint state. Let a spectator \(S\) be isolated through the return and let the controller initially be independent of the live system and \(S\). Suppose the joint live and spectator state \(\omega\) has the property that
\(\{\operatorname{Tr}_S[(I\otimes F)\omega]:F\in\mathcal B(S)\}\)
spans the live matrix space. Equality of the actual joint output with \((\Phi_s\otimes\mathrm{id})(\omega)\) then implies equality on every input by linearity. Energy conservation as an operator law supplies (3). A purification of a faithful density has this span. So does \((1-\eta)I/d^2+\eta|\Omega\rangle\langle\Omega|\) on equal \(d\)-level factors, for \(0<\eta\le1\) and a normalized maximally entangled \(\Omega\). The spanning correlations can be arbitrarily weak. Obtaining an accurate inference when \(\eta\) is tiny is ill-conditioned. The existence of a spectator with the stated correlations is an additional premise.

Merely seeing a fixed live density recur does not identify the channel. The state \(I/d\) recurs for every channel in (1). For a timing alias take \(G=Z,\ C=X,\ s=\pi/\sqrt2\) with Pauli matrices. Both unitaries equal \(-I\) despite a nonzero generator commutator.

### What is assumed about a return

The live energy at the two sections is the same bare operator. The Hamiltonian can contain interactions in between. A finite closed unitary conserving total energy with interaction off on both sections is an example when it induces the stated input-independent map. An arrival time conditioned on the unknown live preparation need not produce such a map. If the apparatus has initial correlations with the live system or if the final interaction energy depends jointly on the two sides, (3) need not follow. Additive conservation at a boundary is a real restriction. It is weaker than postulating that the apparatus cannot supply work. The conclusion forbids any change in its *mean* energy here because of what this particular channel leaves outside.

## 4. A finite tolerance and a finite energy range

Let an actual live channel \(\Theta\) obey \(\|\Theta-\Phi_s\|_\diamond\le\epsilon\), using the diamond norm without a factor of \(1/2\). Write \(\Psi_\Theta\) for the actual complementary output. Suppose (3) for \(\Theta\) has absolute error at most \(\eta\) for every preparation. Put \(b=\operatorname{diam}(G)/2,\ r=\operatorname{diam}(R)/2\). Then
\[
 \boxed{\|\Delta\|_\infty\le 2\eta+2b\epsilon+4r\sqrt\epsilon.}   \tag{5}
\]
To see this, use the continuity theorem for Stinespring dilations to choose a common environment and isometries at operator norm distance at most \(\sqrt\epsilon\), extending the environment as necessary. The actual final observable can be centered and extended by zero. Complementary densities for the two channels on each input differ by trace norm at most \(2\sqrt\epsilon\). The ideal complement agrees on \(\rho,\mathcal P_W(\rho)\), so the actual energy difference in the complement is at most \(4r\sqrt\epsilon\). Each live energy incurs error at most \(b\epsilon\). Compare the balances on these two inputs and maximize over \(\rho\).

For \(s\operatorname{diam}(G\pm C)\le\pi\) on both branches, the inequality \(2|\sin(x/2)|\ge 2|x|/\pi\) for \(|x|\le\pi\) applied in each branch eigenbasis gives
\[
 \frac{2s^2}{\pi^2}\|[G,C]\|_2^2
 \le\operatorname{Tr}(G\Delta)
 \le \inf_{\zeta\in\mathbb R}\|G-\zeta I\|_1
 (2\eta+2b\epsilon+4r\sqrt\epsilon).
 \tag{6}
\]
Here \(\operatorname{Tr}\Delta=0\) follows from bistochasticity. This estimate need not be sharp. It shows why a very broad energy reservoir can hide the failure of exact implementation in small channel errors.

## 5. A stopping-time loophole even when the lamp is retained

For a timer picked independently *before* contact, Theorem 1 applies conditionally if each timing sector has an energy-conserving return of its own. The reduced instrument averaged over an unread duration contains less information. Here is a finite energy-conserving implementation of that averaged instrument for a noncommuting pair.

Let \(G=|1\rangle\langle1|=(I-Z)/2,\ C=X/2\) on a live qubit. Draw \(t\) from the exponential density \(e^{-t}\) on \(t\ge0\). In a native \(Z\)-display the two conditional Kraus matrices for this duration are the half sum and half difference of \(U_\pm\). Up to a common phase they are
\[
 K_0(t)=\cos(t/\sqrt2)I+i\sin(t/\sqrt2) Z/\sqrt2,\qquad
 K_1(t)=-i\sin(t/\sqrt2) X/\sqrt2 .
\]
Integration over \(t\) gives the flag-one operation \(x X\rho X\) with \(x=1/6\). The flag-zero operation multiplies each population by \(1-x=5/6\) and the upper off-diagonal by \(z=1/2+i/3\), with conjugate multiplier below. Indeed the cosine and sine means at frequency \(\sqrt2\) are \(1/3\) and \(\sqrt2/3\). The strict inequality \(|z|<1-x\) will matter.

### A finite controller with exactly the same instrument

Give the controller energies \(j=0,1,2\) with degenerate internal labels and prepare a uniform coherent superposition of the three energies on a fixed internal label. Use flag-zero vectors \(a_j,c_j\) in the corresponding energy spaces with squared norms
\[
 (\|a_j\|^2)=(1/3,1/3,1/6),\qquad
 (\|c_j\|^2)=(1/6,1/3,1/3).
\]
Choose them so that \(\sum_j\langle c_j|a_j\rangle=z\). This is possible because
\(L=\sum_j\|a_j\|\|c_j\|=(1+\sqrt2)/3>|z|\).
For example, use the same normalized overlap \(z/L\) in each two-dimensional flag-zero space. Let \(b\) be a flag-one vector of squared norm \(1/6\) at energy one, orthogonal to both families. Set \(a=\sum a_j,\ c=\sum c_j\). The desired isometry on the two initialized inputs is
\[
 |0\rangle\longmapsto |0\rangle a+|1\rangle b,\qquad
 |1\rangle\longmapsto |0\rangle b+|1\rangle c .
 \tag{7}
\]
The flag operations follow immediately. To verify conservation, project the two columns onto each **total** energy subspace. Their squared norms by total energy \(0,1,2,3\) are
\[
 (1/3,1/3,1/3,0),\qquad (0,1/3,1/3,1/3).
\]
Their within-sector inner products vanish because the flags are orthogonal. These are exactly the input Gram matrices, so extend the isometry to a unitary independently within each total energy. Its direct sum conserves the additive energy. A blockwise Hermitian logarithm also gives a time-independent generator for this unitary at one chosen duration.

This implements the entire averaged display instrument, including its conditional live states. It does not implement the specified microscopic time-resolved Hamiltonian on the live qubit and pointer. The controller begins with coherence across energies and may consume it. The example rules out inferring \([G,C]=0\) from the averaged instrument and a single conserved energy ledger alone. Even ideal observations of both output flags would be insufficient for that inference.

## 6. A second route using recurrent service of the same live system

An alternative uses the actual dynamics on the live degrees of freedom throughout a run. The following machine needs no dense family of live preparations, faithful incoming reference or exact fixed-duration gate. It uses one equilibrium reservoir, which remains a physical resource.

Write \(B=G,\ D=C\) for a fixed network. If the machine contains several internal load settings \(v\), they can instead be part of its live state, with
\[
 B=\bigoplus_v(G+V_v),\qquad D=\bigoplus_v C_v .
\]
The \(C_v\) may be arbitrary. The idle bath must be able to change \(v\) in this version. It is a single bath on the loaded device, including the energy cost of changing settings. It does not prepare a new copy at each switch.

An internal classical stage \(h=0,+1,-1\) switches between \(0\) and each contact at constant positive rates \(k_{hj}\) independent of the live system. During stage \(h\) the Hamiltonian is \(H_h=B+hD\). At the switch the live density is carried through unchanged. During idle, a trace-preserving Markov generator \(\mathcal L_0\) including the free motion has unique stationary state
\(\gamma=e^{-\beta B}/\operatorname{Tr}e^{-\beta B},\ \beta>0\).
During each contact, \(\mathcal L_\pm(\sigma)=-i[H_\pm,\sigma]\). The unnormalized conditional densities obey the time-independent equations
\[
 \dot\rho_h=\mathcal L_h(\rho_h)
 +\sum_{j\ne h}(k_{jh}\rho_j-k_{hj}\rho_h).
 \tag{8}
\]
No outside agent issues timed commands. This is a model of an open autonomous device. It represents exposure to the two native branches by a classical switch. It does not reproduce a coherent qubit interference display. Its purpose is to test when the branch dynamics can run without a work supply.

Let \(p_h=\operatorname{Tr}\rho_h,\ \sigma_h=\rho_h/p_h\) when occupied. Define input power and heat current **into** the live system as
\[
 \dot W=\sum_{h,j} p_h k_{hj}\operatorname{Tr}[(H_j-H_h)\sigma_h],
 \qquad
 \dot Q=p_0\operatorname{Tr}[B\mathcal L_0(\sigma_0)] .
\]
They obey \(\dot E=\dot W+\dot Q\) for \(E=\sum_h\operatorname{Tr}(H_h\rho_h)\). Treating the energy change at a switch as work presupposes a switch that moves the boundary without thermalizing the target. If a switch actually exchanges heat or changes the target, these are different equations. Other costs of running the switch can only be ignored when they do not provide an additional source of energy for this ledger.

### A finite-time identity

Use conditional entropy \(S_c=\sum_h p_h S(\sigma_h)\), so the entropy of the switch labels themselves is excluded. Define \(\mathcal F=E-\beta^{-1}S_c\), and the idle entropy production
\[
 \mathcal I(\sigma)=
 -\operatorname{Tr}\big[\mathcal L_0(\sigma)(\log\sigma-\log\gamma)\big]\ge0 .
\]
This is the derivative with reversed sign of relative entropy to the invariant state. Its sign follows by data processing. Direct differentiation gives
\[
 \boxed{\beta\dot W=\beta\dot{\mathcal F}
   +p_0\mathcal I(\sigma_0)
   +\sum_{h,j}p_h k_{hj} D_{\rm rel}(\sigma_h\Vert\sigma_j).}
 \tag{9}
\]
For example, the derivatives of \(p_h\) cancel in
\(\dot S_c=-\sum_h\operatorname{Tr}(\dot\rho_h\log\sigma_h)\).
A transfer from \(h\) to \(j\) gives exactly the corresponding relative entropy term. The idle contribution is \(p_0\mathcal I+\beta\dot Q\). These steps prove (9) for full-rank densities. The integrated lower bound obtained by dropping \(\mathcal I\) and replacing relative entropy by half the squared trace norm holds for singular initial states by adding a strictly positive preparation with arbitrarily small weight, evolving for fixed finite time and taking the limit. A finite-dimensional Lindblad semigroup preserves strict positivity for finite times, as can be seen from its invertible no-jump term.

**Theorem 2.** If (8) can run for arbitrarily long from any one initial preparation with \(\limsup_{t\to\infty} W(t)/t\le0\), then \([B,D]=0\). The conclusion also holds for a sequence of ever longer runs from varying initial states of this same fixed machine with sublinear available work and no other work input.

**Proof.** The conditional free energy is bounded. The classical probabilities approach the unique strictly positive stationary law \(\pi\) uniformly in their starting distribution. Equation (9) and Pinsker force the mean of \(\|\sigma_h-\sigma_j\|_1^2\) over the long runs to tend to zero along every edge. Consequently any subsequential limits of time-averaged blocks are \(\pi_h\sigma\) for a single live state \(\sigma\). Such limits exist by compactness. They solve the stationary form of (8) because the integrated derivative divided by elapsed time is bounded by \(2/t\) in trace norm. The switching terms then cancel block by block. The idle equation gives \(\sigma=\gamma\). Either active equation gives \([B\pm D,\gamma]=0\). Taking the logarithm of \(\gamma\) gives \([B,D]=0\). In the loaded device this holds in every block, even when the load energies vary.

Conversely if \([B,D]=0\), the states \(\rho_h=\pi_h\gamma\) are stationary and the mean switch work is zero. This converse is about the specified ledger. A physical device may still need resources to realize its idle bath, hold a switch setting or store a record.

### A stationary power gap

For a stationary device, set \(x=\max_\pm\|\sigma_\pm-\sigma_0\|_1\) and \(m=\min_\pm \pi_\pm k_{\pm0}>0\). Let
\[
 K=\|(\mathcal L_0|_{\operatorname{Tr}=0})^{-1}\|_{1\to1},
 \quad a=k_{0+}+k_{0-},\quad
 L=\min_{\pm}\left[k_{\pm0}+\operatorname{diam}(H_\pm)(1+Ka)\right].
\]
Use the real traceless Hermitian subspace. Its inverse exists because a nonzero traceless stationary perturbation of the faithful \(\gamma\) would violate uniqueness. The star graph has \(\pi_0 k_{0\pm}=\pi_\pm k_{\pm0}\). The idle equation therefore gives \(\|\sigma_0-\gamma\|_1\le Ka x\). Each active equation gives
\(\|[H_\pm,\sigma_\pm]\|_1\le k_{\pm0}x\).
Center the energy before bounding a commutator by its spectral diameter times the trace norm. Since \([B,\gamma]=0\), both estimates imply \(\|[D,\gamma]\|_1\le Lx\). Consequently
\[
 \beta\dot W\ \ge\ \frac{m}{2L^2}\|[D,\gamma]\|_1^2
 \ \ge\ \frac{m\beta^2\lambda_{\min}(\gamma)^2}{2L^2}
                  \|[D,B]\|_2^2 .                              \tag{10}
\]
The second inequality uses the scalar mean value theorem in the energy basis and \(\|\cdot\|_1\ge\|\cdot\|_2\). Very weak idle relaxation, rarely visited settings and extremely small equilibrium weights can make this estimate poor. No system-size independent bound is asserted.

## 7. A single trajectory without a thermalizing bath

Can one use the same stochastic switch with no thermal calibration, no simultaneous input copies and no idle heat bath? Replace \(\mathcal L_0\) by \(-i[B,\cdot]\) in (8). Let \(h_t\) be the autonomous finite-state chain, and let the conditional live state \(\rho(t)\) evolve unitarily in each interval with its current Hamiltonian \(H_{h_t}\). Jumps leave that state unchanged. The total *signed* switch work along the trajectory is now just the change in the bounded live energy, irrespective of commutation. A finite bound on net work alone has lost its force.

What survives instead is a measurable restriction on the long-run bias of the live state. Write
\[
 \mathcal A=\{B,D\}'=\{F:[F,B]=[F,D]=0\}
\]
and let \(P_{\mathcal A}\) denote Hilbert–Schmidt orthogonal projection.

**Theorem 3.** Almost surely, for each stage and each initial live density,
\[
 \frac1T\int_0^T{\bf1}_{h_t=h}\rho(t)\,dt
 \ \longrightarrow\ \pi_h\,P_{\mathcal A}\rho(0).
 \tag{11}
\]
In particular, if one time-averaged live density \(\bar\rho\) has simple spectrum, then \([B,D]=0\). A weaker sufficient condition is that \(B\) be scalar on each eigenspace of \(\bar\rho\). The time-averaged density need not have Gibbs weights or even order energies monotonically.

**Proof.** Each block \({\bf1}_{h_t=h}\rho(t)\) has drift given by (8) and a compensated jump martingale. Each matrix entry of that martingale has mean square bounded by a constant times \(T\) because the jump rates and jump sizes are bounded. Its value divided by \(T\) tends almost surely to zero. For example apply the maximal second-moment inequality on \([0,2^{m+1}]\) at threshold \(\epsilon2^m\), then sum the resulting \(O(2^{-m})\) probabilities and take a countable sequence of thresholds. Integrating the drift shows that any subsequential limit of the left side of (11) solves the stationary block equations.

Its scalar block weights must then equal \(\pi_h\). Divide each stationary equation by this weight and call the conditional blocks \(\tau_h\). Pair with \(\tau_h\) in Hilbert–Schmidt inner product and sum with weights \(\pi_h\). The Hamiltonian terms vanish and the result is
\[
 0=-\tfrac12\sum_{h,j}\pi_h k_{hj}\|\tau_h-\tau_j\|_2^2 .
\]
The conditional blocks are a single \(\tau\), commuting with all \(H_h\), hence with \(B,D\). For every \(F\in\mathcal A\), the expectation of \(F\) is preserved on every trajectory. Thus \(\operatorname{Tr}(F^\dagger\tau)=\operatorname{Tr}(F^\dagger\rho(0))\). This fixes the unique possible subsequential limit, proving (11). If \(B\) is scalar on every eigenspace of \(\tau\), it is a function of \(\tau\), so \(D\) commutes with it.

A particularly transparent case has nondegenerate \(B\). Draw an edge between its eigenstates \(i,j\) when \(D_{ij}\ne0\). Matrices in \(\mathcal A\) are exactly the diagonals constant on each connected component. Equation (11) says that the long-run population of every level in a component is the average of its initial populations. Thus retaining distinct empirical populations for distinct energies excludes every such edge.

This result concerns the integrated conditional density of one realization. Passive inspection of a changing quantum state is not free. A physical readout that disturbs the trajectory must be incorporated into its law. Neither the existence of a nondegenerate time average nor access to it follows from finite memory alone.

### A persistence criterion with no spectral assumption on the initial state

Instead consider the device in (8) without a heat bath, including its current switch label but no archive of jump times. Suppose every pair of initial live eigenstates of \(B\) with *different energies*, started with the same fixed stage, retains some positive trace-distance contrast indefinitely. The contrasts may depend on the pair. This property holds if and only if \([B,D]=0\). The premise concerns only energy eigenstates, not all live directions.

To prove necessity, take an imaginary-axis eigenobservable of the adjoint generator on the block algebra. Its components \(F_h\) obey
\[
 i[H_h,F_h]+\sum_j k_{hj}(F_j-F_h)=i\omega F_h .
\]
Take the real part of the weighted Hilbert–Schmidt pairing. The sum of squared differences again forces all \(F_h=F\). Hence \([B,F]=\omega F\) and \([D,F]=0\). At \(\omega\ne0\) every \(B\)-eigenstate has zero expectation of \(F\). At \(\omega=0\) these observables are exactly \(\mathcal A\).

If \([B,D]\ne0\), decompose the finite matrix algebra generated by \(B,D\) into simple blocks, each of the form \(M_n\otimes I_m\). In some block \(B\) has at least two distinct energies. Choose two of its eigenstates there with the same vector in the multiplicity factor. Every element of the commutant acts on that block as \(I_n\otimes M_m\), so the two expectations agree for all zero modes as well. All nondecaying modes therefore fail to distinguish them. A bounded finite-dimensional semigroup has no nontrivial Jordan blocks on the imaginary axis, and all remaining modes decay. The two states become indistinguishable. Conversely, when the commutator vanishes, each energy projector is conserved and different energies remain perfectly distinguishable.

An accessible path record can change this conclusion by allowing an inverse. Retaining an unrelated bit also fails to imply the energy criterion. The criterion identifies what the observer must preserve to obtain this implication.

### A single surviving distinction and a pointer that is never replaced

For the unitary telegraph, the existence of *any* persistent pair of distinct live preparations already implies that \(\mathcal A\) contains a nonscalar matrix, equivalently that \(B,D\) have a common proper reducing subspace. To see this, suppose \(\mathcal A=\mathbb C I\). For any nonzero imaginary-axis eigenobservable \(F\) above, \(F^\dagger F\) and \(F F^\dagger\) are in \(\mathcal A\). Hence \(F\) is a multiple of a unitary. Conjugation would then shift the finite spectrum of \(B\) by \(\omega\), so \(\omega=0\) and \(F\) must be scalar. All distinctions decay. Conversely a nonscalar conserved projection separates two preparations forever. Exactly the same argument applies to the connected two-state telegraph with just the \(+\) and \(-\) stages. The two equations \([B\pm D,F]=\omega F\) still give both required relations.

There is an exact implementation of this last dynamics with **one permanently attached qubit**. Take the joint Hamiltonian \(K=I\otimes B+X\otimes D\) and unread nonselective measurements of \(Z\) at Poisson rate \(\kappa>0\). The joint equation is
\[
 \dot\varrho=-i[K,\varrho]+\tfrac\kappa2
 \left[(Z\otimes I)\varrho(Z\otimes I)-\varrho\right].
\]
In the \(X\) eigenbasis, the two diagonal blocks \(\rho_\pm=\langle\pm x|\varrho|\pm x\rangle\) satisfy exactly
\[
 \dot\rho_\pm=-i[B\pm D,\rho_\pm]+\tfrac\kappa2(\rho_\mp-\rho_\pm).
 \tag{12}
\]
Their sum is the state of the whole live network. The pointer can begin in \(|0_z\rangle\) and is never reinitialized. There is no thermal input, loaded test module or detached pulse. Losing the measurement record is the irreversibility premise. The environment producing dephasing is still required, and its energy exchange has not been set to zero.

Consequently a single pair retaining any positive late-time contrast **on the live network alone** implies a common reducing projection. The converse also holds because \(I\otimes P\) is conserved for every projection \(P\in\mathcal A\). Alternatively one nontracial trajectory average in (11) for the internal telegraph is enough. In a class of networks for which a common projection already forces \(D=\lambda B+\nu I\), either test suffices. Such a classification of networks is a separate algebraic input.

If the final readout can also use the original pointer, there is a precise exception. Every fixed observable of the joint unital semigroup commutes with \(Z\otimes I\) by taking the real part of its Hilbert–Schmidt pairing with its generator. It must therefore take the form
\[
 I\otimes A+ Z\otimes F,\quad
 [B,A]=[D,A]=[B,F]=0,\qquad DF+FD=0 .
\]
A conserved joint parity can exist even if \(\mathcal A\) is scalar. For \(B=Z,\ D=X\), the product \(Z\otimes Z\) is conserved although the live states alone become indistinguishable. When \(\mathcal A\) is scalar, any nonzero Hermitian \(F\) above is a multiple of an involution since \(F^2\in\mathcal A\). The extra sector requires a symmetry sending \(D\) to \(-D\) while fixing \(B\). Monitoring a second noncommuting pointer axis \(X\) at any positive rate removes it. Both commutations with the monitored axes then hold on every imaginary-axis eigenobservable by the same real-part argument, leaving only \(I\otimes A\). This strengthens the noise assumption and changes what the whole apparatus can remember.

### A finite bound for independently renewed durations

For comparison, the channel \(\bar\Phi_\kappa\) in §5 averaged at exponential rate \(\kappa\), now with no accessible flag, also has a direct finite bound. Define
\[
 u=\min_{\operatorname{Tr}A=0,\ \|A\|_2=1}
       \big(\|[G,A]\|_2^2+\|[C,A]\|_2^2\big),\qquad
 r=\max_\pm\operatorname{diam}(G\pm C).
\]
For any traceless matrix \(A\),
\[
 \|\bar\Phi_\kappa(A)\|_2^2
 \le \left(1-\frac{u}{\kappa^2+r^2}\right)\|A\|_2^2 .
 \tag{13}
\]
In each branch eigenbasis, averaging the unitary channel multiplies a matrix entry at energy difference \(x\) by \(\kappa/(\kappa+ix)\). The squared norm lost is at least \(\|[G\pm C,A]\|_2^2/(\kappa^2+r^2)\). Average the two estimates by convexity of squared norm and expand the commutators. Here \(u>0\) exactly when the commutant is scalar. Iterating (13) requires fresh independent, inaccessible durations and the same live channel on subsequent returns. Equation (12) avoids this renewal assumption.

## 8. Why global equilibrium alone fails

Take \(G=Z,\ C=X\) on a live qubit, and a second qubit with
\(K=I\otimes Z+X\otimes X\). The joint Gibbs state is stationary and completely passive for \(K\). Since \(K^2=2I\), its live marginal is
\[
 \rho_{\rm live}=\frac{I-\tanh(\beta\sqrt2)Z/\sqrt2}{2} .
\]
This is strictly passive for \(G\) at every \(\beta>0\). Yet \([G,C]\ne0\). The interaction expectation is \(-\tanh(\beta\sqrt2)/\sqrt2\). The joint state carries precisely the correlation ignored by a reset or a return that treats the contact as initially independent. A qubit that has always been coupled to its target need not perform any of the tests above.

There are now three different sufficient physical premises. A separated exact return limits what energy can be written outside the live system. A thermalizing idle stage makes sustained noncommutation dissipative. A freely switching isolated live system averages away particular energy distinctions. Each requires an actual mechanism or a specified service. Global equilibrium and persistence in the abstract supply none of them automatically.

## 9. Sources and replay

The arguments above use established mathematics on quantum channels and entropy production. They are presented without a priority claim.

* Kretschmann, Schlingemann and Werner give the continuity theorem used in (5).
* Tajima, Shiraishi and Saito discuss the coherence needed for implementing unitaries subject to conservation laws. Here (2) treats the reduced two-branch channel and uses the information in its complementary output.
* Spohn develops entropy production for quantum dynamical semigroups. The only idle inequality needed for (9) is monotonicity of relative entropy under a channel with invariant state.
* Pusz and Woronowicz give the standard passivity background.

Run **python check.py** in this directory with NumPy and SciPy. Checks include the invisible energy operator, a finite controller conserving energy sector by sector for the entire time-averaged flag instrument, the switch entropy account and power gap, and a telegraph with a protected spectator. The finite tests do not establish a field limit or the physical realizability of an ideal work source.

