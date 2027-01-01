# A quantum machine that cannot keep the order

Technical appendix · 29 December 2026

## 1. What survives

Imagine two operations whose order can change inside a working memory. Once the mechanism has reset, one wants to know which readings will remain accessible indefinitely. A statistic could miss the immediate discrepancy and still see the same discrepancy carried forward by the ordinary motion of the machine. This distinction matters even for one qubit.

The main results are a finite information budget (§2), an exact test for individual observables (§3), its application to transported commutators (§§4–6) and a finite autonomous machine with an internal clock and arbitrary consistent transport (§§7–10). The last construction exhibits a limitation. A family of machines has exactly the same stage currents and clock records while an independently calibrated sensor can see different histories.

The entire machine that may ever participate in recovery is included in its state. This includes controllers, persistent ancillas, batteries and any route information that might return. The Markov channel assumption concerns the boundary *after* that accounting. The proof permits fresh environments which never return. A closed reversible system with full environmental access can retain the order. No argument below forces the loss of that access.

Sections 1–10 use finite dimensional Hilbert spaces. Section 11 separately examines a canonical quantum latch. We use natural logarithms, trace distance \(D(\rho,\tau)=\|\rho-\tau\|_1/2\) and entropy \(S\) in nats. Composition acts from right to left. The algebra of a family of observables always includes the identity.

## 2. A finite budget without stationary operation

Consider \(N\) successive channels \(\Phi_j\) on a machine, for \(j=0,\ldots,N-1\). The states obey \(\sigma_{j+1}=\Phi_j(\sigma_j)\). Initial states can have arbitrary rank. Purify \(\sigma_0\) with \(R_0\). Dilate each channel by an isometry into the next machine and a fresh output \(E_j\). Write \(R_j=R_0 E_0\cdots E_{j-1}\) and let \(A\) denote the final machine. All information quantities below use the resulting joint state.

**Proposition 1.** The following identity holds exactly.

\[
 \sum_{j=0}^{N-1} I(A:E_j\mid R_j)=2 S(\sigma_N)-I(A:R_0).
 \tag{1}
\]

Indeed the left side telescopes to \(I(A:R_N)-I(A:R_0)\), and \(A R_N\) is pure. Each term is nonnegative by strong subadditivity. The purification is bookkeeping. No physical copy of the input is required.

Suppose that the channel at \(j\) admits a specified decomposition
\(\Phi_j=p_j\Phi_{j0}+q_j\Phi_{j1}\) with positive, input-independent weights summing to one and both branches trace preserving. Choose a dilation with an orthogonal branch flag in \(E_j\). Let \(F_{j+1}=\Phi_{N-1}\cdots\Phi_{j+1}\), using the identity after the last return. Immediately before step \(j\), the pure state \(\Omega_j\) of \(R_j\) and the current machine purifies \(\sigma_j\). The branch states are

\[
 J_{ji}=(\operatorname{id}_{R_j}\otimes F_{j+1}\Phi_{ji})(\Omega_j).
\]

Let \(\chi_j\) denote the Holevo information of this two-state ensemble. Measuring the flag in \(E_j\) and discarding the other environment outputs contracts the conditional information in (1). The flag and \(R_j\) are independent because each branch is trace preserving. Hence the remaining conditional information equals \(\chi_j\). In particular

\[
 \sum_j \chi_j \ \le\ 2 S(\sigma_N)- I(A:R_0).
 \tag{2}
\]

For a state-dependent instrument, replace \(\chi_j\) by the information about the outcome in \(A R_j\) minus its information in \(R_j\). An outcome can simply reveal a preexisting record. In that case the branch interpretation below requires additional work.

### A trace-distance bound for every dominated preparation

At time \(j\) let \(\tau_j\) be a possible input with \(\tau_j\le c_j\sigma_j\) in operator order. The input may be extended by a spectator, with this inequality imposed on its machine marginal. Let \(D_j(\tau_j)\) be the trace distance between outputs of \(F_{j+1}\Phi_{j0}\) and \(F_{j+1}\Phi_{j1}\) on that input including the spectator. Then

\[
 \boxed{\displaystyle\sum_j\frac{p_j q_j}{c_j}D_j(\tau_j)^2
 \le S(\sigma_N)-\tfrac12 I(A:R_0).}
 \tag{3}
\]

To prove this, filter \(R_j\) so that on success the input is the desired purification. In Schmidt bases the successful contraction on the reference has transpose \(\sigma_j^{-1/2}\tau_j^{1/2}/\sqrt{c_j}\) on the support, with pseudoinverse where needed. Its norm is at most one by domination, and the success probability is \(1/c_j\). A further reference channel obtains any extension. The filter commutes with all operations on the machine. It succeeds with the same probability for both labels. Data processing and conditioning on success give at least \(1/c_j\) times the successful ensemble information as a lower bound on \(\chi_j\). For an ensemble with weights \(p,q\), states \(\rho_0,\rho_1\) and mean \(\bar\rho\), its information is

\[
 \sum_i p_i D_{\rm rel}(\rho_i\Vert\bar\rho)
 \ \ge\ 2\sum_i p_i D(\rho_i,\bar\rho)^2
 \ =\ 2pq D(\rho_0,\rho_1)^2 .
\]

The inequality follows from quantum Pinsker in nats, or by measuring the sign of the difference and using binary Pinsker. This proves (3).

### A stationary consequence

For a repeated return \(\Phi=p\Phi_0+q\Phi_1\) with faithful fixed state \(\sigma\), choose the same test input \(\tau\le c\sigma\) at each position. The distances at successive remaining lengths decrease by channel contractivity. Applying (3) with \(N=n+1\) gives

\[
 D(\Phi^n\Phi_0\tau,\Phi^n\Phi_1\tau)
 \le \sqrt{\frac{c\,S(\sigma)}{pq(n+1)}} .
 \tag{4}
\]

For a bistochastic return on \(d\) levels, one may take \(c=d\) for any input, even entangled with a spectator, using \(\sigma=I/d\). For its purification \(c=1\). For random unitaries preserving the same \(\sigma\) individually, (2) is exact. At remaining length \(n\) the branch unitary can be moved to the purifying reference, leaving its input spectrum unchanged. Both conditional joint entropies therefore equal the entropy of the \(n\)-step joint state. The ensemble information is the increment of this entropy on adding one step. These increments telescope.

Equation (3) is an accounting identity and bound in information units. It makes no identification of nats with mechanical energy, heat or the power drawn by a controller.

## 3. The exact test for an individual observable

Fix a channel \(\Phi\) with faithful invariant density \(\sigma>0\), and let \(T=\Phi^*\) be its Heisenberg map. A Hermitian reading \(f\) is called *retained* when, for every pair of preparations with different expectation of \(f\), the trace distance between their evolved states stays bounded away from zero for arbitrarily many returns. The bound may depend on the pair. This uses all mixed preparations, including small perturbations of a full-rank preparation. Readout may use the final machine and the known return number. Restricting readout can only make this test harder.

**Proposition 2.** The retained readings are exactly the Hermitian elements of

\[
 \mathcal A=\operatorname{span}\{B:T(B)=\lambda B,\ |\lambda|=1\}.
\]

This is a finite dimensional unital star algebra. The restricted map \(T|_{\mathcal A}\) is a star automorphism. In every Kraus presentation \(T(B)=\sum_i K_i^\dagger B K_i\), its elements obey

\[
 B K_i=K_i T(B).
 \tag{5}
\]

For a trace-preserving two-branch mixture with input-independent weights, (5) implies \(T_0(B)=T_1(B)=T(B)\) by summing over the corresponding Kraus families. Nothing requires the branch to have a unitary inverse.

**Proof.** The unital map \(T\) is power bounded, so the eigenvalues on the unit circle have no nontrivial Jordan blocks. For a peripheral eigenoperator \(B\), the positive Schwarz defect \(T(B^\dagger B)-T(B)^\dagger T(B)\) has zero expectation in \(\sigma\). Faithfulness forces the defect to vanish. The same holds for \(B^\dagger\). In a Stinespring isometry \(V=\sum_i K_i\otimes |i\rangle\), the defect is the square of \((B\otimes I)V-VT(B)\), meaning its adjoint times itself. This proves (5) and gives multiplicativity on both sides of every peripheral eigenoperator. Products of these eigenoperators are peripheral or zero, proving the algebra and automorphism statements.

If \(f\in\mathcal A\), read \(T^{-n}f\) after \(n\) returns. Its norm equals \(\|f\|_\infty\) and the initial expectation is recovered exactly. If \(f\notin\mathcal A\), take its nonzero Hilbert–Schmidt orthogonal remainder \(B\) after projection onto \(\mathcal A\). This remainder is Hermitian and traceless. The states \(I/d\pm\epsilon B\) have different expectation of \(f\) for small positive \(\epsilon\). All peripheral contributions to \(\operatorname{Tr}(B T^n g)\) vanish, and the decaying spectral subspace tends uniformly to zero on the compact unit ball of tests \(g\). The trace distance between the two evolved states therefore tends to zero. This proves necessity. The linear-space criterion uses finite dimensionality alone. Faithfulness gives the ordinary product and (5).

Equivalently, \(\mathcal A\) is the intersection of the multiplicative domains of all powers of \(T\). Inclusion in that intersection follows from the automorphism property. In the other direction, being in all those domains gives constant norm under every power in the Hilbert norm \(\|B\|_\sigma^2=\operatorname{Tr}(\sigma B^\dagger B)\). The map is a contraction in this norm by Schwarz. Its peripheral eigenspace reduces the contraction since equality holds there, and all remaining powers decay. Constant norm therefore excludes any remaining component.

### Three boundaries of the result

* A transient preparation can break branch equality. Take a classical three-level channel with levels \(0,1,*\) dephased at every step. Levels \(0,1\) are absorbing. Level \(*\) goes to \(0\) with probability \(p\) or \(1\) with probability \(q\). The reading \(\operatorname{diag}(1,-1,p-q)\) is fixed, although the two branches disagree on \(*\). There is no faithful fixed state. The finite budget assigns no finite domination constant to \(*\) on the stationary support.
* A retained register need not contain all directions. Orders acting only on a gauge subsystem leave the entire other subsystem protected. More generally each simple matrix block of \(\mathcal A\) is a protected matrix factor with a multiplicity space. The automorphism may permute equal blocks.
* The Kraus relation concerns the completed channel. A retained tag can control an inverse before reset. The effective channel is then the identity, regardless of the two bare operations. An inaccessible label cannot be treated as lost if its physical carrier ever couples back.

## 4. A commutator carried by the common motion

Take \(U=e^{asX}e^{bsY}\), \(V=e^{bsY}e^{asX}\) for skew-Hermitian \(X,Y\), and let the machine mix the two unitary channels with positive probabilities. Put \(\operatorname{Ad}_U B=U B U^\dagger\) and \(W=V U^\dagger\). A fixed \(s\) and fixed durations satisfy the exact criterion

\[
 f\in\mathcal A_s
 \quad\Longleftrightarrow\quad
 [f,\operatorname{Ad}_{U}^{k} W]=0
 \quad\text{for all integers } k\ge0 .
 \tag{6}
\]

Indeed (5) first gives \([f,W]=0\), and the same holds for \(T^k f=\operatorname{Ad}_{U^{-k}}f\). Conversely these commutators imply the orbit under \(T\) agrees with the unitary orbit, which conserves the Hilbert–Schmidt norm. The contraction argument of §3 then proves retention. No compensating operation has been applied to the machine.

Set \(A=aX+bY\), \(C=[Y,X]\). Then \(W=I+ab s^2 C+O(s^3)\) and \(U=I+sA+O(s^2)\). A reading retained for arbitrarily small steps at a fixed ratio must commute with
\[
 \operatorname{Ad}_{e^{tA}}C\qquad(t\ge0).
 \tag{7}
\]
Use \(k=\lfloor t/s\rfloor\) in (6), subtract the identity and divide by \(ab s^2\). A first nested condition also follows using just \(k=1\) minus \(k=0\), divided by \(ab s^3\). These arguments need the same reading \(f\) as \(s\) varies.

**Proposition 3.** Suppose the ratio \(a/b\) ranges over an open positive interval and for each ratio the same reading survives arbitrarily small positive steps. Then the exact test is commutation with the entire derived Lie algebra
\[
 [f,[\mathfrak g,\mathfrak g]]=0,\qquad
 \mathfrak g=\operatorname{Lie}_{\mathbb R}(X,Y).
 \tag{8}
\]
Conversely (8) is sufficient at every duration.

**Proof.** Differentiation in (7) at zero and polynomial interpolation in \(a/b\) imply commutation with every sum of nested words on \(C\) having fixed counts of \(\operatorname{ad}_X,\operatorname{ad}_Y\). To isolate the individual words, induct on length. Exchanging adjacent letters changes a word by a signed term \(D_{\rm prefix}[C,D_{\rm suffix}C]\). By the derivation rule this is a sum of brackets of strictly shorter words, all commuting with \(f\) by induction. Therefore all permutations have the same commutator with \(f\). Their sum has zero commutator, so each does. The span of the words is an ideal containing \(C\) with abelian quotient, and is contained in the derived algebra. This proves necessity.

For sufficiency let \(\mathcal B\) be the commutant of the derived algebra. The derivations \(\operatorname{ad}_X,\operatorname{ad}_Y\) act on \(\mathcal B\) by the ideal property. There they commute since their bracket is \(\operatorname{ad}_{[X,Y]}\). Their exponentials therefore act in the same order-independent way on \(\mathcal B\), a reversible sector of the channel.

The independent-ratio test is stronger than a single machine test. Section 7 gives a family where one fixed machine suffices. In all cases a noncommuting elementary action can coexist with protected readings. It is the induced action on those readings that is restricted.

## 5. Finite observation time still sees the transported obstruction

Suppose \([f,\operatorname{Ad}_{e^{tA}}C]\ne0\). Write \(\Phi_s\) for the repeated unitary mixture, \(\Delta_s=\operatorname{Ad}_V-\operatorname{Ad}_U\). Choose a density \(\tau\) with
\[
 L=ab\operatorname{Ad}_{e^{tA}}[C,\tau],
 \qquad \operatorname{Tr}(fL)\ne0 .
\]
Such a density exists by cyclicity and separation by states. With \(k=\lfloor t/s\rfloor\),
\[
 \frac{\Phi_s^k\Delta_s\tau}{s^2}= L+O(s)
\]
in trace norm. Indeed the branch difference on \(\tau\) is \(ab s^2[C,\tau]+O(s^3)\) and each averaged step differs in norm from \(\operatorname{Ad}_{e^{sA}}\) by \(O(s^2)\). The \(k\) errors add at most linearly by contractivity.

The pair \(\rho_\pm=I/d\pm\epsilon L\) is positive for small fixed \(\epsilon>0\) and has a nonzero reading gap independent of the step. By (4) and trace-distance contractivity,
\[
 D(\Phi_s^n\rho_+,\Phi_s^n\rho_-)
 \ \le\ 2\epsilon\sqrt{\frac{d\log d}{pq(n+k+1)s^4}}+O(s).
 \tag{9}
\]
The error is uniform in \(n\). Thus one can lose a fixed distinction when \(ns^4\to\infty\) even if \(f\) commutes with the instantaneous bracket. No unlikely word of length \(1/s\) has to be selected. The averaged common drift carries the bracket.

## 6. A qubit with an exact fourth-order rate

Take \(X=-i\sigma_x/2,\ Y=-i\sigma_y/2\), equal durations \(a=b=1\) and fair order. The candidate reading \(f=\sigma_z\) commutes with \([X,Y]\) but fails (7). Let \(c=\cos s,\ u=\sin s,\ r=c+u^2/2=1-(1-c)^2/2\). Averaging the two Bloch rotations gives eigenvalue \(r\) along \((x+y)/\sqrt{2}\) and the following block on \(((x-y)/\sqrt{2},z)\).

\[
 B=
 \begin{pmatrix}
 c-u^2/2 & u(1+c)/\sqrt 2\\
 -u(1+c)/\sqrt 2 & c^2
 \end{pmatrix}.
\]
Its determinant is \(r\). Write \(B=hI+K\) with \(h=\operatorname{Tr}(B)/2\) and \(K\) having diagonal entries \(\delta,-\delta\) and off-diagonal entries \(b',-b'\). Here \(\delta=-(1-c)^2/4\) and \(b'=u(1+c)/\sqrt2\). For small \(s>0\), \(K^2=-\omega^2 I\) with \(\omega=\sqrt{b'^2-\delta^2}\). Thus
\[
 B^n=r^{n/2}\left[\cos(n\theta)I+
 \sin(n\theta) K/\omega\right],
 \qquad \theta=\arg(h+i\omega).
\]
Since \(\delta/b'=O(s^3)\), the matrix in brackets differs from an orthogonal rotation by \(O(s^3)\) uniformly in \(n\). For the two opposite \(z\) preparations the trace distance is \(\|B^n(0,1)^\top\|_2\). Consequently
\[
 ns^4\longrightarrow T
 \quad\Longrightarrow\quad
 D_n\longrightarrow e^{-T/16}.
 \tag{10}
\]

At any fixed sufficiently small step this reading eventually disappears. The first bracket alone would have missed the loss.

## 7. A single machine with an internal clock graph

Let a finite connected simple graph with at least two vertices label possible readings of an internal clock. These labels need not be positions or equal durations. At each vertex \(v\) attach a \(d\)-level system. Choose one orientation of every edge and a unitary \(G_e\) from its tail \(v\) to its head \(w\), with the reverse traversed by \(G_e^\dagger\). Define
\[
 L_e=|w\rangle\langle v|\otimes G_e,\qquad
 P_v=|v\rangle\langle v|\otimes I_d.
\]
Choose real \(z_v\) so the absolute edge gaps are nonzero and pairwise distinct. For example \(z_v=2^v\) for integer labels suffices, since the lower power is determined by the power of two dividing each gap. Use only
\[
 X=\lambda X_0,\qquad X_0=\sum_e(L_e-L_e^\dagger),\qquad
 Y=i\sum_v z_v P_v.
\]
The two orders are \(U=e^{sX}e^{sY}\) and \(V=e^{sY}e^{sX}\). A single order mixture at fixed \(s,\lambda\) is applied at every return. The choice of a graph and the unitaries is physical input.

**Proposition 4.** For every sufficiently small fixed \(\lambda>0\), and every sufficiently small fixed \(s>0\) at that \(\lambda\), the protected algebra of this one return is exactly
\[
 \mathcal P=
 \left\{\sum_v|v\rangle\langle v|\otimes F_v:
         F_w=G_e F_v G_e^\dagger\ \text{on each edge}\right\}.
 \tag{11}
\]

**Proof.** Elements of \(\mathcal P\) commute with \(L_e,L_e^\dagger\), hence with \(X,Y,U,V\). Conversely (6) implies commutation with every matrix
\[
 B_k(s,\lambda)=
 \left(\frac{\operatorname{Ad}_U-I}{s}\right)^k
 \frac{VU^\dagger-I}{\lambda s^2},\qquad
 0\le k<2|E|.
\]
Here the \(I\) subtracted from \(\operatorname{Ad}_U\) is the identity map. Taking \(s\to0\) first, then \(\lambda\to0\), the matrices tend to
\[
 \operatorname{ad}_Y^k [Y,X_0].
\]
The \(2|E|\) directed matrix units \(L_e,L_e^\dagger\) with their unitary blocks are eigenvectors of \(\operatorname{ad}_Y\) with pairwise distinct eigenvalues \(\pm i(z_w-z_v)\). Each occurs with nonzero coefficient in \([Y,X_0]\). The Vandermonde matrix is invertible, so the limiting common commutant is exactly their commutant. Since \(L_e^\dagger L_e=P_v\) and \(L_e L_e^\dagger=P_w\), this is \(\mathcal P\).

To transfer this statement to a fixed machine, stack the linear maps \(F\mapsto [F,B_k]\) into one matrix. A maximal nonzero minor at the iterated limit stays nonzero first for all sufficiently small fixed \(\lambda>0\) in the \(s=0\) limit, then for all sufficiently small \(s>0\) at that \(\lambda\). Thus kernel dimension cannot exceed \(\dim\mathcal P\), while inclusion in the other direction always holds. This proves (11). The limit is a proof of a nonzero minor. The machine never sweeps a control parameter.

### What the cycles determine

Choose a root and one path from it to every vertex, with ordered products \(W_v\). A reading is specified by a root matrix \(F\), transported as \(F_v=W_v F W_v^\dagger\). It is well defined exactly when
\[
 [F,W_w^\dagger G_e W_v]=0\quad\text{for every edge.}
\]
Thus the protected algebra is the commutant of the loop transports, or holonomy. Trees protect the full root matrix algebra. On a graph with cycles the full matrix algebra survives precisely when every loop is scalar. A single qubit loop with two unequal eigenvalues retains the two-dimensional diagonal algebra in its eigenbasis. Two loops with incompatible eigenbases can leave only scalars.

Scalar loop phases can still change interference in the clock sector. The identical clock statistics claimed below use transports with *identity* holonomy.

## 8. Building the order choice into the dynamics

To remove an imposed schedule, add five internal stage labels \(0,a,b,c,d'\) with two directed cycles. The gate on each forward edge, in traversal order, is shown below.

| Path | First gate | Second gate | Third gate |
|---|---|---|---|
| \(0\to a\to b\to0\) | \(e^{sY}\) | \(e^{sX}\) | \(I\) |
| \(0\to c\to d'\to0\) | \(e^{sX}\) | \(e^{sY}\) | \(I\) |

For every forward edge \(i\to j\) with gate \(Q_{ji}\) use jump operators
\[
 K_{ji}=\sqrt{r_+}\,|j\rangle\langle i|\otimes Q_{ji},
 \qquad K_{ij}=\sqrt{r_-}\,|i\rangle\langle j|\otimes Q_{ji}^\dagger ,
 \qquad r_\pm>0 .
\]
The time-independent Heisenberg generator has only the dissipators
\[
 \mathcal L(B)=\sum_\ell
 \left(K_\ell^\dagger B K_\ell
 -\tfrac12\{K_\ell^\dagger K_\ell,B\}\right).
\]
This is an autonomous open Markov model. The continuous parameter describes its law. No gate is switched at an externally chosen instant. The order is available temporarily in the stage, then a completed path returns to the common stage. Reverse jumps permit backtracking and reverse loops, so the first-return channel differs from the literal two-branch mixture. The following calculation keeps the full generator.

The uniform density is invariant by equality of total incoming and outgoing rates at every stage. For an imaginary-axis eigenoperator \(\mathcal L(B)=i\omega B\), the identity
\[
 \mathcal L(B^\dagger B)-\mathcal L(B^\dagger)B-B^\dagger\mathcal L(B)
 =\sum_\ell [K_\ell,B]^\dagger[K_\ell,B]
\]
has zero invariant expectation. Hence \(B\) commutes with all the jumps and their adjoints, and is fixed. Conversely every such matrix is fixed. Boundedness of the semigroup and the spectral argument of §3 identify these as exactly the retained readings, taking Hermitian parts.

Commutation with \(K_\ell^\dagger K_\ell\) makes \(B\) stage diagonal. Following the gates along the cycles shows its stage-zero value must commute with \(U,V\). Such a value obeys (6) and thus belongs to \(\mathcal P\) by Proposition 4. It then commutes with both elementary gates. All five values coincide, so the exact retained algebra on the whole stage machine is
\[
 I_5\otimes\mathcal P.
\]

At stationarity the visible stage path has mean log forward to reverse likelihood ratio per unit time
\[
 \dot S_{\rm stage}=\frac65(r_+-r_-)\log(r_+/r_-).
 \tag{12}
\]
There are six unoriented edges, each with forward and reverse fluxes \(r_+/5,r_-/5\). This is a path statistic of the measured stage. Under an appropriate local detailed-balance realization it is the stage entropy production. It need not include hidden heat, the cost of the gates, or the cost of the reservoirs. The same retained algebra exists at zero stage current and at nonzero current. A finite isolated device supplying an indefinite biased current has not been constructed here.

## 9. Conditional histories and a cost ambiguity

Suppose \(G_e=W_w W_v^\dagger\) and define \(\mathcal W=\sum_v|v\rangle\langle v|\otimes W_v\). Let \(m\) be the number of clock labels. For every root density \(\rho\) the machine has the stationary state
\[
 \omega_\rho=\frac{I_5}{5}\otimes
 \frac{1}{m}\sum_v |v\rangle\langle v|
 \otimes W_v \rho W_v^\dagger.
 \tag{13}
\]
Conjugation by \(I_5\otimes\mathcal W\) takes the machine with all \(G_e=I\) to this one. Equation (13) follows by applying that conjugation to the uniform stage and clock density times \(\rho\). The phase registers can be at stationarity while the state seen at clock label \(v\) is \(W_v\rho W_v^\dagger\). The state (13) is a mixture. It supplies conditional statistics, without a claim that the labels form a monotone time, that an unobserved trajectory passed through each label, or that the state solves a Hamiltonian constraint.

The retained quantity corresponding to a lab observable \(O\) evaluated at clock label \(v\) can be read as a parallel observable with root value \(F=W_v^\dagger O W_v\). Its expectation in (13) is \(\operatorname{Tr}(O W_v\rho W_v^\dagger)\). The value may change with the requested label even though each such parallel reading is fixed. The projector onto a particular clock label is generally *not* fixed.

The conjugation proves a precise nonidentifiability statement. All generator spectra, the path statistic (12), and clock-label and stage measurement records with correspondingly transformed preparations and measurement operations are identical for every choice of \(W_v\). In particular the usual label projectors and their Lüders operations commute with the conjugation. Start at a root with \(W_{\rm root}=I\) to use literally the same initial sensor state. A sensor measured with a fixed common fibre convention can still distinguish \(W_v=I\) from, say, a rotation about the \(x\) axis at the next label.

The same argument applies to an energy measurement or repair mechanism only when its full coupling and preparation transform covariantly or commute with this conjugation. One may attach a finite register acted on by stage-dependent repair and leakage maps that are identity on clock and fibre. Covariance then holds for the joint system and all its stage and register accounts. A physical cross-label calibration that is held fixed while the fibre is changed can break the equivalence. The example supplies no universal value of a stiffness or gravitational constant.

## 10. A local version with actual hops

The interference model above uses global hopping pulses. There is an alternative with strictly edge-local jumps. On a strongly connected graph use
\[
 J_{wv}=\sqrt{k_{wv}}\,|w\rangle\langle v|\otimes G_{wv}
\]
for the movement \(v\to w\), with positive rates on allowed edges and inverse transport on reverse edges where present. A classical stationary distribution \(\pi\) gives the faithful density \(\sum_v \pi_v|v\rangle\langle v|\otimes I_d/d\). The same commutator-square argument shows that the retained algebra is again (11). For a flat connection the stationary conditional histories have weights \(\pi_v\), and on a resolved path a state beginning at \(v\) reaches \(w\) with transport \(W_w W_v^\dagger\), regardless of the route.

This version makes the source of order loss transparent. Two different routes ending at the same label cannot change a retained reading. The model does assume the connection on each edge. On a tree it permits every connection. In both implementations, nontrivial conditional change and indefinite preservation are compatible. The graph, rates and transport law are inputs, and the theorem alone selects none of them.

## 11. A quantum limit on the mechanical clearing experiment

This section changes models. Consider the one-setting experiment in the main paper, now with three canonical pairs on the line, \((T,P)\) for the clock, \((a,p)\) for the latch and \((b,q)\) for a fresh receiver. Each pair obeys the canonical commutator with \(i\hbar\). Here \(b\) denotes a receiver coordinate. Write the constant load offset as \(b_0\). Statements involving derivatives hold on smooth wavefunctions of compact support in the joint \((P,p,q)\) representation, or on domains where all indicated moments and commutators are defined. The smooth functions below include \(n(P)=e^P\) and \(C(P)=P^2/2+b_0\).

### What a quantum reset cannot do

A normal channel on the latch cannot leave the entire position distribution unchanged for every input and replace the momentum distribution by a fixed normal law. Indeed its Heisenberg map \(T_{\rm r}\) would fix every \(e^{ika}\), which is then in its multiplicative domain by the isometry argument in §3. If \(T_{\rm r}(e^{ilp})=\varphi(l)I\), applying the channel to the Weyl relation gives
\[
 \varphi(l) I =
 T_{\rm r}(e^{ika} e^{ilp} e^{-ika})
 =e^{-i\hbar k l}\varphi(l) I .
\]
This contradicts continuity of \(\varphi\) at zero and \(\varphi(0)=1\). A latch that begins sharply at both \(a=p=0\) is already a classical idealization.

### An exact noisy realization

Use the same write and use unitaries, generated respectively by \(p\,n(P)\) for integrated strength one and \(a C(P)\) for strength \(s\). The inverse write has strength minus one. At release perform the linear canonical transformation
\[
 (a,p\,;\ b,q)\longmapsto(a+b,q\,;\ a,p-q).
 \tag{14}
\]
This is a shear generated by \(a q\) followed by swapping the two output modes. The new latch has a fresh momentum and added position noise. A centred receiver obeys \(\operatorname{Var}(b)\operatorname{Var}(q)\ge\hbar^2/4\). The following equations are exact Heisenberg identities for this sequence, with the symbols on the right denoting initial operators.

\[
 \begin{aligned}
 T_{\rm early} &= T+s(a+n)C'+(p-q)n',\\
 T_{\rm late}  &= T+s(a+n)C'+s C n',\\
 (a_{\rm out},p_{\rm out}) &= (a+b,q),\\
 p_R&=p-q-s C,\qquad
 b_{R,\rm early}=a+n,\quad b_{R,\rm late}=a .
 \end{aligned}
 \tag{15}
\]

For example the write shifts \(T\) by \(p n'\) and \(a\) by \(n\). The use adds \(s(a+n)C'\) to \(T\) and subtracts \(sC\) from \(p\). The inverse write uses \(q\) if release has occurred and \(p-sC\) otherwise. The receiver position records which operation was performed first. If this mode returns, the tag cannot be discarded from the model.

Since \(p_R\) and \(n'(P)\) commute, the mechanical relation survives as an operator identity,
\[
 \boxed{T_{\rm late}-T_{\rm early}=-n'(P)p_R.}
 \tag{16}
\]
The left hand side is a difference of pullbacks for alternative protocols. Its second moment need not equal that of two independent clock measurements. The right hand side can be sampled through commuting final \(P,p_R\). By Robertson's uncertainty relation,
\[
 \operatorname{Var}(a)\operatorname{Var}(T_{\rm late}-T_{\rm early})
 \ \ge\ \frac{\hbar^2}{4}|\langle n'(P)\rangle|^2 .
 \tag{17}
\]
Even perfect cancellation of the mean load leaves a spread. The latch also accumulates position noise unless it is replaced or repaired.

### What an energy null would mean

Suppose the initial clock is independent of the two auxiliary modes and \(\langle p-q\rangle=0\). The calibrated excess in the receiver energy over a trial with the use switched off is
\[
 \Delta E_R
 =\frac{\langle p_R^2\rangle_s-\langle p_R^2\rangle_0}{2M}
 =\frac{s^2}{2M}\langle C(P)^2\rangle
 \ \ge\ \frac{s^2\hbar^2|\langle C'(P)\rangle|^2}
 {8M\operatorname{Var}(T)} .
 \tag{18}
\]
The inequality uses \([T,C(P)]=i\hbar C'(P)\). This is a precision constraint on the calibrated excess, separate from the blank's baseline energy. At fixed \(s\ne0\), equality to zero requires support in the kernel of \(C\). For the quadratic load on the full line its zero set has zero Lebesgue measure, so no normal density achieves this. A constrained physical Hilbert space, a finite tolerance or a limiting prescription would require its own construction.

For instance let the clock momentum be Gaussian of mean \(P_0\ne0\) and variance \(v\), with \(\operatorname{Var}(T)=\hbar^2/(4v)\). At \(b_0=-P_0^2/2\), the classical load vanishes at the mean. The actual \(\langle C^2\rangle=P_0^2v+3v^2/4\) approaches the lower bound \(P_0^2v\) to leading order as \(v\to0\). Achieving that limit sacrifices clock localization. Nothing in the finite quantum memory theorem removes this separate obstruction.


### There can be a difference even before applying the load

At \(s=0\) let \(\mathcal R\) implement (14) and \(W=\exp[-i p n(P)/\hbar]\). The two unitaries are
\[
 U_{\rm late}=\mathcal R,\qquad
 U_{\rm early}=W^\dagger\mathcal R W
 =\mathcal R\exp[-i(p-q)n(P)/\hbar],
\]
since \(\mathcal R^\dagger p\mathcal R=q\). For a product of a normal clock density \(\rho\) and a normal auxiliary state \(\eta\), tracing out the auxiliary modes leaves \(\rho\) unchanged in the late case. In the early case the reduced clock kernel is
\[
 \rho(P,P')\,
 \operatorname{Tr}\!\left(\eta\,
 e^{-i(p-q)(n(P)-n(P'))/\hbar}\right).
 \tag{19}
\]
For injective \(n\), the second factor has modulus strictly less than one off the diagonal. The spectral law of \(p-q\) in a normal state is absolutely continuous. A unit-modulus mean of a phase would require the phase to be constant almost surely, impossible for a nonzero frequency. Since a nonzero trace-class kernel is Hilbert–Schmidt and the diagonal has measure zero, (19) strictly decreases purity. For centred \(p-q\) and finite second moments the early clock variance already exceeds the late variance by \(\langle(n')^2\rangle\operatorname{Var}(p-q)\) at \(s=0\).

Thus the classical mean difference and the calibrated energy excess can carry the intended signal while the two *whole quantum channels* differ for an independent reason. A quantum realization must specify which distinctions are protected, how a blank is prepared and whether the controller can recover the setting coherently.

## 12. Scope and sources

These calculations use standard channel theory. The finite entropy account, the transported-bracket tests, the qubit rate and the fixed-machine realization are proved here without a priority claim. They concern a quantum memory and a finite clock graph. Any inference about the geometry of a continuum requires a separate argument identifying the controlled operations and retained observables.

* Blume-Kohout, Ng, Poulin and Viola, Information-preserving structures develops the operational background for preserved codes.
* Rahaman, Multiplicative Properties of Quantum Channels and Decoherence-free algebras in quantum dynamics treat the relation between peripheral and multiplicative structures. See also Relationships between the decoherence-free algebra and the set of fixed points.
* Ruskai, Inequalities for Quantum Entropy reviews strong subadditivity and monotonicity.
* Page and Wootters, Evolution without evolution motivates asking for change conditional on internal clocks. Bausch and Crosson analyze circuit Hamiltonians and graphs with unitary labels. Equations (11)–(13) concern a specific dissipative machine.
* Seifert, Stochastic thermodynamics discusses the relation of trajectory ratios to physical entropy production.

Run **python check.py** with NumPy, SciPy and SymPy from this directory. These are finite numerical checks. They do not replace the proofs.

