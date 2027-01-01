# How to make a phase comparison out of finite stock

Two tasks that sound similar have different prices. Moving a coherence between distinct energy allocations into neutral memory requires a reference with a sufficiently long energy ladder. Giving many stations the same convention for the sign of a quarter-turn on a degenerate register can take a single shared binary orientation. Even the latter requires a way for the stations to receive the convention. This note gives finite protocols and accounts for those transmissions.

Throughout, $\hbar=1$. The statements are conditional on the listed interactions and records. A charge can be particle number, or a bare energy in units of a gap. The distinction between that charge and the generator of all motion is essential.

## 1. What “initially invariant” can mean

Let $Q$ include all bare charges, preparation stock, batteries, discarded material, and the moving parts of the controller. Assume a time-independent generator $G$ obeys $[G,Q]=0$. A state sharp in $Q$ is allowed to evolve inside its degenerate sector. This supplies no external origin of the phase conjugate to $Q$. Indeed $[\rho,Q]=0$ persists, and if $Q=Q_A+Q_B$, then $[\rho_A,Q_A]=0$. Conditioning on any outcome whose effect at B commutes with $Q_B$ still gives a state commuting with $Q_A$. This follows by moving the charge rotation through the partial trace. A remote read of a phase that violates this condition has already used an asymmetric apparatus. A reference built here is relational.

A stronger input $[\rho,G]=0$ leaves all single-time probabilities fixed. An observer cannot evolve from a state concentrated on an unbuilt instrument into a state concentrated on the built instrument under that same $G$. Correlations conditioned on a clock reading in a stationary state are possible. The transition between two unconditioned preparations does not follow. Likewise the maximally mixed state on a full charge sector is invariant under any unitary in it. Our construction spends a selected configuration inside a degenerate sector, including blank memories. That order has a price even at zero mean change of $Q$.

If $Q$ has simple spectrum and $[G,Q]=0$, no state sharp in $Q$ can be used this way. A scale is also inaccessible without a second standard. Replacing $G\mapsto cG$ and every duration by its value divided by $c>0$ leaves all probabilities unchanged. What can be made is an internal unit or ratio.

## 2. A sharp single-comparison theorem

The two laboratories have separated. During the comparison every private operation, including its apparatus, preserves the entire local charge. The observers may compare neutral bits afterwards over an ordinary channel. No charged material crosses during the test. Initially all shared stock is in a fixed sector of total charge $E$. Write $\mathcal N$ for the possible A charges $n$ with a nonempty complementary B sector at $E-n$. Allow arbitrary multiplicities. Inaccessible or charged resources must be accounted for when declaring this set.

A test excitation has two alternatives $|A\rangle$ and $|B\rangle$, bearing charges $(h,0)$ and $(0,h)$ for a positive gap $h$. The question is to discriminate
\[
 |\psi_\pm\rangle=(|A\rangle\pm|B\rangle)/\sqrt2 .
\]
The excitation and stock are initially independent. Join $n$ and $n+h$ whenever both belong to $\mathcal N$. The finite graph is a disjoint union of paths. Let $D$ be the largest number of vertices in one path, including isolated vertices.

**Theorem A.** The greatest possible difference between yes probabilities for the two signs is
\[
 V_{\max}=\cos\frac{\pi}{D+1}.
 \tag{1}
\]
The upper bound allows every joint effect commuting with both local charges. It is attained by local charge-preserving operations followed by comparing two neutral bits, given suitable control within the degenerate subspaces. The success probability with equal priors is $(1+V_{\max})/2$.

**Proof.** Take a pure stock vector $\sum_n c_n|\xi_n\rangle$, with each $\xi_n$ a unit vector of charges $(n,E-n)$, $c_n\ge0$, $\sum_n c_n^2=1$. The two input density matrices differ only in the cross terms $|A\rangle\langle B|$ and its adjoint. Project this difference onto blocks of fixed total local charges including the test. The only off-diagonals remaining connect $|A\rangle|\xi_n\rangle$ to $|B\rangle|\xi_{n+h}\rangle$ with coefficient $c_nc_{n+h}$. Each pair gives a Hermitian two-dimensional block of eigenvalues $\pm c_nc_{n+h}$. Half the trace norm of the difference is $\sum_n c_nc_{n+h}$. A mixed stock obeys the same bound by convexity. A mixture of total charges cannot outperform the best occupied sector.

This sum is the quadratic form of half the adjacency matrix. On a path with $D$ vertices the orthonormal sine modes have eigenvalues $\cos(\ell\pi/(D+1))$ for $1\le\ell\le D$. On a longest path choose product charge vectors at each vertex and amplitudes
\[
 c_j=\sqrt{2/(D+1)}\sin((j+1)\pi/(D+1)),\qquad 0\le j<D.
\]
In each matched block both parties hold two orthogonal alternatives of the same local charge. Each compares them in the real sum and difference basis. The product of the two $\pm1$ outcomes has expectation $\pm\sum c_j c_{j+1}$, using unbiased output at unpaired endpoints. A comparison requires a transmitted outcome. Neither isolated party sees the sign. This proves (1). $\square$

**Calibration by a record.** Observed contrast $v>0$ implies $D\ge\lceil \pi/\arccos v-1\rceil$ with the finite-resource interpretation for $v<1$. With one chain and a pure stock, let $c$ be its nonnegative norm profile and $s_1$ the normalized first sine vector. For $D\ge2$,
\[
 1-|\langle s_1,c\rangle|^2\le
 \frac{\cos(\pi/(D+1))-v}{\cos(\pi/(D+1))-\cos(2\pi/(D+1))}.
\]
This follows by expanding in the other eigenvectors. It certifies a charge profile under the test assumptions. Microscopic realizations may differ. A strictly incommensurate set with no pair separated by $h$ gives zero visibility even at large dimension. A finite interrogation away from exact bare conservation is a different test and can have a broadened response.

## 3. Exact reuse with a joint return test

Take a reference of $d$ available charges $n=0,\ldots,d-1$ at A, with complementary charge $d-1-n$ at B, and choose units $h=1$. The user supplies $K\ge1$ probe excitations, each at A or B. A word $x\in\{0,1\}^K$ specifies the A occupations. Write $s=|x|$. Arbitrary superpositions and entanglement with a spectator are allowed. The target is an **isometry** on this whole input subspace. It must coherently write each party's local word into its own neutral memory, reset all probe charges to B, return the reference in the initial pure state, and return all work ancillas. The chosen reset destination matters. The overlap criterion compares the full joint output to this ideal vector, including the spectator and reference. Flags and rejected branches stay in the comparison. Start auxiliary charged apparatus in a fixed local sector, or include it in the stated stock. Controllers with a common known final state instead of their launch state are allowed if that state has the same local charge. The returned reference is not allowed to change charge by moving it into a hidden bank.

For a nonnegative unit vector $c\in\mathbb R^d$, put
\[
 C_s(c)=\sum_{n=0}^{d-1-s}c_n c_{n+s},\qquad C_0=1.
\]
Empty sums vanish. Write $T_s$ for the real $d\times d$ matrix with entries $1/2$ a distance $s>0$ above and below the diagonal, zero elsewhere.

**Theorem B.** The optimal worst-case absolute inner product with the target joint vector, for a closed isometric implementation preserving both local charges, is
\[
 \boxed{r_{d,K}=\max_{c\ge0,\,\|c\|=1}\min_{1\le s\le K} C_s(c)
 =\min_{\substack{q_s\ge0\\\sum q_s=1}}
       \lambda_{\max}\!\left(\sum_{s=1}^K q_s T_s\right).}
 \tag{2}
\]
The worst-case pure-state trace distance, with the half-norm convention, is $\sqrt{1-r_{d,K}^2}$. The same resource permits a sequential operation with this overlap guarantee at every prefix when unprocessed probes are left untouched. The test is on the memory before arbitrary additional adaptive commands are applied to the charged inputs.

**Upper bound.** Test a basis word of weight $s$. Its input norm in A's total sector $n+s$ is $c_n$. In the ideal target this sector has norm $c_{n+s}$. Conservation and Cauchy–Schwarz bound the overlap by $C_s$, for any degeneracies. Thus no processor can exceed the first expression. Equivalently one may demand return of a purified mixed reference with its purifying register neutral. This is stronger than testing the final marginal of a correlated reference.

**Attainment.** Put the stock in $\sum_n c_n|n,d-1-n\rangle$. On branch $x$ transfer occupation one at a time into the A ladder and out of the B ladder, resetting each probe to B and recording its former location with local neutral labels. Whenever $n+s\le d-1$ the reference has become $|n+s,d-1-n-s\rangle$. Overflow is written to orthogonal local flags and may leave the residual probes intact. Both parties know the same boundary condition from complementary charges and the local occupation. The individual maps are one-to-one on the populated basis since local labels record the input word and the flag records the first rejected step, if any. Extend to permutations within each local charge sector by completing bases. Accepted branches use matching phase conventions, here real coefficients. No postselection is used.

For $\sum_x |x\rangle |v_x\rangle$ with unnormalized spectator vectors the overlap is $\sum_x\|v_x\|^2 C_{|x|}$ by orthogonality of the target memories. This gives the minimum exactly. At any prefix the charge has only moved monotonically towards the upper end of the ladder, so the same proof applies. A neutral bit label of a physical alternative need not be a classical copy of a superposition. The joint map transfers the amplitudes to a new encoded basis.

**Dual.** Replace $cc^\top$ by any real density matrix $M$. Positivity gives $M_{ij}\le\sqrt{M_{ii}M_{jj}}$. Thus $c_i=\sqrt{M_{ii}}$ simultaneously matches or improves every tested displacement, and the relaxation is exact. The objective is the minimum over convex combinations of these displacements. The finite-dimensional bilinear minimax theorem interchanges the maximum over $M$ and the minimum over $q$, giving (2). A proposed profile and a mixture of shifts give independent lower and upper certificates.

**Sharp forms.** If $d=mK$ with integer $m\ge1$ then
\[
 r_{mK,K}=\cos\frac{\pi}{m+1}.
 \tag{3}
\]
Testing $s=K$ splits the profile into $K$ disjoint chains of length $m$, an upper bound by (1). Repeat each entry of an $m$-site optimal sine vector $K$ times with normalization $1/\sqrt K$. For $1\le s\le K$ the overlap is exactly $1-(s/K)[1-\cos(\pi/(m+1))]$, attaining the bound. More generally $r_{bd,bK}=r_{d,K}$ for every positive integer $b$. For the upper bound, lift an optimal dual mixture to displacements $bs$. In each residue class modulo $b$ its matrix is identical to the old one. For the lower bound repeat entries $b$ times. Intermediate displacements interpolate linearly between neighboring overlaps.

For $d\le K$ a worst-case word has zero overlap. For $d>K$, padding a shorter profile by zeros and testing displacement $K$ give
\[
 \cos\frac{\pi}{\lfloor d/K\rfloor+1}\le r_{d,K}\le
 \cos\frac{\pi}{\lceil d/K\rceil+1}.
\]
Consequently the optimal joint trace error is $(\pi+o(1))K/d$ as $K/d\to0$. A small error on each reduced output alone would not show this. For a reset with $j$ predetermined A occupations in the **batch** target, each displacement changes to $|s-j|$. The same sector proof and simultaneous batch translation replace $K$ by $\max(j,K-j)$ in (2). A sequential protocol with a different reset schedule would have to account for temporary boundary excursions.

**Why coherence does not create a perpetual bank.** For a basis word with $s=K$, perfect reset of all charges and perfect joint return would violate the first moment of A's charge. Equation (2) gives the exact approximate optimum under the specified joint test. A stock of growing spectral width can have a vanishing trace error while lending an extensive mean charge. It does not evade energy conservation.


## 4. Where the ladder can come from

Fix a cut at A during manufacture. Count the charge of every system on A's side. Begin sharp in $N_A$ with eigenvalue $n_0$, and let $G(t)$ be the complete generator including all preparation devices. Continuous time here can also describe a time-independent autonomous generator. Define the charge transfer budget
\[
 \mathcal J=\int_0^T \|i[G(t),N_A]\|_{\rm op}\,dt .
\]
Integrating the Heisenberg derivative bounds the rms deviation from $n_0$ of the final charge by $\mathcal J$, hence also its standard deviation. This remains true if local controllers or private reference systems change internally. Uncounted exchanges across the cut invalidate the premise.

For any reference profile $c$ on that cut, use the shift $S_s|n\rangle=|n+s\rangle$ on the auxiliary infinite ladder and extend $c$ by zeros. Then $[N,S_s]=sS_s$. Cauchy–Schwarz after subtracting both means gives
\[
 sC_s\le 2\Delta N\sqrt{1-C_s^2},\qquad
 \boxed{\mathcal J\ge\frac{K r}{2\sqrt{1-r^2}}}
 \tag{4}
\]
whenever an overlap $r$ in Theorem B is achieved. The shift is just a proof device, never a physical infinite battery. Apply (4) with $K=1$ and $r=v$ for a contrast $v$ on a unit-gap comparison, or multiply the right side by $h$ in physical energy units for gap $h$. For arbitrary real spectra, use the direct sum of extended ladders on residue classes modulo $h$. In a heralded preparation of probability $p$ with a neutral success flag, the lower bound on unconditional $\mathcal J$ acquires a factor $\sqrt p$ by the same second-moment inequality. Preparation conditioned on success must include the flag in the conserved description.

If all elementary terms on the cut change $N_A$ by at most one integer unit, the conjugation $G(\phi)=e^{i\phi N_A}G e^{-i\phi N_A}$ has only Fourier indices $0,\pm1$. Then $i[N_A,G]=(G(\pi/2)-G(-\pi/2))/2$. Both terms have the same scalar bounds so the norm is at most $\operatorname{diam}G/2$, or half the diameter of the part actually changing $N_A$. This relates the preparation time directly to the cross-cut spectral scale. A wire allowing arbitrary high charge transfers at a fixed price need not satisfy it.

### A tight one-way traffic count

In a different resource model allow $L$ one-way transmissions of charge-zero-or-one carriers from A to B. Every carrier crosses once, all residual apparatus is counted, and all intra-station operations preserve local charge. Starting with sharp local charges, the final local sectors lie in an interval of at most $L+1$ consecutive values. Therefore $r\le r_{L+1,K}$. The bound is achieved.

Begin with $L$ excitations at A, $L$ empty flying qubits, and none at B. In the source sector prepare
\[
 \sum_{n=0}^L c_n |n\rangle_A
   |\underbrace{11\cdots1}_{L-n}\underbrace{00\cdots0}_{n}\rangle_{\rm flying}.
\]
This can be done by real two-level rotations. At step $j$ the active branch has already sent $j$ excitations from the local reservoir into the first $j$ flying registers. Retain amplitude $c_{L-j}$ on the stop branch and pass the positive residual norm to the branch filling the next register. Condition on the preceding registers all being full, or use a moving two-state continuation flag with a reversible stop record. This stays within one bare energy eigenspace. Send each flying qubit along the allowed trajectory. At B the unary word serves directly as the ladder state or can be reversibly compressed by a charge-preserving permutation. Known relative phases of the wire can be absorbed into the reference convention. Uncontrolled relative phases reduce visibility. A coherent copy followed by dumping a which-charge tag into an uncontrolled bath would fail.

In this model the exact optimum for $L$ crossings is (2) with $d=L+1$. Even a neutral channel of arbitrarily high capacity, without charged transfer or previously shared asymmetry, gives no such spread. A coherent SWAP of two qubits across one actual cut can be made using the generator $\pi(I-\mathrm{SWAP})/(2\tau)$ for duration $\tau$, with integrated commutator norm $\pi/2$. This yields $\mathcal J=O(L)$ with timed transfers. The one-way count is a circuit statement. In a continuous autonomous implementation use (4) directly and count the complete controller, including branch backtracking, when evaluating the integrated current.

## 5. A much cheaper reference for a different task

A program that applies a phase to an **unchanged** charge allocation can require only an orientation convention. For a real projector $P$ commuting with the bare charge, the issue is choosing which sign of $i$ the controls implement. No supply of coherent excitations is intrinsically needed to change the coefficient of a degenerate label. A local phase imprint on an interacting system can still cost energy relative to the full generator. This section never assumes that it commutes with the operating Hamiltonian.

Use a neutral two-state register and the real signed permutation
\[
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 |s\rangle=(|0\rangle-is|1\rangle)/\sqrt2,\quad
 J|s\rangle=is|s\rangle,\qquad s=\pm1.
\]
A real blank $|0\rangle$ is the equal superposition of the two formal orientations. A real orthogonal map on two neutral registers implements
\[
 |s\rangle|0\rangle\mapsto |s\rangle|s\rangle .
\]
Indeed its actions on $|00\rangle,|10\rangle$ are $(|00\rangle-|11\rangle)/\sqrt2$ and $(|01\rangle+|10\rangle)/\sqrt2$. Complete these two real orthonormal columns. This copies a pair of orthogonal labels. It does not copy a general phase. Repeating at a source and physically sending registers yields the correlated state
\[
 |\mathcal O\rangle=\frac{|+\rangle^{\otimes M}+|-\rangle^{\otimes M}}{\sqrt2}.
\]
All preparation coefficients are real. There is no prior choice of one complex branch. With pure real amplitudes, sharing an exactly common orientation in this sense across a nontrivial cut requires at least one ebit. The two orientation sectors at each side are orthogonal, and complex conjugation of the full real vector exchanges them with equal weight. An arbitrary additional sector degeneracy can only increase the entanglement entropy. The displayed state reaches the bound. If mixed resources are permitted, a mixture of the two products is separable over complex spaces and has the same measurement performance below. The one-ebit claim is explicitly about pure real preparations.

The local operation
\[
 (I-P)\otimes I+P\otimes J^m
\]
produces the phase $e^{ism\pi P/2}$ on branch $s$ without changing its orientation. It is real and orthogonal. This preserves an exactly consistent convention through any finite number of such uses. As long as subsequent operations commute with each used $J$, all records that ignore the orientation registers are indistinguishable from a classical mixture over a *single shared* sign. Replacing it by an independent unknown sign at every site or time would generally destroy the inference.

Returning the pure state $|\mathcal O\rangle$ is a stronger demand. For branch outputs $|f_s\rangle$ the off-diagonal element between the two orientation strings is multiplied by $\langle f_-|f_+\rangle$. Branch populations and agreement survive perfectly. Uncomputing all correlated outputs restores the pure state, but keeping distinguishable records generally precludes that stronger return. Each neutral register has to be delivered before its first use. Marginals in disjoint laboratories remain nonsignaling until actual messages or material are transported.

### Only a quarter-turn is needed for interference

For the return experiment in *What Two Observers Owe*, §30, use a chosen path with each internal site $v_j$ different from launch $i$. After flight $j$, independently mark $v_j$ and $i$ by uniformly sampled fourth roots of unity with programmed angles $\theta_j,\eta_j$. Every other site is unmarked. For the actual positive orientation, multiply the resulting arrival change by
\[
 \exp\!\left[-i\sum_j(\theta_j-\eta_j)\right]
\]
and average over choices. At each marked site and step a probability cross term has exponent $-1$, $0$, or $1$. These are distinct modulo four. Orthogonality selects only the path through every $v_j$ paired with the history staying at $i$ until the last flight. The initial probability before that last flight is independent of the last mask and contributes zero. The selected coefficient is exactly equation (21) of the previous paper. The unknown negative orientation reverses all masks. The next section gives a way to separate the two using scalar records.

This replaces a continuously variable phase control by signed permutations on the neutral convention register. It trades the short deterministic list of angles of the earlier calculation for up to $16^{m-1}$ schedules for $m$ flights, or random sampling of a bounded complex estimator. A finite deterministic program can enumerate all choices using neutral reversible counters. The settings, communication and sampling themselves cost resources.


## 6. Calibrating the common sign and the gain

The following is a protocol for an **integrated scalar signal**, under explicit assumptions on timing and the energy meter. It also shows which calibration can be performed with population records alone.

Let $\rho_s$ be the state just before an uninterrupted last flight. The dependence on the common branch $s$ incorporates any earlier programmed masks. Let $H$ generate the flight. Set
\[
 D_s=\operatorname{Tr}P\big(e^{-itH}\rho_s e^{itH}-\rho_s\big).
\]
On a fresh run wait a uniform $u\in[0,t]$ into that flight, choose a fair programmed sign $\epsilon=\pm1$, and implement $e^{is\epsilon\pi P/2}$. Assume a meter with conditional mean $b\langle H\rangle+c$ on the post-intervention state. Its common gain $b>0$ is unknown. The offset may depend on the run type, time and orientation but must be independent of the random final sign given the state before the intervention. The meter can be destructive. Assume finite second moments and independent samples given the branch. Set $Y=t\epsilon$ times its reading. Then
\[
 \mathbb E[Y\mid s]=b\,s D_s.
\]
Indeed the difference of the two conjugations of $H$ is $2is[H,P]$, so the expectation integrates the derivative of the population, with the factor $1/2$ from the fair sign. A balanced deterministic choice over fresh identical inputs works as well.

Choose an auxiliary launch with no prior masks and an initially dark receiver. Let its ordinary arrival probability be $a>0$, verified by population counts. Perform the same signed experiment twice independently given the common orientation, obtaining $X,X'$ with $\mathbb E[X\mid s]=\mathbb E[X'\mid s]=bsa$. Use separate specimens for the measurements and the comparison. Grouping the products by orientation gives
\[
 c_*=\sqrt{\mathbb E[XX']}=ba,\quad
 b=\frac{c_*}{a},\quad
 \boxed{D_\pm=\frac{1}{b}
       \left(\frac{\mathbb E[XY]}{c_*}\ \pm\mathbb E[Y]\right)} .
 \tag{5}
\]
There is no need to measure $J$ itself. This equation uses the equal mixture over independent preparations of the common orientation. A long run with one convention may instead be calibrated by the sign of its anchor sample mean, choosing programs accordingly. To estimate ensemble moments by independent repetitions, manufacture fresh orientation registers per group of samples. A common unknown scale of all waiting times just enters the inferred gain. If the gain may have either sign, the sign ambiguity exchanges the two reconstructed schedules. If the anchor vanishes the calibration becomes singular. The data products need either genuinely separate meters or control of their conditional covariances.

**Timing uncertainty.** A uniform wait in a known unit is one option. If the wait instead has a known density $f$ on $[0,t]$, use the weight $\epsilon/f(u)$ wherever $f>0$. A positive lower bound on $f$ keeps the sample weights bounded. If the density itself or the sampling cut cannot be recorded, this correction has not been implemented. Averaging an arbitrary time-dependent current without specifying the sampling kernel would not justify (5).

### An alternate calibration without measuring total energy

Use a neutral anchor with real exchange drift $gX$ in the hardware basis, where the Pauli matrix $X$ flips the two states. Choose the convention $g>0$ relative to the readout axes. Launch $|0\rangle$, let it evolve for a duration $\tau$, apply a single programmed positive quarter-turn on $|1\rangle$, and measure in the real sum and difference basis. The mean of the $\pm1$ result $B$ is
\[
 \mathbb E[B\mid s,\tau]=s\sin(2g\tau).
\]
It suffices that the sampling schedule is independent of the branch with $h=\mathbb E\sin(2g\tau)>0$. A wait strictly inside the first interval $0<g\tau<\pi/2$ works. Two independent anchor trials given the same orientation determine $h=\sqrt{\mathbb E BB'}$. For any separately measured population statistic $Z$ with conditional means $z_\pm$,
\[
 z_\pm=\mathbb E Z\ \pm\frac{\mathbb E[BZ]}{h}.
 \tag{6}
\]
This lets population data substitute for the energy receipt where direct population readout is available. It also isolates the surviving convention. If the sign of the anchor response is not fixed, these data select the unordered pair, with the same exchange of labels for all schedules. A uniform sample over a whole recurrence would give $h=0$. The need for a first-pass or otherwise biased preparation is real. No autonomous age selection follows from (6) alone.

### An energy ratio with no clock reading

Here is a smaller closed comparator for two coupling energies. It requires that the two unknown interactions be available as the two edges of a common source, an input stronger than being given two unknown spectra. On three states of the same bare charge use
\[
 G=u|1\rangle\langle 0|+v|2\rangle\langle0|+\mathrm{h.c.}
\]
with input $|0\rangle$. Define $\Omega^2=|u|^2+|v|^2>0$. Conditional on being in the two-dimensional output space at any time of nonzero acceptance, the output ray is exactly
\[
 |b\rangle=(u|1\rangle+v|2\rangle)/\Omega.
\]
The full state is $\cos(\Omega t)|0\rangle-i\sin(\Omega t)|b\rangle$. Therefore the conditional counts give $|u/v|^2$ independently of any common sampling-time law with nonzero acceptance. Each isolated resonant edge has splitting $2|u|$ or $2|v|$. This reads their ratio while preserving the bare charge. A common scalar shift makes the generator positive if required.

A second comparison in the real sum and difference basis gives $2\operatorname{Re}(u^*v)/\Omega^2$. Relative to an orientation branch, inserting a quarter-turn on the second arm before the sum and difference comparison gives $-2s\operatorname{Im}(u^*v)/\Omega^2$. The branch can be calibrated by (6). One may attach identical finite chains to both output states, with a branch-specific record written by real orthogonal transitions. The Hamiltonian then preserves the subspace spanned by the source and copies of $|b\rangle$ at each equal depth. Conditioning on a reached depth still gives the same ratio. No postselection communication is automatic. Failed launches, returning amplitudes and the medium for the records all remain in the closed model. Unequal detunings or uncontrolled unequal load alter the result. A meter for the mean of an arbitrary interacting $H$ is not supplied by this three-state example.

## 7. Ordering interventions with a static generator

We can compile the real, charge-conserving gates used in the finite manufacture and comparison circuits into an autonomous conditional experiment. This construction is meant to separate a genuine trigger resource from an uncharged sequence of timed unitaries.

Let the program use real orthogonal gates $U_1,\ldots,U_M$, each acting on a permitted piece of equipment and commuting with $Q$. A clock head occupies one position on a finite program track. A step can move the head across one physical link **or** perform a gate at its present station. A travel step uses identity on the data. A carrier travelling with the head is part of its finite state. Depositing it uses a local SWAP at the destination, and returning for further material costs more travel steps. In a one-head sector set
\[
 G_{\rm prog}=\sum_{j=1}^M g_j
 \big(|j\rangle\langle j-1|\otimes U_j+|j-1\rangle\langle j|\otimes U_j^\top\big),
 \qquad
 g_j=g\frac{\sqrt{j(M+1-j)}}{M}.
\]
The matrix is real symmetric and conserves bare charge, including the transported payload. With $V_j=U_j\cdots U_1$, $V_0=I$, conjugation by $\sum_j|j\rangle\langle j|\otimes V_j$ carries an ordinary hopping chain into this Hamiltonian. The conjugation is a proof device. The implemented terms are individual hops. Starting at position zero, conditioning on position $j$ therefore gives exactly the prefix state $V_j|\psi\rangle$, independent of external time, whenever that position has nonzero weight. This remains true with a spectator and for any mixture of observation times. In particular the prepared sign, or any neutral verdict from the circuit, can be recorded at a terminal position. The conjugating operator does not need to be physically executed in advance.

The bare chain on the head positions is $\sum_{\ell=1}^M g X_\ell/M$ restricted to the symmetric spin sector in the number basis. Hence its full one-head spectral width is $2g$. The success probability at the terminal position is $\sin^{2M}(gt/M)$, unity at $T=\pi M/(2g)$. The selected initial head position has standard deviation $g/\sqrt M$ in $G_{\rm prog}$. No $G_{\rm prog}$-invariant initial clock state was supplied. The dimensionless spread times this traversal time is $\pi\sqrt M/2$. At $2T$ the full circuit returns up to phase and uncomputes its records. A persistent verdict requires separate storage or a time window. Adding identity steps beyond the decision makes the whole corresponding tail of positions valid. At time $t$ the position distribution is binomial with parameters $M$ and $\sin^2(gt/M)$, so tail probabilities and reset costs can be charged explicitly.

**Local implementation.** Encode the head in a line of physical registers with local vacuum plus internal payload states. A hopping term annihilates the head in one register and creates its successor in the neighboring register, acting as identity on all other stations. Unroll a route with repeated visits into distinct program states attached to the same stations. An edge changing station must be a permitted transport edge. Gates touching multiple local registers count toward the local hardware. In the full tensor product extension one can set a hop to zero unless exactly one member of its pair carries a head. The additive bound on spectral width is then $2\sum_j g_j=O(gM)$, and $2g$ describes only the selected sector. Repeated program visits do not entitle one to free parallel transport. Gates such as conditioned preparation of a unary ladder may use extra local scratch and depth. Include those in $M$. The construction has a finite program head per route and deliberately avoids a single nonlocal enable bit that simultaneously actuates distant sites.

On any specified graph of sites all message-bearing controllers, reference preparations and comparison outcomes in this implementation have support on existing single sites or edges. An operator at graph distance $k$ cannot acquire dependence on a newly written input below order $k$ in the evolution series. Indeed a commutator with the sum of allowed terms grows support by at most one step. A local change commutes with all terms in the expansion supported away from its site. This holds on previously entangled inputs as well. To preserve a quantitative speed bound in physical units, charge the head and payload hopping capacities against the same **summed** strength budget on each cut as the carrier. If only finitely many crossings fit, serialize them or lower the strengths. Requiring that $g$ obey this budget can lengthen $T$. Equal support alone would not rule out an arbitrarily fast control wire. If the hardware has no mobile register available, this implementation is conditional on providing one.

**Limit of the compiler.** The prefix identity is exact for the prescribed circuit with no unmodelled always-on terms. It also tolerates a spectator drift commuting with every gate, with the common drift included in the reference picture. During a real free flight a Hamiltonian failing to commute with the gate changes the clock dynamics. It cannot be silently added and replaced by an exact prescribed wait. Equations (5) and (6) then require a separately justified timing scheme or measured response kernel. A history circuit with $e^{-itH}$ inserted as a single formal gate would in general import the whole cross-site propagation in one hop. No such step has been used as a physical construction here.


## 8. Real autonomous interventions while the signal is moving

A separate finite approximation fills one of the timing gaps in §7. The real track construction works with a continuously running signal Hamiltonian under a quantified error. Compared with a cyclic Fourier clock it uses a different clock resource, a traversed track of real couplings. It spends a ready head and eventually runs backwards.

Consider independent predetermined private gate schedules at several laboratories. Each command $V_\nu$ is a real orthogonal gate at its own site. This includes the controlled quarter-turn of §5. The signal and all the registers obey an arbitrary fixed $H$, possibly complex, throughout the experiment. The intent is to approximate instantaneous private gates at prescribed times $0<a_\nu<T$. The bare charge symmetries of the components still hold if $H$ and the commanded gates preserve them. Assume private tracks commissioned in the common past. Denote the ordered pulse product through time $s$ by $P(s)$.

Give each laboratory a copy of the track of §7 with $M$ links and $g=\pi M/(2T)$, initially at zero. A command at target time $a$ sits at the crossing into head position
\[
 n(a)=\lfloor M p(a)\rfloor+1,\qquad
 p(s)=\sin^2(\pi s/(2T)).
\]
If thresholds coincide on one track, use the ordered product there. This is a single local gate and its implementation cost must be included. Alternatively choose $M$ sufficiently large to separate distinct times. At other steps use the identity. No program hop crosses between laboratories during flight. Call the sum of these real symmetric local generators $K_{\rm track}$. The true generator is $K_{\rm track}+H$.

**Theorem C.** At $T$ the final joint vector differs from the ideal pulsed output tensored with terminal heads, up to a common phase, by at most
\[
 \boxed{\varepsilon
 \le T\sqrt{\frac{\pi}{M}}
 \sum_\nu \frac{\|[H,V_\nu]\|_{\rm op}}
 {\sin\big(\frac{\pi}{2}\min(a_\nu/T,1-a_\nu/T)\big)} .}
 \tag{7}
\]
The bound is uniform on entangled inputs, including the orientation register and a spectator. It bounds the resulting error of any effect probability. If each command is confined to one site, its commutator depends only on terms incident there. The generator makes no new cross-laboratory interaction. Its private width per selected head is $\pi M/T$ and the initial spread of that head in its own generator is $\pi\sqrt{M}/(2T)$.

**Proof.** Use the trial evolution
\[
 |\Psi_*(s)\rangle=e^{-isK_{\rm track}}
  \bigl(|\mathbf0\rangle\otimes W(s)|\psi\rangle\bigr),\qquad
 iW'(s)=P(s)^\dagger H P(s)W(s),\quad W(0)=I .
\]
At the final time the history identity in §7 gives exactly the desired terminal state. At each earlier time, the amplitudes for positions $\mathbf j$ are the free product-clock amplitudes multiplying the realized prefix $P_{\mathbf j}$. The squared norm of the differential residual is at most
\[
 \mathbb E_{\mathbf j}
 \|P_{\mathbf j}^\dagger H P_{\mathbf j}-P(s)^\dagger HP(s)\|_{\rm op}^2 .
\]
To telescope between prefixes, adjust one site's realized prefix length to the target length by adding or deleting the last gate of that site, repeating as needed. Other sites commute with that gate. Each elementary difference has norm exactly $\|[H,V_\nu]\|_{\rm op}$. Minkowski's inequality bounds the rms residual by a sum of these norms times square roots of mistiming probabilities.

For a gate at $a$ that probability is bounded by $\exp[-2M(p(s)-p(a))^2]$ by the binomial tail inequality. The chosen rounding ensures that a premature crossing requires a proportion greater than $p(a)$ and a late one requires a proportion at most $p(a)$. Also
\[
 |p(s)-p(a)|=
 \left|\sin\frac{\pi(s+a)}{2T}\sin\frac{\pi(s-a)}{2T}\right|
 \ge \sin\!\left(\frac{\pi}{2}\min(a/T,1-a/T)\right)
                  \frac{|s-a|}{T}.
\]
Integrate the residual by Duhamel, extending each Gaussian integral to the full real line to obtain (7). $\square$

**Read before recurrence.** Include the copy of the desired outcome into a neutral memory as the last local gate and suppose $H$ commutes with the memory readout. At any $s\le T$ after the last gate, the trial probability differs from the intended one by at most the probability that some required final crossing has not happened yet. For example, if all commands end by $a_*<s$, add at most $m\exp[-2M(p(s)-p(a_*))^2]$ to (7), where $m$ is the number of tracks. Indeed position branches are orthogonal for a data-only measurement. Whenever all commands are complete the intended pointer probability is constant thereafter. Thus a window strictly after the commands and before reflection suffices. Later recurrence does not preserve this guarantee. There is no infinite-lived flag in this finite closed example.

For the population anchor of §6, launch the two-level system in zero. At a single threshold $a$ combine its controlled quarter-turn, sum-and-difference measurement transform, and coherent copy into an untouched neutral pointer. For $0<ga<\pi/2$ with $g$ now the anchor exchange frequency, the ideal orientation correlation has known positive sign. Joint probability errors vanish by (7) and the window bound. For example $ga=\pi/4$ requires an internal ratio of two frequencies, and gives unit ideal correlation. An open interval of ratios already gives a nonzero correlation. Calibration by (6) can use the apparatus's actual correlation if the two branch means are opposites and the anchor repetitions are independent given the orientation. Otherwise a bounded perturbation of the ideal data should be propagated through the estimator. No synchronization signal from an unknown launch at a remote observer is provided.

This construction uses fixed real matrix elements and private high-frequency hardware. It assumes the ability to realize real charge-preserving transformations on a degeneracy, including their signs. A universe lacking these couplings would need another construction. The time of commissioning and the costs of distributing the tracks, stock and programs are physical inputs. One may compare two motion experiments with the same cross-site coupling budget in the local control interaction frame. No universal metric follows from the existence of that frame.

## 9. Relation to earlier work and numerical checks

The superselection and reference-frame setting has a substantial literature. See Bartlett, Rudolph and Spekkens, Schuch, Verstraete and Cirac, and Paterek et al. for the relation between number shifts and allowed correlations. The sine-vector mechanism, energy shifts and the distinction between local and global return are familiar in work on catalytic coherence, asymmetry broadcasting and energy requirements for reversible operations.

The shared real orientation of §5 is related to real simulations of quantum systems. The program history uses the Feynman clock construction, as discussed in Caha, Landau and Nagaj, and the engineered transfer chain. The precise return task, calibration protocols and error estimates here are derived for the stated experiments without a priority claim.

The companion standards.py compares charge-dephased discrimination to (1), checks primal and dual values for several instances of (2), verifies the common orientation isometry, tests the affine-gain identity with noncommuting complex Hamiltonians, reconstructs a selected loop coefficient using only fourth roots, and solves the static programmed clock with coupling to an active signal. Finite numerical checks do not establish the general results.

