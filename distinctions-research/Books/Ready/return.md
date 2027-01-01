# When resetting a controller changes a reading

Technical supplement on the finite quantum experiment • Finite Systems • 29 December 2026

The reset experiment compares two orders of releasing a latch. The classical return in the afterword to *How an Observer Builds a Standard* has a first-order velocity difference proportional to the force on the latch. This supplement asks what survives in a finite quantum device.

Three operational requirements lead to different answers.

* Preserving a sharp reading at zero pulse on every possible input removes its first-order response to the order of return.
* Comparing particular diagnostic preparations allows a first-order response. Its zero baseline can conceal a serious disturbance on other inputs.
* An undisturbed baseline still permits a rare, conclusive event. It can demand order $Ns^2$ nats of accessible information over $N$ questions at pulse duration $s$, even though all of its probability differences are quadratic.

Everything below is finite-dimensional. Take $\hbar=1$ and natural logarithms. All unadorned norms of operators denote the largest singular value. The signal and latch are in one allowed laboratory. If implementing the generator requires wider support, its physical realization must be charged separately.

## 1. A test of the return itself

A common prewrite is an isometry $J:\mathcal H\to\mathcal K$. It may include blank registers, encoding and a purification of fixed side information. A brief common pulse is $U_s=\exp(-isG)$ with $G=G^\dagger$. After that, order $i=0,1$ selects a fixed quantum channel $\mathcal D_i$ back to the live register. It includes all swaps, feedback operations and repairs. The two orders must start with the same encoded input. In particular, alternatives already distinguished by orthogonal labels at the pulse cannot be treated as the same encoding without factoring those labels into the later controls.

For a final yes effect $B$, put $A_i=\mathcal D_i^*(B)$. Thus $0\le A_i\le I$. Let
\[
 P_c=JJ^\dagger,\quad M=J^\dagger U_sJ,\quad
 R=(I-P_c)U_sJ,\quad g=\|(I-P_c)GJ\|.
\]
Here $P_c$ projects onto all possible encoded inputs. No error-correcting code is required.

**Theorem 1.** Suppose $J^\dagger A_0J=J^\dagger A_1J=P$, where $P^2=P=P^\dagger$. On an input $\rho$, the absolute difference of the two yes probabilities is at most
\[
 \ell_\rho=\operatorname{tr}(R\rho R^\dagger)
 \ \le\ \|R\|^2\ \le\ s^2g^2 .
\]

**Proof.** On $J\operatorname{ran}P$, the expectation of $I-A_i$ is zero, so positivity forces it to annihilate these vectors. On $J\ker P$ the same applies to $A_i$. Thus $A_iJ=JP$, including the action outside the encoded inputs. In particular
\[
 J^\dagger U_s^\dagger (A_0-A_1)U_sJ
       =R^\dagger(A_0-A_1)R.
\]
Since $-I\le A_0-A_1\le I$ this gives the first two inequalities. To bound the last, compare $G$ to its block diagonal part for $P_c$. The latter preserves the encoded inputs. Duhamel's formula on those inputs bounds the norm of the difference of the propagators by $|s|g$. ∎

The baseline requirement refers to the sharp *logical* answer. The physical detectors need not be projective. Calibration on all definite yes and definite no inputs already suffices. For one fixed input with deterministic baseline one may use the same theorem on its one-dimensional span, with the corresponding leakage norm. If the common baseline is an interior probability, a linear difference is possible.

### Approximate calibration

Suppose $\|J^\dagger A_iJ-P\|\le\epsilon$ for both $i$. Set $E_i=J^\dagger A_iJ-P$. The inequality $A_i^2\le A_i$ gives
\[
 (A_iJ-JP)^\dagger(A_iJ-JP)
 \ \le\ (I-P)E_i(I-P)-PE_iP\ \le\epsilon I.
\]
Expanding $U_sJ=JM+R$ now bounds the absolute difference by
\[
 2\epsilon+4\sqrt{\epsilon}\|R\|+\|R\|^2 .
\]
For the difference after subtracting its exact zero-pulse value the first term can be replaced by $4\epsilon\|M-I\|\le4\epsilon|s|\|G\|$. If both returns have exactly the same initial effect the first term disappears. Uniformly bounded generators and calibration error tending to zero therefore exclude a nonvanishing linear coefficient in this subtracted difference.

The square root is sharp. On an input space spanned by $|0\rangle,|1\rangle$ add one extra direction $|e\rangle$. Use the two effects
\[
 |1\rangle\langle1|+|v_\pm\rangle\langle v_\pm|,
 \qquad v_\pm=\sqrt\epsilon\,|0\rangle\pm\sqrt{1-\epsilon}\,|e\rangle .
\]
Both induce the same initial effect within $\epsilon$ of $|1\rangle\langle1|$. A pulse giving $\cos s|0\rangle+\sin s|e\rangle$ produces a difference of $4\sqrt{\epsilon(1-\epsilon)}\cos s\sin s$.

### Limits of the obstruction

Changing the prewrite or the generator with the order, letting the return change with $s$, or taking a singular semiclassical limit can evade this conclusion. A sequence of pulse generators of growing norm needs its own uniform estimates. Equality on a chosen family of states generally does not establish a sharp logical effect on their span. In particular, a smooth classical coordinate readout or a broad quantum pointer need not fulfill Theorem 1. The theorem identifies one additional obligation involved in transferring the classical reset argument to quantum memories.

## 2. What can be recycled exactly?

When both returns recover the entire input at $s=0$, a stronger decomposition holds. For any operator $\rho$ on the input space,
\[
 \Phi_i(\rho)=\mathcal D_i(U_sJ\rho J^\dagger U_s^\dagger)
      =M\rho M^\dagger+\mathcal D_i(R\rho R^\dagger).
 \tag{1}
\]
Indeed the preceding reduction applies to every final projection, and projections linearly span the output matrices. This extends to entangled spectators by linearity. Consequently half the diamond distance of the channels is at most $\|R\|^2$. For example, on any input including an inert reference, the two positive residual terms have equal trace at most $\|R\|^2$, and the common term cancels.

**Corollary 2.** Suppose in addition that each induced live channel at $s$ is unitary. If $M\ne0$, these unitary channels coincide. This holds in particular for sufficiently small pulses.

To see this, the operation $M(\cdot)M^\dagger$ is a common completely positive summand of both channels. On half of a maximally entangled input, a nonzero positive summand of a rank-one state must have the same support as that state. Both output states therefore coincide. Expanding that input in a matrix basis proves equality of the two channels. Equivalently, a fully unitary operation on every possible logical input can leave no information about that input behind in a separate apparatus.

This argument rules out one appealing recycling strategy. With a common weak pulse, one cannot hide two different exact logical unitaries in the order of return while recovering the whole live register at zero pulse. It leaves open the use of a smaller protected algebra, a changed encoding, or a spent part.

### How much evidence leaves the apparatus?

Choose a classical order bit $B$ with probabilities $p,1-p$ independently of the input. For a fixed input, the part of (1) of weight $1-\ell_\rho$ is common to both alternatives. Append a flag saying which summand contributed, thereby granting the receiver extra information. The flag is independent of $B$. Conditioned on the common part there is no evidence. On the residual part the information cannot exceed the order entropy. Thus for the live output $Y$, with any inert input reference included,
\[
 I(B:Y)\le\ell_\rho h(p),\qquad
 h(p)=-p\log p-(1-p)\log(1-p).
 \tag{2}
\]
This is an upper bound on information in the returned system. The order selector itself may still retain a complete copy of the bit. A decoder with direct access to that selector must include it in its own budget.

## 3. An exact apparatus attaining the bound

Take native Hermitian generators $F_1,\ldots,F_k$ on a live input, a private latch with states $0,\ldots,k$, and a private three-level pointer with blank $0$. The common interaction is
\[
 G=\sum_{a=1}^k F_a\otimes
       (|a\rangle\langle0|+|0\rangle\langle a|),\qquad
 K=\sum_a F_a^2 .
 \tag{3}
\]
It acts trivially on the pointer. Two fixed return operations each act only if the latch is outside zero. The first exchanges pointer labels $0,1$ and the second exchanges $0,2$. In one order an excited latch writes $1$, and in the other it writes $2$. Use the live system and pointer together as the logical register, with the latch initialized in zero. At zero pulse, both returns preserve that entire register on all inputs.

Even powers of $G$ applied in the zero sector act there by powers of $K$, so the compressed amplitude is $\cos(s\sqrt K)$. With a blank pointer the output is an exact erasure channel on the order bit. With probability $1-\ell_\rho$ it reports a blank, and otherwise it identifies the order without error. Here
\[
 \ell_\rho=\operatorname{tr}\rho\,\sin^2(s\sqrt K),\qquad
 \frac{4}{\pi^2}s^2\operatorname{tr}(\rho K)
 \le\ell_\rho\le s^2\operatorname{tr}(\rho K)
 \quad (|s|\|\sqrt K\|\le\pi/2).
 \tag{4}
\]
Thus (2) and the first bound in Theorem 1 are attained. The generators need not commute. For nonzero $s$ in the displayed band the signal vanishes precisely when the occupied support belongs to $\bigcap_a\ker F_a$. Outside that band a single pulse can return to zero at other eigenvalues.

A general native pulse has initial leakage operator $(I-P_c)GJ$ even if it lacks the special form (3). The two pointer permutations can still measure its leakage probability if the laboratory has access to the relevant sector. The leading positive operator is then $J^\dagger G(I-P_c)GJ$. Identifying its kernel with gravitational constraints requires an actual relation between the native coupling and the proposed geometry. Merely installing the desired equations as the $F_a$ would already have put them into the instrument.

Both permutations can be implemented reversibly on the local apparatus. Leaving the latch and pointer unobserved retains their joint quantum state. Running the operations backward with the actual order and the inverse pulse can restore the initial blanks. If a classical flag survives elsewhere, it and any correlations that prevent this simple inverse from restoring the full input must be accounted for. Timing, access to the order, inverse control, and replenishment are separate resources.

## 4. Which delayed questions impose a quadratic cost?

Take an actual classical history $H=(B_1,\ldots,B_N)$ and a cut system $W$ through which the answers must pass. For a positive-probability prefix $h$ of length $j-1$, let $p_h$ be the conditional probability of one order. Assume the pulse input, conditional on $h$, is independent of the next order. A different decoder on $W$ may be used for every $h,j$. The decoder receives $h$ if needed. It must produce the respective conditional order evidence of §3. There need be no joint measurement of different answers. The chain rule and data processing give
\[
 \log\dim W\ge I(H:W)
 \ge\sum_j\mathbb E_{|h|=j-1}\ell_h\,h_2(p_h),
 \tag{5}
\]
where $h_2$ is the binary entropy in nats and $\ell_h$ is the conditional excitation probability. The dimension bound applies to the total accessible quantum system, including side information. The bound for a crossing message in the presence of prior entanglement follows by conditioning as in §29F of *How an Observer Builds a Standard*.

Equation (4) now controls the weighted average of $\operatorname{tr}(\rho_h K_h)$. With probabilities bounded away from zero and one, a common cut budget $o(Ns^2)$ forces this average to vanish on the tested family. A pointwise conclusion requires further occupancy or support hypotheses. The comparison assumes the same conditional statistics will remain answerable after the cut. No bulk equation follows from simply having a local flag that went out of service.

### Robustness to spurious flags

Suppose both conditional output distributions are within total variation $\eta$ of the ideal erasure laws, for a particular prefix of contrast $\ell>0$. Let $t$ be the probability of a nonblank and $r$ the probability of the first order given a nonblank. Then
\[
 t\ge\ell-\eta,\qquad |r-p|\le\frac{2p(1-p)\eta}{\ell-\eta}.
\]
Indeed each conditional nonblank probability lies within $\eta$ of $\ell$. Guessing the order by a nonblank gives error at most $\eta/(\ell-\eta)$ conditioned on a nonblank. For $0\le\eta<\ell/3$, dropping the information carried by occurrence of a nonblank gives
\[
 I(B:\text{answer})
 \ge (\ell-\eta)\left[
 \min_{|x-p|\le 2p(1-p)\eta/(\ell-\eta),\ 0\le x\le1} h_2(x)
 -h_2\big(\eta/(\ell-\eta)\big)\right]_+ .
\]
To justify the entropy subtraction, given the reported nonblank its correctness bit determines the true bit, and conditioning cannot increase the entropy of that error bit. The bracket stays positive uniformly for balanced probabilities and sufficiently small relative error. An absolute false-alarm floor can change the scaling. For example, a binary yes probability $b$ in one order and $b+\ell$ in the other, with fixed $0<b<1$, gives information $p(1-p)\ell^2/[2b(1-b)]+O(\ell^3)$ by Taylor expansion. For a quadratic $\ell$, that is fourth order.

### A near-optimal compressed record

For independent fair order bits suppose every delayed query must reproduce its erasure law conditional on the bit string. Let $\ell=m/N$. One can retain a uniformly chosen cyclic block of $m$ bits and its starting index. The block choice is independent of the order word. A question about an index inside the block returns its bit. A question outside it returns a blank. Every index is selected with probability $m/N$, even given the entire order word. This uses $m+\lceil\log_2 N\rceil$ bits compared with the lower bound $m$ from (5) in bits. The protocol counts memory at the cut. Generating the uniform index, collecting the bits, and retiring the unselected input records can cost more. No independence across answers is promised.

A different contract asks for the actual realized flags, with each trial's independent excitation randomness fixed in the history. Exact answers for all indices require mutually orthogonal encodings for distinct flag strings. Two different strings disagree somewhere and a query there distinguishes them perfectly. For fair independent orders and independent erasures with $0<\ell<1$, all $3^N$ strings occur with positive probability. The record entropy is $N[h_2(\ell)+\ell\log 2]$, whereas exact fixed-size storage needs at least $N\log 3$ nats. This separates persistence of the original flag from reproduction of one query's conditional statistics.

## 5. A minimal latch with a linear signal

Here is a different experiment that recovers a linear response by relaxing just the calibration requirement. Let $P$ and $Q=I-P$ be nontrivial orthogonal projectors on the live system. Start a latch qubit in $|0\rangle$ and a reserve in $|+\rangle$, the positive eigenstate of $X$. Write with
\[
 W=Q\otimes I+P\otimes X.
\]
The pulse applies $V=\exp(-isF)$ on latch value one and identity otherwise. The two return operations are swapping the latch with the reserve and applying $W^\dagger=W$. Dropping both private qubits for the live verdict gives
\[
 \begin{aligned}
 E(\rho)&=Q\rho Q+VP\rho PV^\dagger,\\
 L(\rho)&=(Q+PVP)\rho(Q+PVP)^\dagger
                   +QVP\rho PV^\dagger Q .
 \end{aligned}
 \tag{6}
\]
In the early swap the inverse write sees $|+\rangle$ and acts trivially. In the late swap the two terms of $L$ correspond to the latch values after unwriting. At $s=0$, $E$ dephases the two sectors while $L$ is identity. Counting raw distinguishability could therefore wrongly assign the effect of writing to the unknown force, even at $F=0$.

### Two zero-baseline diagnostic tests

**Population launch.** Prepare a unit vector $\psi$ in $P$. The state in the early order is $V\psi$, and in the late order it is pinched by the two projectors. Their trace distance is
\[
 d_1=\|PV\psi\|\,\|QV\psi\|
      =|s|\|QF\psi\|+O(s^2\|F\|^2).
\]
Only the off-diagonal blocks differ. Their two nonzero singular values, when present, are both this product. The optimal effect compares the two components coherently. It is available only if such a comparison can actually be performed.

**Signed quadrature.** Choose a unit vector $\phi$ in $Q$. For an independent sign $r=\pm1$ of equal probabilities prepare $(\psi+r\phi)/\sqrt2$. Use the binary effect $(I+rY)/2$ with
\[
 Y=i(|\phi\rangle\langle\psi|-|\psi\rangle\langle\phi|).
\]
Averaging over the preparation sign removes every sign-independent component of the expectation of $rY$. The early channel is independent of $r$. In the late channel the surviving off-diagonal term has matrix element $r\langle\psi,V\psi\rangle/2$ between $\psi$ and $\phi$. Consequently the absolute difference of yes probabilities is
\[
 d_2=\tfrac12|\operatorname{Im}\langle\psi,V\psi\rangle|
      =\tfrac12|s|\,|\langle\psi,F\psi\rangle|
                   +O(|s|^3\|F\|^3).
\]
Both contrasts vanish at zero duration on the stipulated trials. The sharp quadrature reading is not preserved by $E$ at zero duration for arbitrary inputs, precisely as Theorem 1 demands. For a rank-one active sector this experiment can use a fixed known pair, but the general optimum may need many launch and read settings. The phase convention, sign preparation, sign retention until readout, and independent reserve are physical resources.

**Theorem 3.** Permit either complementary sector to be active, with the same generator $F$. The optimal first-order slope over the two test families and these two choices is
\[
 H=\max\{\|PFP\|/2,\|QFQ\|/2,\|PFQ\|\},\qquad
 \frac{\|F\|}{3}\le H\le\|F\| .
\]
The upper bound follows by compression. The lower bound follows by decomposing $F$ into its block diagonal and off-diagonal parts with norms bounded by $2H$ and $H$. For one-dimensional sectors the matrices $\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ and $X$ attain the two ends. Thus zero slope on both active choices implies $F=0$. With only $P$ active every $F$ supported on $Q$ is invisible. No assumption that occupied inputs span all these tests follows from bare persistence.

A further control shows why a tag cannot be ignored. With an accessible record of which order fired, apply the inverse operations in the reverse of the realized order, including the inverse pulse. The input and private readiness then return exactly if no surviving external copy has intervened. For a fixed finite machine the rejected alternative histories cannot simply be declared to supply an inexhaustible independent source. The price of fresh order, the price of its possible later interrogation, and the price of undoing an actual history are different questions.

## 6. Put the order inside a finite machine

A local list of available unitary operations can be executed without external switching. Use the finite transfer construction from the controller supplement of *How an Observer Builds a Standard*. For $L$ operations $U_1,\ldots,U_L$, introduce a private register with basis $|0\rangle,\ldots,|L\rangle$. At each stage choose a block diagonal operation indexed by a stored order label. Include that label in the working space of the $U_j$. For fixed $\omega>0$ use the generator
\[
 H_{\rm run}=\omega\sum_{j=0}^{L-1}
 \sqrt{(j+1)(L-j)}
 \left(|j+1\rangle\langle j|\otimes U_{j+1}
       +|j\rangle\langle j+1|\otimes U_{j+1}^\dagger\right).
\]
Conjugate away the partial products by a basis change controlled by $j$. This leaves the restriction of $\omega\sum_{r=1}^L X_r$ to the permutation-symmetric space of $L$ two-level systems. Its normalized weight states have the given adjacent matrix elements by counting the terms that increase the weight. At time $\pi/(2\omega)$ every two-level factor flips with phase $-i$. Undoing the basis change gives the exact evolution
\[
 |0\rangle|\psi\rangle\ \longmapsto (-i)^L |L\rangle\,U_L\cdots U_1|\psi\rangle .
\]
The same fixed generator reverses the operation on a second traverse, up to a constant phase. A static order label must persist for this inverse. For §3 take $L=3$, with the common pulse followed by the two conditional permutations in either order. The order bit may be part of a finite prepared stock. Treating its alternatives as a classical history requires a corresponding ensemble or actual records.

This construction costs a ready initial register, spectral width $2L\omega$, and the indicated local gate-dependent hopping amplitudes. It needs no new intersite edge. Availability of $U_1=\exp(-isG)$ as a private hopping matrix is an additional hardware assumption. The construction does not by itself compile a black-box always-running field into that matrix. The final register provides an internal completion label. Copying the answer before the reverse traverse, keeping it and preparing the next stock are further tasks.

## 7. Verification and interpretation

The companion script `return.py` checks the sharp-reading reduction, the approximate square-root example, (6) by evolving both private qubits, the two slope constants, (3) with noncommuting generators on a shared kernel, every length-eight word in the cyclic storage scheme, and the autonomous three-stage transfer on both order sectors. The spectral calculations are finite and numerical. The results in the text follow from the proofs above.

For the gravity comparison the most useful distinction is the following. A genuine sharp logical reading which survives either return on every input cannot simply inherit the classical first-order velocity difference. Its rare, calibrated failures can nevertheless cost the same amount of information at leading order as an ordinary linear perturbation of a noisy record. The geometric question is whether the *available* pulse leakage or the actual diagnostic settings separate the physical constraints, and whether the observer has to keep those answers available at one common causal cut.
