# Two recoiling receipts

Gravity XXXI • A conditional rigidity test using occupied emitters and absorbers • 2 January 2027

**Question.** Can the next encounter use a change of internal energy even when the two systems that made the record are no longer available? The nuisance here is independent motion of the senders and receivers. We do not demand that a moved encounter look the same as the original one. In fact the two individual readings change with motion.

**Answer.** In the class below, recovering an arbitrary small release from *just two new rest gaps* forces relativistic dispersion up to additive energy offsets. This includes the dispersion of the exchanged signal near zero momentum. The test uses actual energy and momentum recoil at both ends. It supplies neither a Lorentz transformation nor a time-dilation law. It does require a specific form of service, a rich set of moving preparations and a restriction on surviving evidence. A qubit surviving a sequence of encounters is a substantially weaker requirement.

## 1. The service and its prices

Two independently occupied senders of one species have the same starting rest energy x and momentum p. Each releases the same positive internal gap δ. These can be correlated classical preparations. There is no cloning of a quantum state. They emit in opposite momentum directions. Two occupied receivers of another or the same species have starting rest energy y and common momentum q, independent of p. Absorption leaves them with new rest energies $y+\eta_+$ and $y+\eta_-$. The recipients continue to carry the momenta acquired in the encounter.

Work on a line of momenta in a common homogeneous chart. The signs label momenta along this line. We specify an allowed input and output kinematics, without building a deterministic emitter or routing device. For instance the two approaching energy transfers can use separate paths. Only overlapping, independently adjustable preparations are needed, with p and q each ranging over an open interval around zero at fixed δ, x and y.

- Energy and momentum add for freely separated systems. The signal has positive energy $\epsilon(k)$ at momentum $j k$, $k>0,\ j=\pm1$. It is reciprocal on this line, smooth from the right through zero, with $\epsilon(0)=0,\ \epsilon'(0)=c>0$. Its dispersion need not be linear. Different lines may start with different c.
- Write $E(x,p)$ and $F(y,q)$ for the free bodies, with rest energies as their own labels. Thus $E(x,0)=x,\ E_p(x,0)=0$, and likewise for F. Work locally with $E_x,F_y>0$, positive momentum Hessians and sub-signal group velocities, automatic near a regular rest point. Take the data $C^4$, with continuous working energy intervals, including downstream shifts. No spatial isotropy or parity of the massive bodies is needed.
- At each test, x and y are fixed calibrations known to the continuation. Repeat across intervals of x and y, so their derivatives can be tested. The decoder may depend on x and y. No determination of an unknown initial calibration from the two numbers is claimed.
- The only available records of this transfer are the two increments $\eta_\pm$, or invertible readings thereof. In particular, momentum, travel time, recoil shifts of the surrounding medium, correlations, the sending systems and any later physical response to them are excluded **as extra evidence about this transfer** or must be counted in the information allowance in §2. We do not assume that recoil can be deleted. The service restriction is on what the continuation can use. The later task can be just deciding whether δ exceeds an independently variable binding threshold, with the threshold supplied only by that later occupied encounter.

There is one free-signal leg per direction. Transition amplitudes must make the specified branches available throughout the tested range. An angular label, work-dependent support recoil or propagation shift not included in the conservation equations would change the problem. We consider sharp kinematic readings, as in a classical idealization or a spectrally resolved transition. Neither finite-duration spectroscopy nor a finite-dimensional apparatus measuring exact real numbers is supplied here.

Energy conservation for each direction j gives
$$
\begin{aligned}
 E(x,p)&=\epsilon(k_j)+E(x-\delta,p-j k_j),\\
 F(y,q)+\epsilon(k_j)&=F(y+\eta_j,q+j k_j).
\end{aligned}                                                    \tag{1}
$$
These equations define unique small positive $k_j,\eta_j$ for all sufficiently small δ by the implicit function theorem. At zero gap the relevant derivatives are $c-jE_p>0$ and $F_y>0$.

We ask for recovery for every sufficiently small release, without having put a frequency ratio, geometric mean, clock reading, velocity transformation, force or common inertial coefficient into the problem. The two *output gaps* are the observables, and the decoder can be arbitrary.

## 2. Why even a deferred bit tests rank

For each fixed x,y, write $R(\delta,p,q)=(\eta_+,\eta_-)$. If an exact decoder of δ from R exists, then
$$
 \det\partial_{p,q}R=0                                                  \tag{2}
$$
throughout the tested open set. Indeed a nonzero determinant solves $R(\delta,p(\delta),q(\delta))=R_0$ over a nonempty interval of distinct releases. A threshold strictly between any two of them has two incompatible answers on the identical record. This argument makes no continuity assumption about the decoder.

**Information form.** Even if additional evidence is allowed, any rank failure gives a fixed interval of width L with identical two readings. For margin $a>0$ select $2^r$ equiprobable values, separated by at least $3a$, with $r=\lfloor\log_2(1+L/(3a))\rfloor$. If a later comparison must succeed with error at most $e<1/2$ for every such input and every threshold outside the margin, then the accessible side evidence B must obey
$$
 \log_2\dim B\ \ge\ I(Z:B)\ \ge\ [1-h_2(e)]r .                            \tag{3}
$$
Here Z is the ordered binary index, B may be a quantum state and $h_2$ is binary entropy. To see this, condition on a prefix of Z. A single test at the midpoint between its two half blocks predicts the next bit with error at most e. The minimum separation makes its margin valid. Data processing and the binary entropy bound on the prediction error give at least $1-h_2(e)$ bits of conditional mutual information per bit. The chain rule sums these bounds on the original classical-quantum ensemble. No sequence of nondestructive measurements is needed. The upper bound follows from the entropy of the average state. Count joint side information, including any retained references used in the decision. For classical B use the same argument with log cardinality.

Thus bounded side storage, or even $o(\log(1/a))$ extra bits as margins shrink, forces (2). For m independently ambiguous releases still simultaneously owed, with independent choices from those intervals and identical two-gap records on every such choice, the same proof uses the concatenated index and gives m times the bound. One cannot multiply by m if a past answer can be settled before the next ambiguity, if the choices are correlated, or if the alternatives cannot actually occur. Exact decoding suffices for everything that follows. The two analog readings are potential information resources and are explicitly retained.


## 3. The first coefficient fixes the rate of change with binding

Normalize the momentum coordinate by $P=cp,\ Q=cq,\ l=ck$. From here to §7, E and F denote the energies as functions of the normalized variables, and $e(l)=\epsilon(l/c)=l+\kappa l^2+O(l^3)$. Let $v=E_P,\ w=F_Q,\ A=E_x,\ B=F_y$. Write
$$
 \alpha=\operatorname{atanh}v,\qquad \beta=\operatorname{atanh}w .
$$
These are convenient coordinates on two intervals, not assumed relative velocities. Both are valid by strict convexity.

To first order (1) gives
$$
 l_j=\delta\frac{A}{1-jv}+O(\delta^2),\qquad
 \eta_j=\delta\frac{A}{1-jv}\frac{1-jw}{B}+O(\delta^2).
$$
Use $U=(\log\eta_++\log\eta_-)/2,\ W=(\log\eta_+-\log\eta_-)/2$. Both the transformation of the readings and that of momenta preserve the zero-rank-determinant test. The expansions, also valid after one velocity derivative, are
$$
 U=\log\delta+\log(A\cosh\alpha)-\log(B\cosh\beta)+O(\delta),
 \quad W=\alpha-\beta+O(\delta).
$$
The constant coefficient of (2) says that the derivatives of $\log(A\cosh\alpha)$ and $\log(B\cosh\beta)$ are a common constant for independent arguments. At rest $E_{xP}(x,0)=F_{yQ}(y,0)=0$ because rest is stationary for every label. That constant is zero. Since $A=B=1$ at rest, throughout the tested set
$$
 E_x=\sqrt{1-E_P^2},\qquad F_y=\sqrt{1-F_Q^2}.                            \tag{4}
$$
This result resembles a clock rate. It came from possible ambiguity of two energy receipts.

A first-order test alone is insufficient. In these units the Legendre dual $L(x,v)=Pv-E$ only obeys $L_x=-\sqrt{1-v^2}$ at fixed velocity. For instance
$$
 L=-x\sqrt{1-v^2}+\lambda v^2/2,\quad
 P=x\sinh\alpha+\lambda\tanh\alpha,\quad
 E=x\cosh\alpha+\lambda\tanh^2\alpha/2
$$
passes (4), for fixed $\lambda>0$. Its momentum derivative with respect to v at rest is $x+\lambda$, and the full dispersion differs even from a simple shift of energy origin. This is the freedom identified in Return Home XXVII.

## 4. Finite recoil eliminates the free function, even for an initially nonlinear signal

Define
$$
 s=\sqrt{1-v^2},\qquad b(\alpha)=\frac{E_{PP}}{2s^3},\qquad
 d(\beta)=\frac{F_{QQ}}{2(1-w^2)^{3/2}} .
$$
Suppress the fixed rest labels. Differentiating (4) gives
$E_{xP}=-vE_{PP}/s,\ E_{xx}=v^2 E_{PP}/s^2$.
With $r_j=e^{j\alpha}=s/(1-jv)$, the quadratic Taylor form of E in direction $(1,jr_j)$ therefore equals
$$
 E_{xx}+2jr_j E_{xP}+r_j^2 E_{PP}
    =E_{PP}(jr_j-v/s)^2=E_{PP}/s^2.
$$
The corresponding identities hold for F. Emission and absorption give the following two expansions for the **same** l, with opposite signs for the body's recoil contribution and the same sign for the nonlinear signal correction,
$$
\begin{aligned}
 l_j&=\delta e^{j\alpha}\left[1-\delta\{b(\alpha)+\kappa e^{2j\alpha}\cosh\alpha\}\right]+O(\delta^3),\\
 l_j&=\eta_j e^{j\beta}\left[1+\eta_j\{d(\beta)-\kappa e^{2j\beta}\cosh\beta\}\right]+O(\eta_j^3).
\end{aligned}
$$
In particular dropping absorption recoil would change the test. Put $t=\alpha-\beta$. Elimination yields
$$
 U=\log\delta-\delta Z+O(\delta^2),\qquad W=t+O(\delta),
$$
$$
 Z=b(\alpha)+d(\beta)\cosh t+
 \kappa\big[\cosh(2\alpha)\cosh\alpha-\cosh(\alpha+\beta)\cosh\beta\big].
$$
The first-order coefficient in the determinant is $Z_\alpha+Z_\beta=0$. Put $a_0=b'(0)=-d'(0)$ and evaluate in succession at $(t,0),(0,t),(t,t)$. We get
$$
\begin{aligned}
 b'(t)&=a_0\cosh t-\kappa(6\cosh^2t-3)\sinh t,\\
 d'(t)&=-a_0/\cosh t+3\kappa\sinh t,\\
 0&=b'(t)+d'(t)=a_0(\cosh t-1/\cosh t)-6\kappa\sinh^3t.
\end{aligned}
$$
The even and odd terms force $a_0=\kappa=0$. The first two identities then make b and d constant on their respective intervals. In the Legendre example above, $b=1/[2(x+\lambda\,\mathrm{sech}^3\alpha)]$, which varies for nonzero λ. Two rest gaps fail to determine the release.

At fixed x, $\partial_P[v/\sqrt{1-v^2}]=2b=1/M(x)>0$. Integration from rest gives
$$
 E(x,P)=x+\sqrt{M(x)^2+P^2}-M(x).
$$
Substituting this equality into (4) at any nonzero P gives $M'(x)=1$. Thus
$$
 E(x,P)=\sqrt{(x+\Delta_E)^2+P^2}-\Delta_E ,
 \quad
 F(y,Q)=\sqrt{(y+\Delta_F)^2+Q^2}-\Delta_F .                              \tag{5}
$$
Each offset is constant on a connected working interval for a fixed species and direction, with $x+\Delta_E,\ y+\Delta_F>0$. Nothing in (1) can determine that offset absolutely. The change in inertial mass caused by binding is fixed.


## 5. The same test forces exact linear signal dispersion locally

The quadratic correction is gone. A vanishing Taylor coefficient need not exclude a hidden smooth dispersive correction. Here the exact rank condition does.

Set $M=x+\Delta_E,\ N=y+\Delta_F,\ D=\delta-\delta^2/(2M),\ A_j=\eta_j+\eta_j^2/(2N)$. The two A's are invertible functions of the two receipts without use of either unknown momentum. Define
$$
 Q_0(l)=e(l)^2-l^2,\qquad R_j(z,l)=e(l)\cosh z-j l\sinh z.
$$
By (5), squaring the energy equations (1) on the positive branches gives exactly
$$
 D=R_j(\alpha,l_j)-Q_0(l_j)/(2M),\qquad
 A_j=R_j(\beta,l_j)+Q_0(l_j)/(2N).                                       \tag{6}
$$
All energies after adding back their offsets stay positive locally. The recoil terms here involve the **signal's** deviation from linearity.

Take $\alpha=\beta=t>0$ fixed and small, in the interior of the two accessible velocity intervals. At this point
$$
 \frac{\partial_\alpha A_j}{\partial_\beta A_j}
 =-\frac{R_{j,l}(t,l_j)+Q_0'(l_j)/(2N)}{R_{j,l}(t,l_j)-Q_0'(l_j)/(2M)} .
$$
Indeed $l_j$ depends on α alone for fixed D. The factor $R_{j,z}$ cancels and is nonzero for sufficiently small positive $l_j$, since $e(l)/l\to1$. The determinant test on $A_+,A_-$ requires equal ratios. Cross-multiplication gives
$$
 Q_0'(l_+)=\frac{R_{+,l}(t,l_+)}{R_{-,l}(t,l_-)}Q_0'(l_-).
$$
As $D\downarrow0$, both $l_-/l_+$ and the displayed derivative ratio tend to $e^{-2t}<1$. For every sufficiently small $l_+>0$, there is an admissible D realizing it by monotonicity. Thus on a fixed interval $Q_0'(l)=r(l)Q_0'(f(l))$ with $0<r(l)\le r_*<1$ and $0<f(l)<l$. Iterating and using boundedness of $Q_0'$ gives $Q_0'=0$ there. Hence $e(l)=l$ exactly for small positive l. No analyticity is needed.

## 6. Explicit converse and operational content

For the dispersions just derived, (6) simplifies to
$$
 l_j=D e^{j\alpha},\qquad
 A_j=D e^{j(\alpha-\beta)},\qquad
 \eta_j=N\big(\sqrt{1+2A_j/N}-1\big).
$$
For fixed calibrations and sufficiently small releases a valid decoder is
$$
 \boxed{\displaystyle
 \delta=M\left[1-\sqrt{1-\frac{2}{M}
 \sqrt{\big(\eta_++\eta_+^2/(2N)\big)\big(\eta_-+\eta_-^2/(2N)\big)}}\right].}
$$
The normalized emission and absorption formulas follow from conservation and the recovered dispersions. The geometric mean and the two recoil corrections are outputs. No velocity readout enters the decoder. An uncorrected geometric mean of the actual gaps generally fails even for the right dispersion.

This proves necessity and sufficiency **for kinematic recoverability**, including finite small releases. It does not show that the dynamics implements the decoder, makes the two copies of a classical release, or produces these preparations recursively. The bookkeeping can be closed without a fresh source at the level of allowed reactions. A receiver subsequently emitting the same directed pulse returns exactly to pre-absorption energy and momentum. Reabsorption by the original recoiled sender restores its initial state as well. A dynamical realization still needs to enforce those emissions and arrange interception. Such a retracing cycle by itself would no longer enforce a decision on δ if the original sender could supply the answer.

The signal can be common to many species or there can be several branches. If the same working family obeys (4) with two putative speeds c and $c'$ on one momentum line, then
$$
 E_x^2=1-E_p^2/c^2=1-E_p^2/(c')^2
$$
in the original momentum units. Nonzero velocity somewhere forces $c=c'$. This propagates through connected, overlapping usages of the same body. Disconnected species still need not agree.

## 7. Spatial directions without supplied isotropy

Return to the original units. Take momenta along a common direction n for emitters and receivers, with opposite signal momenta along that same direction. For constant anisotropy their actual group velocity can differ from the momentum direction. Route availability is a separate hypothesis. The previous proof uses only the energy derivatives along the momentum line.

Let the full rest momentum Hessian of E be $H(x)>0$, dimension at least two. For each tested unit vector n,
$$
 h_x(n)=n^\top H(x)n=\frac{c_n^2}{x+\Delta_E(n)}.
$$
It follows that $h_x\partial_x^2 h_x=2(\partial_x h_x)^2$. Both sides are homogeneous polynomials of degree four in n. Equality on an open patch extends to all n. The positive definite quadratic $h_x$ is irreducible over the reals because a real linear factor would have a nonzero zero. Thus it divides $\partial_x h_x$, making the two quadratics proportional. Their ratio on the tested directions is $-1/(x+\Delta_E(n))$. Hence the offset is independent of n, and $c_n^2=n^\top G n$ there for a single positive matrix $G=(x+\Delta_E)H(x)$. That matrix is independent of x by the directional equalities. Common signal families identify G across bodies. Equalities for all directions give locally
$$
 E(x,\mathbf p)=\sqrt{(x+\Delta_E)^2+\mathbf p^\top G\mathbf p}-\Delta_E,
 \qquad \epsilon(\mathbf k)=\sqrt{\mathbf k^\top G\mathbf k}.
$$
A uniform neighborhood requires uniform coverage and regularity over the tested directions. Without it the conclusion is directional. The inertial tensor, defined by differentiating momentum with respect to group velocity at rest, is $(x+\Delta_E)G^{-1}$.

## 8. What removes the offset?

**Internal transfers alone leave it untouched.** In particular, a body with $\Delta_E\ne0$ has the wrong absolute inertia $M_{\rm in}=(x+\Delta_E)/c^2$ but passes every transfer described so far. The ambiguity may be an energy convention for a separately conserved number.

Here is an additional test without an externally calibrated mass standard. Suppose a sender of species A can split into B,C plus an outgoing pulse and the two-receipt service also applies to this branch. Let $x_B+x_C=x_A-\delta$, and select the kinematic edge at which the two massive remnants minimize their combined energy at fixed total momentum. This requires access to the edge or a limiting sequence with equivalent resolution. It does not follow from a positive transition rate in the interior. Work in normalized momentum P. The minimum occurs at equal group velocity by strict convexity. It has the same functional form as (5) with shifted mass $m_f=x_B+x_C+\Delta_B+\Delta_C$ and offset $\Delta_B+\Delta_C$. Put
$$
 m_i=x_A+\Delta_A,\quad U=\sqrt{m_i^2+P^2},\quad
 z=\Delta_B+\Delta_C-\Delta_A,\quad S=U+z.
$$
On an open positive-emission branch with ordinary linear signal momentum l in its calibrated band,
$$
 l_j=\frac{S^2-P^2-m_f^2}{2(S-jP)},\qquad
 l_+ l_-=\frac{(Z-m_f^2)^2}{4Z},\quad Z=m_i^2+2zU+z^2 .
$$
Here $S>0,\ Z>m_f^2$. Corrected absorption gives $A_j=l_j e^{-j\beta}$. The receiver's independent velocity changes their log ratio and leaves their product invariant. Rank one therefore requires the product independent of P at fixed release. The derivative of $(Z-m_f^2)^2/(4Z)$ is $(1-m_f^4/Z^2)/4>0$. Thus $z=0$ and $\Delta_A=\Delta_B+\Delta_C$. Conversely this identity restores the decoder of §6 with $M=m_i$.

A set of accessible branch tests kills exactly the offsets outside the kernel of its reaction-count matrix. For example one family able to split into two members of that same family gives $\Delta=2\Delta$, hence zero. A single reaction $A\to B+C$ across three species leaves two independent offsets. Reference energy for an additive conserved charge remains invisible. Inferring absolute inertia without this extra calibration would be unjustified.

## 9. Boundaries and checks

The mechanism here is **insufficient evidence for a later choice**. No principle requiring identical experiments to remain possible under a global boost was used. In exchange we need independent moving senders and receivers, a continuum of occupied release and absorption energies, two reciprocal directions with finite initial signal slope, a common conserved energy and momentum, and the two-gap limit on evidence. The matching of the releases is part of the task. The theorem cannot conclude that the universe realizes this task, that any particular trap limits information this way, or that inertia couples to gravity. If the remaining motion itself is readable, if the source survives until the decision, if δ is a single fixed binary gap, or if the preparation range collapses to one parameter, the dimension obstruction can disappear.

Run `python3 rigidity.py` for solutions of the two finite emission and absorption equations, a rank-failure collision with exactly the same readings to numerical precision, an initially near-linear signal control, and the offset test. The proofs above do not rely on those floating-point examples.


## 10. Which direction symmetry is needed?

The proof above used the same signal law in both directions. We can weaken this. Suppose the two signal energies have separate smooth positive-slope onsets. Either the two initial slopes are equal, or just **one** massive participant has an even dispersion on the working interval. Then the same conclusions hold, including equality of the two signal laws on a neighborhood. A counterexample without either condition follows below.

Write the respective slopes $a,b>0$, using unscaled momentum and $v=E_p$. In the leading log readings, the contribution of one emitter as a function of p is the two-vector
$$
 f(p)=\left(\log\frac{E_x}{1-v/a},\ \log\frac{E_x}{1+v/b}\right).
$$
The receiver contributes the negative of its own corresponding vector. At rest each tangent is proportional to $(1/a,-1/b)$. Equation (2) with the other system at rest requires $a f_++b f_-=0$ after integrating. Therefore
$$
 E_x=(1-v/a)^{a/(a+b)}(1+v/b)^{b/(a+b)} .
$$
For an even massive dispersion the left side as a function of v is even. The cubic coefficient of the logarithm on the right is $(b^{-2}-a^{-2})/[3(a+b)]$, forcing $a=b$. This step can be omitted for directly matched initial slopes.

Scale to the now common c. Take $e_j(l)=l+(\kappa+j\lambda)l^2+O(l^3)$. The expression Z in §4 receives the extra term
$$
 \lambda[\sinh(2\alpha)\cosh\alpha-\sinh(\alpha+\beta)\cosh\beta].
$$
In the first two evaluations of §4, add respectively $-6\lambda\sinh^2 t\cosh t$ to $b'(t)$ and $3\lambda\sinh^2t/\cosh t$ to $d'(t)$. In the third evaluation the added derivative of the bracket vanishes. Combining them gives
$$
 0=\frac{\sinh^2t}{\cosh t}
 [a_0-6\kappa\sinh t\cosh t+\lambda(3-6\cosh^2t)].
$$
Thus $\kappa=\lambda=a_0=0$, and the two body laws follow exactly as before. In §5 use a separate $Q_j=e_j^2-l^2$ in each direction. At $t>0$ the derivative of $Q_+$ is bounded by a fixed factor less than one times that of $Q_-$ at a smaller l. At $-t$ the roles exchange. Alternate these two estimates to conclude $Q_+=Q_-=0$ locally.

**One-dimensional directed counterexample.** If neither initial reciprocity nor evenness is required, take signal energies $ak,bk$ at respective momenta $+k,-k$ for $k>0$, with $a\ne b$. Define the local body dispersion by
$$
 U=E+bp,\quad V=E-ap,\qquad U^a V^b=x^{a+b},\qquad U,V>0 .
$$
This has $E(x,0)=x,\ E_p(x,0)=0,\ E_{pp}(x,0)=ab/x>0$ by implicit differentiation. The same family works for the receivers. In a positive emission V stays unchanged, while U is multiplied by $(1-\delta/x)^{(a+b)/a}$. In a negative emission U stays unchanged and V is multiplied by $(1-\delta/x)^{(a+b)/b}$. Put $r_+=(a+b)/a,\ r_-=(a+b)/b$. The changed quantities of the absorbers follow from the corresponding gains of U or V. Consequently
$$
 [(1+\eta_+/y)^{r_+}-1]^a[(1+\eta_-/y)^{r_-}-1]^b
 =(x/y)^{a+b}[1-(1-\delta/x)^{r_+}]^a[1-(1-\delta/x)^{r_-}]^b .
$$
The right side is strictly increasing in δ for $0<\delta<x$. Both receipts suffice for recovery despite the asymmetric law. After a linear synchronization change the unequal exponents remain. Even complete threshold service does not on its own select the ordinary quadratic dispersion in this directed class.


## 11. The cost when the extra witness already has a job

Return Home XXIX reports that access to coherent histories can distinguish alternatives even when the classical histories agree. Recursion C25 studies when a witness becomes essential to an older job. These observations motivate a joint test. The witness can be quantum, and the decoder can use all its correlations. How much of it can be occupied already?

Fix a cut before the threshold is chosen. Put all systems that can still reach the decision, apart from the two identical classical readings, into a joint finite system B of dimension D. The next choice brings no information correlated with the release index Z except the chosen question. Suppose the same B must also allow return of a pre-existing, arbitrary quantum job of dimension d. A joint job may consist of many unknown states. Test it on half a maximally entangled pair with inaccessible reference R, independently of Z. The threshold score must apply on this input too. Give the old-job decoder even the true index z for free on its alternative return test. It can depend on z. No simultaneous measurement of two incompatible tests is assumed.

If the old job has entanglement fidelity at least $1-\xi$ for each z and $0\le\xi\le 1-1/d^2$ for d greater than one, put
$$
 f_d(\xi)=h_2(\xi)+\xi\log_2(d^2-1).
$$
Set $f_1=0$. The following necessary bound strengthens (3) for m independent unresolved releases, each with r bits of ambiguity,
$$
 \boxed{\quad m r[1-h_2(e)]+\log_2 d
       \ \le\ \log_2 D + f_d(\xi).\quad}                                      \tag{6}
$$
It does not require a designated subsystem for storage, classical histories, or a tensor factor in B named after each job.

**Proof.** At fixed z decode B to the d-dimensional job J. The entropy of RJ after decoding is at most $f_d(\xi)$. Dephase into the maximally entangled target and its orthogonal complement, then maximize entropy on the complement. Since $S(R)=\log_2 d$, data processing of mutual information and the entropy triangle inequality give
$$
 2 S(B_z)\ \ge\ I(R:B)_z\ \ge\ I(R:J)_z
    =\log_2 d+S(J)_z-S(RJ)_z\ \ge\ 2\log_2 d-2 f_d(\xi).
$$
Consequently $I(Z:B)=S(\overline B)-\mathbb E_z S(B_z)\le\log_2 D-\log_2 d+f_d(\xi)$. The prefix argument in §2 gives (6). With perfect return one classical orthogonal slot per possible index beside the old job realizes equality at zero error for the finite index test. This is an abstract encoding and places no guarantee on the dynamics that writes it.

**Consequence.** If D=d and the return is perfect, even two ambiguous releases with one threshold between them force a failure at positive threshold advantage. A phase held in correlations with an unreachable reference cannot help the choice. More generally, for a cut of N sites with local dimension at most q, $\log_2 D\le N\log_2 q$. If d is fixed and the accessible cut stays bounded as the demanded resolution improves, a rank violation is impossible. At fixed resolution the same holds for unboundedly many independent, simultaneously unresolved ambiguities. Repeating the same known answer, or discharging each ambiguity in turn, does not give that growth.

**What counts.** If the old job may be recovered using sites outside the decision cut, use the union for B or drop the old-job subtraction. Include a retained entangled partner when it participates in the choice. Continuous motion, an increasing area of accessible history, an arrival time with no resolution floor, or a later reply can enlarge the available system. A bound on the dimension at one site alone never supplies a bound on the whole cut. The next physical problem is to determine the reachable region from the interaction, with every pending commitment charged to it.
