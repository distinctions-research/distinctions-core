# A repair bill and a gravitational response

*Technical supplement, 29 December 2026*

**Claim.** A load that shifts local energies also changes the relative populations of geometries. In the model below there is a precise part of this response fixed by existing measurements, and a precise interval left unresolved. Its radius is bounded by the dissipation and activity on the uncertain transitions. A four-state geometry and recorder attains the bound while paying the smallest possible repair bill in the specified operating class. Even the entire unperturbed history of energies, states, work and heat can leave the load response ambiguous.

This tests a proposed inference. It gives no field equation for a spacetime. Its geometry is one observable optical degree of freedom. The Markov model is autonomous and open, with a finite-resource realization for any fixed operating horizon. We separate it from a conservative mechanical argument in §8.

## 1. A common source of geometry measurements

Use the one-axis response of *The Geometry of Possible Interactions*, §§41–42, with \(A=1/16,\ B=1/32,\ 0<s<3/160\). Put
\[
 a=\sqrt{1-4s^2},\qquad d_3=\sqrt{A^2-9s^2},\qquad d_5=\sqrt{B^2-s^2}.
\]
For this charge-independent choice of hopping magnitudes, the inverse transverse speed and signed carrier frequency at transverse momentum \(\pi/2\) are
\[
 F(s)=(a+3d_3+5d_5)^{-1},\qquad
 \lambda(s)=a-d_3+d_5 .
\]
Both are strictly increasing. For the frequency this follows from
\[
 \lambda'(s)/s=9/d_3-4/a-1/d_5>0
\]
by the endpoint bounds. The six-step intensity of the earlier experiment also separates these profiles. A finite transverse ring with length divisible by four has the required mode. These are frozen-profile measurements. A moving geometry need not have the same propagator as a frozen one.

Let \(g=\pm1\) select two such settings \(s_\pm\) in a measuring region, or two profiles distinguished there. A local detector records a bit \(r\) that tracks this distinction. A coupling to \(\lambda(s)\) can realize any specified interaction \(-Jgr\) at the two settings by centering and scaling. This is a phenomenological detector coupling. We assume the readout transducer exists and include its energy. Both optical profiles and the response of the transducer to a fixed profile are the same in every comparison below.

Give even more information than the optical experiment supplies. A payload with energy \(E\) costs \(E N(g)\), where the positive conversion factors \(N(g)=N_0-\nu g\) are already calibrated, \(N_0>\nu>0\). For example a resting standard can have gap \(\omega_0N(g)\). We can choose the two values to agree with a vacuum clock test at two stations. Nothing in the argument requires those values to obey a field equation. The question is whether the same load *changes the probability of the two geometries* in a determined way.

## 2. Which part of static response follows from the history?

Let a finite irreducible continuous-time Markov chain have states \(i\), a fixed set of reversible, possibly parallel channels \(e\), and a stationary row law \(\pi\). Use one orientation \(i\to j\) per channel. Write \(k_e^+, k_e^-\) for the unloaded rates, \(U_i\) for all stored energies and \(w_e\) for work supplied on that jump. With \(k_B=1\), inverse temperature \(\beta>0\), the heat delivered to the bath is \(Q_e=w_e-(U_j-U_i)\). Local detailed balance is
\[
 \log(k_e^+/k_e^-)=\beta Q_e .
\]
The complete marked history can determine both rates for every channel. Add \(E N_i\) to each stored energy and \(E B_e\) to the energy at the barrier of channel \(e\). In the explicit realization of §6 the loaded rates are
\[
 k_e^+(E)=k_e^+\exp[\beta E(N_i-B_e)],\quad
 k_e^-(E)=k_e^-\exp[\beta E(N_j-B_e)]. \tag{1}
\]
The ratio has exactly the required shift. Work \(w_e\) stays fixed. This law is one admissible physical model. Local detailed balance alone fixes less, since it leaves the common multiplier on the two rates unspecified.

Let \(L\) act on observable columns by rates times differences. For an observable \(f\) with no explicit load dependence solve
\[
 -L\psi=f-\mathbf1\pi f,\qquad \pi\psi=0 .
\]
Finite irreducibility gives uniqueness. Define the one-way fluxes \(u_e=\pi_i k_e^+\), \(v_e=\pi_j k_e^-\), current \(J_e=u_e-v_e\), activity \(A_e=u_e+v_e\), and \(\Delta_e\psi=\psi_j-\psi_i\).

**Proposition 1.** The derivative at the unloaded operating point is
\[
 \boxed{\chi_f=\partial_E(\pi_E f)|_0
 =-\beta\,\mathrm{Cov}_\pi(N,f)-\beta\sum_e B_e J_e\Delta_e\psi .} \tag{2}
\]

*Proof.* Differentiate \(\pi_E L_E=0\). Since \(\pi'_0\mathbf1=0\), \(\pi'_0 f=\pi L'_0\psi\). The \(N_i\) part of the rate derivatives gives \(\beta\sum_i\pi_iN_i (L\psi)_i\). The two barrier terms on each edge combine to \(-\beta B_e J_e\Delta_e\psi\). This proves (2). A common shift of all barriers drops out by stationarity.

Suppose the only missing data are \(B_e\in[m_e-a_e,m_e+a_e]\), independently allowed. The exact set of attainable answers is the interval centered at (2) with \(B_e=m_e\), of radius
\[
 \boxed{R_f=\beta\sum_e a_e |J_e\Delta_e\psi| .} \tag{3}
\]
Choose the endpoint of each interval according to the sign of its coefficient to attain either extreme. Interpolating attains the interior. For several observables the image is a sum of line segments with a common choice of barriers. Separate extrema need not occur in the same machine.

For an individual measurement, uniqueness is equivalent to \(a_eJ_e\Delta_e\psi=0\) on every edge. For the whole stationary law it is equivalent to **every uncertain edge carrying zero current**, excluding self-loops. Indeed any chosen column \(\psi\) modulo constants is available by setting \(f=-L\psi\). With constrained barrier variations \(b_e\) the exact condition for the whole law is that \(J_e b_e\) have zero net flow at every state, for each allowed variation. This follows by summation against arbitrary columns.

At equilibrium detailed balance sets all \(J_e=0\). For a load coupled to the measured lapse itself, (2) gives \(\partial_E\langle N\rangle=-\beta\operatorname{Var}(N)\). The covariance is additional state data. This static law does not specify a wave operator or a spatial range. For a small step in \(E\), starting from \(\pi\), the derivative at a fixed time \(t\) is obtained by replacing \(\psi\) in \(\pi L'_0\psi\) by \(\int_0^t e^{sL}(f-\mathbf1\pi f)\,ds\), by differentiation of the matrix exponential.

## 3. What does an entropy budget buy?

Take the uncertain edges \(U\) with \(a_e\le a_*\). Let
\[
 A=\sum_U A_e,\qquad D=\sum_U A_e(\Delta_e\psi)^2,\qquad
 \sigma=\sum_U J_e\log(u_e/v_e) .
\]
The full sum of the last terms equals \(\beta\) times stationary dissipated power by local detailed balance and stationarity. A partial sum is an entropy production assigned to channels. Boundary terms prevent identifying every partial sum with mechanical power in general.

**Proposition 2.** For \(A>0\), define \(0\le\theta<1\) uniquely by \(2\theta\operatorname{artanh}\theta=\sigma/A\). Then
\[
 R_f\le\beta a_*\sqrt{AD}\,\theta
       \le\beta a_*\sqrt{\sigma D/2} . \tag{4}
\]
For no uncertain edges the radius is zero.

*Proof.* Set \(t_e=|J_e|/A_e\). The function \(x\mapsto 2\sqrt x\operatorname{artanh}\sqrt x\) is increasing and convex on \([0,1)\), by its nonnegative power series. Jensen with weights \(A_e/A\) gives \(\sum_U A_e t_e^2\le A\theta^2\). Cauchy–Schwarz on (3) gives the first bound. Since \(\operatorname{artanh}\theta\ge\theta\), the second follows. When all edges are included, \(D=-2\sum_i\pi_i\psi_i(L\psi)_i\) by stationarity. This equals twice the integral of the equilibrium or nonequilibrium stationary autocovariance of \(f\) over positive time.

The scale of (4) matters. Low dissipation controls the unresolved part only when the barrier range and response time are controlled. A slowing machine can have divergent \(D\). A large bill does not require uncertainty when its currents flow on irrelevant transitions.

## 4. A working recorder with unavoidable repair

Let \(x=gr\), with \(x=+1\) denoting a correct record. The energy, up to a common offset, is
\[
 U_E(g,r)=-Jx+E(N_0-\nu g),\qquad j=\beta J\ge0 .
\]
Choose target \(d>j\) so the required probability of error is \((1+e^{2d})^{-1}\), smaller than the passive equilibrium error. Write \(z=\beta\nu E\). The following rates have no imposed schedule. Each line represents a jump out of the current state, with its work in the last column.

| Jump | Rate | Work supplied |
| --- | --- | --- |
| Unavoidable flip of \(r\) | \(\lambda_0 e^{-jx}\) | \(0\) |
| Active flip of \(r\) | \(\mu e^{-(j+b_r)x}\) | \(-2b_r x/\beta\) |
| Flip of \(g\) by channel \(c=\pm1\) | \(\kappa e^{-dx-cg b_g+z(c\alpha-g)}/(2\cosh b_g)\) | \(-2[(d-j)x+cg b_g]/\beta\) |

Take \(\lambda_0,\kappa>0,\ b_g>0,\ b_r>d-j\),
\[
 \mu=\lambda_0\frac{\sinh(d-j)}{\sinh(b_r-d+j)},\qquad -1\le\alpha\le1 .
\]
Direct division by the reverse rate verifies local detailed balance for each line. The unknown geometry barrier lapse is \(B_c=N_0-\nu c\alpha\), in the range of the two well lapses. The record barriers carry the unchanged lapse \(N(g)\). The force is reciprocal. The recorded bit biases the geometry through \(x\), and the geometry biases every record update. The thermal leak really damages correct records, and its net damage must be undone.

The sum of the two \(r\) rates equals \(\kappa_r e^{-dx}\) for a constant \(\kappa_r>0\), since the specified \(\mu\) cancels the odd part after multiplication by \(e^{dx}\). The sum of the \(g\) rates is \(\kappa e^{-dx-gz}\cosh(b_g-g\alpha z)/\cosh b_g\). Thus the process with channel labels discarded satisfies detailed balance at
\[
 \pi_E(g,r)=\frac{\exp[dgr+gH(z)]}{4\cosh d\cosh H(z)},\qquad
 H(z)=z+\frac12\log\frac{\cosh(b_g+\alpha z)}{\cosh(b_g-\alpha z)}. \tag{5}
\]
The individual channels dissipate. A coarse record of states alone misses that cost.

Conditional on either geometry, the error remains \((1+e^{2d})^{-1}\) at every load. At zero load every rate, energy and work increment is independent of \(\alpha\). The entire path law, including waiting times and channel labels, is identical across this family. This assertion concerns passive observation at the operating point. An intervention that probes the gap at a barrier can distinguish the models.

### Minimum repair power

The passive flux from correct to incorrect, minus its reverse, is
\[
 \ell=\lambda_0\sinh(d-j)/\cosh d>0.
\]
Compare stationary machines with this fixed conditional error, the specified passive rate and zero aggregate geometry current between each pair at fixed \(r\). The compensating net active flux must equal \(\ell\) from incorrect to correct. At fixed total active record activity \(A_r>\ell\), the power supplied to the record satisfies
\[
 \boxed{\beta P_r\ \ge\
 2\ell\left[d-j+\operatorname{artanh}(\ell/A_r)\right].} \tag{6}
\]
To see this, the full record flux between the two \(r\) states vanishes at each fixed \(g\) by stationarity. Thus the record channels alone give entropy production \(\beta P_r\). The passive contribution is \(2(d-j)\ell\). The log-sum inequality for the two directed active fluxes gives at least \(\ell\log[(A_r+\ell)/(A_r-\ell)]\). The active channel in the table gives a common ratio \(e^{2(b_r-d+j)}\) in the repairing direction, so equality holds. In particular \(A_r=\ell\coth(b_r-d+j)\). Taking \(b_r\) over the stated range covers every \(A_r>\ell\). The claim fixes the leak and target. Shielding the record, changing its energy or allowing geometry currents to repair it changes the optimization.

### Exact unresolved response

At zero load the geometry activity and average fuel power are
\[
 A_g=\kappa/\cosh d,\qquad
 \beta P_g=2A_g b_g\tanh b_g .
\]
The alignment part of the geometry work averages to zero by the balanced aggregate geometry transitions. Differentiating (5),
\[
 \partial_E\langle g\rangle\big|_0=\beta\nu(1+\alpha\tanh b_g),\qquad
 \partial_E\langle r\rangle\big|_0=\tanh d\,\partial_E\langle g\rangle\big|_0 . \tag{7}
\]
The same factor multiplies the response of any nonconstant \(f(g)\), after multiplication by \((f(+1)-f(-1))/2\). In particular it changes the expected transverse optical length. Even the derivative of total fuel power at zero load agrees. Equation (5) and the jump table are invariant under simultaneous reversal of \(g,r,c,E\) in the rates and work, so the power is even in \(E\). The local stored energy derivative at zero is \(N_0\) for all \(\alpha\).


## 5. Saturation and a paid diagnostic

Put \(m=\tanh d,\ u=2\kappa\cosh d,\ v=2\kappa_r\cosh d\). At zero load
\[
 Lg=-u(g-mr),\quad Lr=-v(r-mg),\quad
 \psi=\frac{g/u+mr/v}{1-m^2}
\]
solves \(-L\psi=g\). For every geometry edge \(|\Delta_e\psi|=1/A_g\), and \(|J_e|/A_e=\tanh b_g\). Hence the uncertain edges have \(D=1/A_g,\ \sigma=\beta P_g,\ a_*=\nu\). Expression (4) gives
\[
 R_g\le\beta\nu\,\theta,\qquad 2\theta\operatorname{artanh}\theta=\beta P_g/A_g.
\]
Here \(\theta=\tanh b_g\). Both endpoints are attained by (7) at \(\alpha=\pm1\), even though the two barriers are tied together. Thus (6) and the sharper bound of (4) can be saturated simultaneously. At fixed geometry fuel cost per jump, the ratio of largest to smallest positive slope in this family is
\[
 \frac{1+\tanh b_g}{1-\tanh b_g}=e^{2b_g}.
\]

A diagnostic can be made without measuring elapsed time. Upon a geometry flip out of \(g\), the conditional log odds for \(c=+1\) against \(c=-1\) are
\[
 \log\frac{\Pr(c=+1\mid g,\ \text{geometry flip})}
              {\Pr(c=-1\mid g,\ \text{geometry flip})}
 =-2gb_g+2\alpha z .
\]
A known nonzero load thus resolves the unknown slope from the change in channel counts. For each such recorded transition at fixed \(g\), the conditional Fisher information in \(\alpha\) is \(z^2\operatorname{sech}^2(b_g-g\alpha z)\), obtained by differentiating the two normalized probabilities. It vanishes quadratically as the extra load tends to zero. This is the information of the conditional channel choice. Occupation and timing data may add information.

## 5a. When pooled repair forces equal marginal charges

This calculation tests the equal-cost convention for two kinds of receipts. It uses the actual mean stationary power spent on record repair in §4. Capital energy to fabricate the inventory, power for geometry transitions, defect routing, and any other load remain separate. No identification of dissipated power with a Lorentzian action follows from this calculation.

Use a common bare gap \(j\ge0\) and temperature. In class \(i\) let \(\lambda_i>0\) be the total passive rate coefficient of a population of copies of §4. All rates and fluxes use the same unit of time. Give each class its own target error \(p_i=(1+e^{2d_i})^{-1}\) in \(0<p_i\le p_{\rm pass}=(1+e^{2j})^{-1}\). Define
\[
 l(p)=e^{-j}-2\cosh(j)p,\qquad
 \delta(p)=\tfrac12\log((1-p)/p)-j .
\]
Then \(\ell_i=\lambda_i l(p_i)\) is exactly the unavoidable net defect flux from passive flips, and \(d_i-j=\delta(p_i)\). The active repair activity \(A_i\) counts the expected number per time of **both** directions of active record flips. In stationarity the net helpful flips per time equal \(\ell_i\). Allow a single total activity cap \(\sum_i A_i\le A\) and a single weighted error budget \(\sum_i\lambda_i p_i\le p_*\sum_i\lambda_i\), \(0<p_*<p_{\rm pass}\). Assume that the aggregate geometry balance condition of §4 is maintained for the chosen targets.

**Proposition 3.** Put \(\mathcal L=\sum_i\lambda_i\) and \(\ell_*=\mathcal L l(p_*)\). For finite power we need \(A>\ell_*\). The minimum total record repair power is
\[
 \boxed{P_{\min}=\frac{2\ell_*}{\beta}
  \left[\delta(p_*)+\operatorname{artanh}(\ell_*/A)\right].} \tag{8}
\]
Equality requires \(p_i=p_*\) and \(A_i=A\lambda_i/\mathcal L\). Independent copies with the rates of §4 attain it.

*Proof.* Put \(\ell=\sum_i\ell_i\). At fixed errors apply (6) and Jensen with weights \(\ell_i/\ell\) to \(x\mapsto\operatorname{artanh}(1/x)\), strictly convex and decreasing on \(x>1\). The minimum activity term is \(\ell\operatorname{artanh}(\ell/A)\), with equal activity per net defect. Classes with zero net defects require no active service. For the other term \(l\delta\) is strictly convex since both factors decrease, \(l\) is affine and \(\delta''(p)\ge0\) for \(p\le1/2\). Jensen with weights \(\lambda_i/\mathcal L\) gives the bound at the mean error. Both terms decrease as mean error increases, so the error cap saturates and every error coincides.

### From events to exposures

Assume every missed handoff and every fork creates the same occupation time of identical record hardware. For event rates \(C_i\) per common time unit, mean occupation \(\tau\) per event and passive rate coefficient \(\lambda_0\) per occupied record, one obtains \(\lambda_i=\lambda_0\tau C_i\) by counting record-time. Equivalently one can allocate permanent populations in these proportions. The proof applies to stationary operation, or the large-population mean with the same stationary flux ratios. It does not describe the transient cost of writing each incoming bit. If \(C_i\) are expected counts per trial, multiply them by a common trial rate to obtain event rates. The event types must generate additive exposures, without shared storage or collision discounts.

Write \(\lambda_{\rm unit}=\lambda_0\tau\) and \(C=\sum_i C_i\). At fixed activity the optimal power derivative with respect to **each** class rate is
\[
 \frac{2\lambda_{\rm unit}l(p_*)}{\beta}
 \left[\delta(p_*)+\operatorname{artanh}(y)+\frac{y}{1-y^2}\right],
 \qquad y=\ell_*/A .
\]
This is energy per marginal event. For identical records the optimum does not need a separate imposed price per event class. Small-interval cancellation of directional terms is preserved by this positive common derivative. In fact if \(C=C_0+\epsilon^2 C_2+o(\epsilon^2)\) with spare activity, the corresponding correction to power is \(P_{\min}'(C_0)\epsilon^2 C_2+o(\epsilon^2)\). Approaching capacity makes the expansion singular. Different occupancy times, bare gaps or repair budgets can alter the price ratio. Identical record hardware and identical exposure remain assumptions.



## 6. Can the barrier be a state in the machine?

The uncertain factors in (1) can be realized by actual energy levels, with no separate postulate about an extra load-dependent prefactor. For each channel with unloaded rate \(k_e^+\) out of \(i\), introduce a transient state \(m_e\) of energy
\[
 U_{m_e}(E)=U_i+w_e/2-\beta^{-1}\log(2k_e^+/R)+E B_e,\quad R>0 .
\]
Here \(U_i\) is the *unloaded* well energy. Split the work \(w_e\) equally over the two forward legs \(i\to m_e\to j\), with reversed signs in reverse. Let the rates out of \(m_e\) to its endpoints both equal \(R\). Apply local detailed balance to fix the two entry rates. They are exactly \(2k_e^+(E)\) and \(2k_e^-(E)\). Taking large finite \(R\) raises the intermediate states above the wells.

Each visit to \(m_e\) ends at either endpoint with equal probability. Counting time only while in the wells therefore gives exactly the trace process (1), by thinning the departure attempts. Its stationary law is also the original stationary law conditioned on being in a well. This last fact follows directly by eliminating the transient-state balances. For every finite \(R\) the conditional stationary readout and (7) hold exactly. The physical fraction of time spent in wells is \(1/(1+A_{\rm all}/R)\), with \(A_{\rm all}\) the total jump activity of the trace process at that load. Each attempt takes mean transient time \(1/(2R)\). Returning attempts cancel both work increments, so multiplying the trace powers by the well fraction gives the actual time-averaged powers. Equations (4) and (6) with the quoted activities use well time.

At \(E=0\) even histories resolving every transient visit, stored energy and work transfer are identical. What has not been measured is the gap of the *loaded* transient state. In economic terms the operating costs of the unloaded transition have been paid and counted. The costs of putting the new payload in the transition have not been observed. A probe that measures those very gaps closes the gap in identification. The distinction also makes clear why knowing the entire controlled interaction Hamiltonian for all possible preparations is a stronger premise than observing every unperturbed event.

## 7. Accounts with finite reserves

A steady chain with positive heat flow presupposes a supply. The following construction realizes its finite-horizon path law to arbitrary accuracy with finite charges, a finite heated store and exact energy conservation on every allowed jump. It works for the direct chain or the one with explicit intermediate states. It takes stochastic transitions as primitive. It supplies neither an infinite reservoir nor a unitary microscopic origin of chance.

Choose orientations and attach an integer count \(n_e\in[-M,M]\) to each channel, starting at zero. A forward jump adds one and a reverse jump subtracts one. Battery and heat energies are
\[
 {\cal B}(n)=B_0-\sum_e w_e n_e,\qquad
 {\cal Q}(n)=Q_0+\sum_e Q_e n_e,\qquad
 Q_e=w_e-\Delta_e U_E .
\]
Take offsets at least \(M\sum |w_e|\) and \(M\sum |Q_e|\) respectively. The total of stored system energy, battery and heat energy is constant pathwise. Omit jumps crossing a count boundary. At zero load the same finite reserves serve every value of \(\alpha\).

For a reversible microscopic rate construction, at each \(n\) give the heat store
\[
 G(n)=\left\lceil C\exp\left(\beta\sum_eQ_e n_e\right)\right\rceil
\]
degenerate labels. Connect each label of the source at \(n\) to every label at \(n'=n+\mathbf e_e\) by the **same rate in both directions**, \(k_e^+(E)/G(n')\). On forgetting the labels the forward rate is exact. The reverse rate is \(k_e^+(E)G(n)/G(n')\), uniformly approaching \(k_e^-(E)\) as \(C\) grows for fixed \(M\). If all the Boltzmann factors \(e^{\beta Q_e}\) are rational, choose a common multiple so no rounding is required. The finite symmetric chain has no permanently driven stationary current. Its initial reserve and concentration on \(n=0\) are resources.

For a horizon \(T\), let \(\Lambda\) bound the total exit rate of the desired chain. Couple to the unconstrained chain. A boundary discrepancy requires at least \(M\) jumps, with probability at most \(\Pr\{\mathrm{Poisson}(\Lambda T)\ge M\}\) by uniformization. If the maximum sum of absolute rate errors at a state is \(\epsilon\), the additional mismatch probability is at most \(\epsilon T\) by coupling the common part of every rate. Taking \(M\) and then \(C\) large gives the stated approximation. This also works for stopping after a fixed number of events, with no dependence on a separate timing instruction. For any fixed small test load one may take the approximation error smaller than the finite-difference signal. This is a sequence of finite-horizon approximations, not an interchange of infinite observation time and finite reservoir size.

## 8. A conservative obstruction separate from the jump model

The ambiguity can survive in a time-independent closed system without a stochastic law. Let the geometric degrees of freedom be \(q\), conjugate momenta \(p\), and put action and angle variables \(I,\varphi\) on a set of measuring oscillators. Near an operating point with strictly positive actions take
\[
 {\cal H}=\tfrac12 p^\top M^{-1}p+V(q)+I^\top\omega(q),\qquad M\succ0 .
\]
These are finite classical degrees of freedom. The actions are constant. The angle rates are \(\omega(q)\) and the apparatus exerts force \(-D\omega(q)^\top I\). This reciprocity follows from a single Hamiltonian. Choose a calibrated \(q_*,I_*\) and write \(B=D\omega(q_*)\). One can realize an arbitrary positive Hessian \(K\) of the *total* potential there by setting locally
\[
 V(q)=V_* - I_*^\top[\omega(q)-\omega(q_*)]
       +\tfrac12(q-q_*)^\top K(q-q_*).
\]
All choices give the same equilibrium, total energy and entire operating clock trajectories at that calibration. A smooth continuation with positive bounded frequencies and a confining potential can make the energy bounded below, then a common scalar shift makes it nonnegative.

Vary the conserved loads and compare neighboring equilibria. The implicit function theorem gives
\[
 -\frac{\partial\omega_{\rm eq}}{\partial I}=BK^{-1}B^\top .
\]
For any matrix of output derivatives \(B\) the possible responses are exactly the symmetric positive semidefinite matrices with kernel \(\ker B^\top\). Necessity follows from the quadratic form. Sufficiency follows by inverting \(B\) from \((\ker B)^\perp\) to its image and extending \(K^{-1}\) positively on the kernel. With invertible square \(B\) this gives every positive definite susceptibility. The linearized dynamic transfer for a small externally varied force from a load has the factor \(B(K-\Omega^2 M)^{-1}B^\top\) off resonance. Comparing equilibria does not assume that a conservative system relaxes to one after a sudden intervention.

An explicit realization uses \(q=s\) from §1 and two positive frequencies \(\omega_\pm=\omega_0\pm\lambda(s)\), \(\omega_0>\sup|\lambda|\). A balanced equal-action pair has positive energy and a phase difference that tracks geometry, yet exerts zero net force. This classical cancellation does not imply zero quantum force noise. If every oscillator instead scales by the same positive \(N(q)\), the force is proportional to the sum of the bare oscillator energies. The common coupling is then imposed. The stiffness \(K\) remains free. Even a demand for short-range elastic interactions allows both \(K=kI\) and \(K=kI+\eta L_{\rm graph}\) with \(k,\eta>0\), where the latter is the Hessian of a sum of squared nearest-neighbor differences. Their inverse response ranges differ.

The conservative example concerns clock operation, with no claim of autonomous error correction. The charged recorder above supplies that separate test. Neither example shows that every possible definition of an observer permits arbitrary gravity. They locate data that static costs fail to fix even when one permits reciprocal backreaction.

## 9. Checks and context

The adjacent Python program verifies the formulas by independent stationary solves and derivatives, checks the finite intermediate-state realization, tests the interval on random networks and checks the mechanical response.

Background on time-symmetric perturbations is given by Basu and Maes. For Markov response to state energies and channel barriers, see Aslyamov and Esposito. For the joint role of entropy and activity, see Vo, Vu and Hasegawa. Related constraints on the precision of current response appear in Ptaszyński, Aslyamov and Esposito. The proofs here specialize these themes to the interval of responses consistent with missing transition energies and a charged measuring apparatus. No priority claim is made.

