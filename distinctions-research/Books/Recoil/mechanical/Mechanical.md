# A switch that pays for its own pending messages

*Technical appendix · 29 December 2026*

One machine can carry out the two orderings, spend fuel maintaining the records, and pay a genuine stored-energy charge for a failed handoff. The condition for the two orderings to preserve every component of its optical geometry can be calculated. So can the response to the charge.

**Result.** Even when the order is wholly unrecorded at each return, the response is underdetermined. An intermediate length may change earlier or later than an internal gate. How that motion correlates with the direction of the fuel current affects the response. The ambiguity survives the requirement that the *same binary, measurable charge* be paid on every configuration, including those in transit.

This is a finite classical stochastic construction. The clock consists of physical transitions. No advance, comparison, compensation, erasure pulse or repair is scheduled externally. The machine has a thermal and chemical supply, made finite for a fixed-charge service horizon in §9. The moving spring in §§10–12 uses the open supply. Its stochastic transitions are primitive. A deterministic closed microscopic origin of randomness would require a separate argument.

## 1. A metric, a job and a reading

Use three stations \(a,b,c_0\) with shortest travel lengths
\[
 D_{ab}=1-\delta g,\qquad D_{ac_0}=3+\delta z,\qquad
 D_{bc_0}=3+\delta y,\qquad 0<\delta<1/3 .
\]
Each of \(g,z,y\) is a sign. The triangle inequalities are strict since \(2\delta<1-\delta\). This is a metric graph with three calibrated links, including at its intermediate positions. Use one built-in unit delay as the deadline for the exchange between \(a,b\). In frozen tests the events at \(a,c_0\) coincide and \(b\) is one delay later. The spare \(c_0\) has no comparable partner. There is no competing port claim. The extra pending-slot load in the three-event service is therefore
\[
 C(g)=(1-g)/2 .
\]
The machine uses a mechanical contact at the threshold length. This is a static distance test built into the switch. The model does not compute moving light fronts from underlying matter, or assume repeated timed injections of test triples.

At a latched position, called a well, \(y=g\). The state there is \((g,z,r_0,r_1)\) with two physical record signs. Define
\[
 x_0=gr_0,\qquad x_1=gzr_1,\qquad S=x_0+x_1,\qquad
 U=-JS+eC(g).
\]
The fixed recorder tracks \(g\). The extra recorder uses the port polarity \(g\) to track \(z\), so \(x_i=+1\) means correct. It receives active service only during a pending handoff. Its physical alignment energy remains present when idle. Each occupied slot adds stored energy \(e\). This measures the *incremental loaded energy* of the slot. Its repair current is a separate observable.

The interaction is reciprocal. Both record signs affect the likelihood of changing the lengths, and the lengths affect both recorder rates. There is also a genuine generalized force. Changing the price from \(e\) to \(e+de\) at fixed configuration requires work \(C(g)de\). The force conjugate to the price is \(-C(g)\) and the difference of loaded well energies at fixed \(x\) is \(e\). Price is a parameter comparing stationary machines. Sections 10–12 give it an internal mechanical realization.

## 2. Two orders on one device

In addition to recorder flips the machine has geometry transitions with two legs. The gate operations on \((y,z,r_0,r_1)\) are involutions
\[
 A:y\longmapsto-y,\qquad
 B:(z,r_1)\longmapsto(f(y)z,f(y)r_1),\qquad f(\pm1)\in\{-1,+1\}.
\]
One leg performs each gate. The length \(g\) goes from its old value to its opposite on either of these same two legs. At the intermediate point let \(\sigma=y_{\rm mid}\), \(h=g_{\rm mid}\). Starting in \(g=+1\), \(\sigma=+1\) means \(B\) then \(A\), and \(\sigma=-1\) means \(A\) then \(B\). The orders interchange starting in \(g=-1\). In both directions \(B\) acts at \(y=\sigma\). A completed crossing has the effect
\[
 (g,z,r_0,r_1)\mapsto(-g,f(\sigma)z,r_0,f(\sigma)r_1),
 \qquad (x_0,x_1)\mapsto(-x_0,-x_1).
\]
A rejected attempt goes back along the first leg, restoring the initial state. There is no feedback step.

For each positive well, each chemical track \(c=\pm1\) and each pair \(h,\sigma\), install
\[
 m_{ch\sigma}=\frac{M}{4}(1+a c h)(1+\rho h\sigma)
\]
distinct intermediate states leading to the indicated negative well. Take rational \(|a|<1,\ 0\le\rho\le1\) and \(M\) a common multiple giving integer counts. These add to \(M\) per track. Each negative well has the same incoming counts since \(f(\sigma)^2=1\). The two ends use identical physical paths in reverse. No coin or program is supplied on each visit.

* When \(\rho=1\), the length \(g\) is rigidly attached to the gate position \(y\). The order determines the entire intervening metric for a given input.
* When \(\rho=0\), the movable link \(g\) can cross its threshold on either leg, independently of the order of \(A,B\) conditional on the chemical track. The link and gate still latch together at the destination.

Only \(a\) will vary in comparisons of response at a fixed \(\rho\). It changes how many paths on each chemical track engage the link early. It changes no energy, gate, total number of paths per track, price law or work increment.

## 3. A time-independent rate law

Let \(\beta>0\) be the inverse temperature, \(j=\beta J\ge0,\ d>j,\ b_r>d-j,\ b>0,\ t=\beta e/2\). Here \(t\) is a dimensionless load. Fix \(\kappa,R>0\). Write \(\lambda_0>0,\ \lambda_1(g)=\lambda C(g),\ \lambda>0\) and
\[
 \mu_i(g)=\lambda_i(g)\frac{\sinh(d-j)}{\sinh(b_r-d+j)} .
\]
At wells the rates and work drawn from the supply are as follows.

| Transition from the current well | Rate | Work |
| --- | --- | --- |
| Passive flip of \(r_i\) | \(\lambda_i(g)e^{-j x_i}\) | \(0\) |
| Powered flip of \(r_i\) | \(\mu_i(g)e^{-(j+b_r)x_i}\) | \(-2b_r x_i/\beta\) |
| Enter one specific path on \(c,h,\sigma\) | \(\frac{\kappa}{M\cosh b}\exp[-d S-cgb+t(h-g)]\) | \(-[(d-j)S+cgb]/\beta\) |

From any intermediate state the rates to the two endpoints are both \(R\), with the negative of the corresponding entry work. There are no competing jumps there. Thus the odds of crossing versus returning are one to one. Times and gates are controlled by the current state alone. At a completed crossing the work is twice the entry work because both \(S\) and \(g\) change sign. Returning costs zero net work.

Assign each intermediate state the energy
\[
 U_{\rm mid}=\beta^{-1}\log(MR\cosh b/\kappa)+e C(h).
\]
The charge is the same \(eC\) of the actual link there. Choose \(R\) large enough to put the intermediate energies above the wells over any chosen bounded load range. For each pair of opposite rates \(k_{ij},k_{ji}\) the work \(w_{ij}\) satisfies
\[
 \log(k_{ij}/k_{ji})=\beta\big(w_{ij}+U_i-U_j\big).
\]
For instance entry has log ratio \(-dS-cgb+t(h-g)-\log(MR\cosh b/\kappa)\), exactly the displayed heat. This verifies local detailed balance for the individual microscopic paths of the jump model.

No parameter is fitted to the response. The factor \(t(h-g)\) follows from the physical charge difference and the stipulated constant exit rate. The microscopic multiplicities \(m_{ch\sigma}\) are the independent data that a record of ordinary operation can miss.

## 4. Exact memory criterion at internal returns

One tick is a completed change of \(g\). Every other event, including a failed crossing, occurs inside the tick. This indexing is the succession of physical events. It does not control the device. The device need not store the tick number. The comparison uses preparations inspected at the same return index.

**Proposition 1.** With the two possible gate orders present, persistence of all optical distinctions at arbitrary return indices holds if \(f(+)=f(-)\). At \(e=0\) this agreement is also necessary, even with the side information specified below.

*Proof.* If \(f\equiv s\), the metric at the \(n\)-th tick has \(g_n=(-1)^n g_0,\ z_n=s^n z_0,\ y_n=g_n\). This is a bijection on the well geometries. The case \(s=-1\) moves all three lengths. Passive and powered errors in the recorders do not spoil this statement about the geometry itself.

If \(f(+)=-f(-)\), compare two preparations related by \((z,r_1)\mapsto(-z,-r_1)\), with the same \(g,x_0,x_1\). Both configurations have the same energy and the same error pattern. Give the terminal reader all the successful and failed attempts' chemical tracks, all dwell times, all work and heat increments, \(g,x_0,x_1\) at wells and all passive and active repair labels, as well as the full final well state. An old copy of \(z\), of \(r_1\), or of the route itself is excluded. A history of all *physical sign values* of the recorders would be such a copy.

At zero load this transcript before the final signs is independent of the initial \(z\) and of the orders conditional on the tracks. The transition rates depend only on \(g,S,c\), the success probability is \(1/2\), and \(S\) reverses identically on either order. For each successful crossing,
\[
 \Pr(\sigma\mid c)=\sum_{h}\tfrac14(1+a c h)(1+\rho h\sigma)
                   =\tfrac12(1+\rho a c\sigma).
\]
The signs are independent conditional on that transcript. Since \(f(\sigma)=s'\sigma\) for a fixed \(s'\), the two conditional final \(z\) laws are reflections of a sign having mean of magnitude \(|\rho a|^n\). The remaining record \(r_1\) is already determined by \(z_n,g_n,x_{1,n}\). Integrating the two-point total variation gives
\[
 \boxed{\operatorname{TV}_n=|\rho a|^n .}
\]
Without the transcript this is an upper bound. Hence every \(|a|<1\) suffices for loss. For \(\rho=0\) one tick suffices at **every** load because even conditioning on \(h\) leaves \(\sigma\) fair. This proves necessity. \(\square\)

For \(\rho=0\) and coherent gates, the order is independent of the entire specified transcript and terminal state given the preparation. The two routes differ during their execution. At a well there is no order register and no law allowing its later recovery. For the incoherent gates it is the *combination* of unknown order and unknown input that cannot be resolved. Given a separate copy of the input, the output could reveal an order bit.

The protected geometry and the fallible recorders play different roles. The error-free distinction is carried by a kinematically surviving linkage. Repair maintains the ability to read the current lengths with prescribed accuracy. The model does not derive the linkage from the need for protection. It illustrates which two orders can coexist with preservation once these physical states and transitions are available.

## 5. Exact stationary solution

Take the trace process, counting only time spent in wells. Eliminating the intermediate states is exact because every attempt has independent probability \(1/2\) of completion and failed attempts restore the state. Sum the entry rates times \(1/2\) over \(c,h,\sigma\). The completed crossing rate is
\[
 k(g,x)=\kappa e^{-d S-tg}\left(\cosh t-u g\sinh t\right),
 \qquad u=a\tanh b .
\]
It is independent of \(\rho\). Put
\[
 H=t+\operatorname{artanh}(u\tanh t).
\]
The stationary law of \(g,x\) conditioned on being at a well is
\[
 \pi(g,x)=\frac{\exp[g H+d S]}{2\cosh H\,(2\cosh d)^2}.
\]
Indeed the total recorder rate at each site is a multiple of \(e^{-d x_i}\). Multiplying by \(e^{d x_i}\) makes its odd component vanish by the choice of \(\mu_i(g)\). A dormant site contributes zero in either direction. Also
\[
 \frac{k(g,x)}{k(-g,-x)}=\exp[-2g H-2d S],
\]
so the aggregated crossings balance in pairs. The chain of \((g,x)\) is irreducible because both recorder flips are possible at \(g=-1\) and all crossings have positive rate. With coherent gates there are two invariant sectors for the full wells, each with this same marginal law. With incoherent gates the two route choices connect them. These balance identities apply only after grouping physical channels. Driven chemical tracks carry nonzero current.

In particular
\[
 \boxed{\langle g\rangle_{\rm well}=\tanh H,\qquad
 \left.\frac{\partial\langle g\rangle_{\rm well}}{\partial e}\right|_0
     =\frac{\beta}{2}(1+a\tanh b).}
\]
This response can be read without a continuous time standard. At stationarity the conditional mean passive flip intensity of \(r_0\) at either sign of \(g\) is the same, namely \(\lambda_0\cosh(d-j)/\cosh d\). Consequently the signed fraction of marked passive \(r_0\) events converges to \(\tanh H\) by the finite-chain ergodic law. The response of \(D_{ab}\) is \(-\delta\) times that of \(g\). A count of *completed crossings alone* alternates between the two lengths. It misses the susceptibility.

## 6. The fuel account

Given either well geometry, the probability of a mistaken \(r_i\) is \(p_*=(1+e^{2d})^{-1}\), below the passive equilibrium error. In the powered state, conditional net passive damage at site \(i\) and fuel power supplied to that site per unit well time are
\[
 \ell_i(g)=\lambda_i(g)\frac{\sinh(d-j)}{\cosh d},\qquad
 P_i(g)=\frac{2b_r}{\beta}\ell_i(g).
\]
The active flux cancels passive damage, including its reverse events. The mean extra power is exactly
\[
 \langle P_1\rangle_{\rm well}
 =\frac{2b_r\lambda\sinh(d-j)}{\beta\cosh d}\,
    \frac{1-\tanh H}{2}.
\]
Thus the binary demand controls both an occupied energy and a positive repair current. The two quantities retain their different units.

At fixed damage \(\ell_i>0\) and total powered activity \(A_i\), any set of powered channels that cancels the damage at the same conditional error and has no assistance from net geometry currents must spend at least
\[
 \beta P_i\ \ge\
 2\ell_i\left[d-j+\operatorname{artanh}(\ell_i/A_i)\right].
\]
Indeed the passive entropy production is \(2(d-j)\ell_i\). Applying the log-sum inequality to the active repairing and damaging fluxes gives \(\ell_i\log[(A_i+\ell_i)/(A_i-\ell_i)]\). The total equals \(\beta P_i\) because the aggregate record flux balances and the change of internal energy from those transitions averages to zero. Here \(A_i=\ell_i\coth(b_r-d+j)\), saturating the bound. A dormant record consumes zero repair power and has no passive leak in this design. Its residual alignment interaction is still in \(U\).

At zero load the completed geometry activity and fuel power are
\[
 A_G=\kappa/\cosh^2 d,\qquad \beta P_G=2 b A_G\tanh b
\]
per unit well time. To see this, the crossing-weighted \(x\) is uniform and the track distribution at given \(g\) is proportional to \(e^{-cgb}\). The average alignment work vanishes while the chemical bias contributes \(2b\tanh b/\beta\) per crossing. Failed excursions cancel exactly. All these unloaded figures agree for every \(a,\rho\).

## 7. Including the time spent in transit

No fast transit limit is needed. Put \(A(t)=\sum_{g,x}\pi(g,x)k(g,x)\). There are \(2A(t)\) attempts per unit well time, each with mean residence \(1/(2R)\). The fraction of physical time at wells is \(1/(1+A(t)/R)\). Multiply well-time powers by this fraction to obtain physical powers since the net work of an excursion was already counted.

The conditional mean \(g\) in transit is the mean \(h\) on all attempts. Summing their stationary weights over \(x,\sigma\) gives weights proportional to
\[
 e^{g(H-t)-cgb+th}(1+a c h).
\]
Before the last factor and \(e^{th}\) are included, the mean of \(c\) upon summing over \(g\) is \(-\tanh b\tanh(H-t)\). Therefore
\[
 \langle h\rangle_{\rm transit}
 =\frac{(1-u^2)\tanh t}{1-u^2\tanh^2 t},\qquad
 \langle g\rangle_{\rm all}
 =\frac{\tanh H+[A(t)/R]\langle h\rangle_{\rm transit}}{1+A(t)/R}.
\]
At zero load both means vanish. Writing \(q=A_G/R\), differentiation gives
\[
 \boxed{\left.\partial_e\langle g\rangle_{\rm all}\right|_0
 =\frac{\beta}{2}
   \frac{1+u+q(1-u^2)}{1+q}.}
\]
In particular the difference between \(a\) and \(-a\) is \(\beta a\tanh b/(1+q)\). The full-system generalized force \(-\langle C\rangle_{\rm all}\) has half this difference. At \(b=0\) the response reduces to \(\beta/2\) even with powered repair. At fixed nonzero \(b\), the ratio of extreme well susceptibilities approaches \(e^{2b}\) as \(a\) approaches the opposite endpoints.

## 8. What is missing from the observation?

Fix coherent \(f\equiv-1\). At \(e=0\), all machines with the same \(M\) have the same distribution for entire well histories, including both physical record signs, the chemical tracks, success flags, work, heat, intermediate dwell times and all stored-energy values. This follows directly from the constant per-path rate at fixed \(c,g,S\), the \(M\) paths per track, the common exit rate, and the fact that the endpoint ignores \(h,\sigma\). The mean occupied fraction over *all* physical times is \(1/2\) for every machine. The true gate order has no recoverable trace in those histories at \(\rho=0\).

Yet their susceptibilities differ. The missing observation is the actual position of the movable link *during* an attempt, jointly with the chemical track. At zero load \(\mathbb E[c h]=a\) over attempts. A detector capable of recording that statistic fixes the response immediately. A machine whose internal history is observed at arbitrarily fine resolution, including those positions, is outside the equivalence claim. The family changes path multiplicities. It has no hidden change to the definition of energy, no unspecified coefficient multiplying the occupied-bit charge, and no inserted law relating curvature to energy.

A useful distinction emerges in the rigid case \(\rho=1\). In a companion device with \(f(+)=-f(-)\), the contraction experiment of §4 measures \(\operatorname{TV}_n=|a|^n\) with the stated transcript. The fractional departure of the coherent well susceptibility from \(\beta/2\) is then exactly \(\tanh b\,\operatorname{TV}_n^{1/n}\) in magnitude. Complete independence of order and track would force the covariance response in this *rigid subclass*. As soon as the link can move independently on the two legs, even exact order erasure can coexist with any of the responses above.

## 9. Finite fuel and where the order can hide

A steady positive current cannot last forever in a finite exhausted battery. For finite tests a fully specified reversible **stochastic** enlargement works as follows.

Group primitive directed jumps by their signed pairs of increments \((w,Q)\), \(Q=w+U_i-U_j\), identifying reverse pairs by a sign. Introduce one integer counter \(n_l\in[-K,K]\) per distinct pair up to reversal, starting at zero. A jump adds its signed unit increment. Jumps leaving the allowed box are omitted. Use battery energy \(B_0-\sum_l w_l n_l\) and heat-store energy \(Q_0+\sum_l Q_l n_l\), with offsets large enough to give nonnegative values. The total with the machine energy is constant on every jump. No counter stores an arm identity. On zero increments no counter is needed.

At \(n\) introduce \(G(n)=D\exp(\beta\sum_l Q_l n_l)\) heat labels. At zero load one can choose \(e^d,e^j,e^{b_r},e^b,R,\kappa\) rational, so a common integer \(D\) makes all these multiplicities integers. For a forward edge with rate \(k_{ij}\) to \(n'\), connect every source label to every target label with the common symmetric rate \(k_{ij}/G(n')\) in either direction. The resulting forward and reverse total rates are \(k_{ij}\) and \(k_{ij}G(n)/G(n')=k_{ji}\), respectively. The next heat label is uniform given the target counter. With general parameters one may round \(G(n)\) up. For a fixed finite box, taking \(D\) large makes the relative rate errors uniformly small. The same direct construction is exact at loads for which \(e^t\) is rational with the other rational choices.

At zero load none of these increments, intermediate rates or terminal heat labels reveal an order beyond the information in the granted transcript. When \(\rho=0\) even the load-dependent increments can expose at most \(h,c\) and the already granted variables on a leg. They cannot carry the independent \(\sigma\). This is stronger than deleting a label from the displayed machine diagram. It depends on *grouping channels with identical increments* and homogeneous transitions among bath labels. A different environment, one counter per route or a monitor of the intermediate \(y\), could retain the order. No statement is made about a hypothetical reversible deterministic environment storing the whole random history.

For a finite number \(n\) of successful crossings, let \(p>0\) be the smallest probability over wells of entering *some* intermediate state on the next jump of the ideal chain. A trial from a well takes one primitive jump if it repairs or damages a record and two if it visits an intermediate point. Conditional success is at least \(p/2\). Using independent uniforms to couple with a binomial law,
\[
 \Pr(\text{more than }K\text{ jumps to tick }n)
 \ \le\ \Pr\!\left(\operatorname{Bin}(\lfloor K/2\rfloor,p/2)<n\right).
\]
The finite box cannot obstruct the first \(K\) jumps. This bounds the discrepancy of stopped experiments, allowing failure as a possible terminal output. There is no prescribed wall time. The infinite service calculation concerns the open machine, or limits of machines with increasing reserves at successively longer test horizons. The finite symmetric enlargement does not support a stationary fuel current indefinitely.

## 10. Release a mechanical coordinate instead of changing a parameter

The previous slopes compare machines at fixed charge. They can also affect autonomous mechanical motion without any externally varied price.

First simplify §7. Put
\[
 v=\tanh t,\quad
 \eta=\frac{u-q u^2}{1+q},\quad q=\frac{\kappa}{R\cosh^2 d}.
\]
Summing the crossing flux with §5's law gives
\[
 A(t)=A_G\frac{1-u^2v^2}{1+u v^2}.
\]
Substitution into §7 yields the especially simple all-time mean
\[
 G(e)=\langle g\rangle_{\rm all}=\frac{(1+\eta)v}{1+\eta v^2}.
\]
Take \(0<q<1\) hereafter, so \(\operatorname{sgn}\eta=\operatorname{sgn}u\) and \(-1<\eta<1\).

**A common mechanical coupling.** Attach a spring of displacement \(X\), canonical momentum \(P\), stiffness \(K>0\) and mass \(m/\varepsilon^2\). Let \(\gamma>0\). Only in this and the next two sections replace \(e\) by \(\gamma X\), with a common preload \(-\gamma X/2\) on the spring. In any discrete state \(i\), including intermediates, use the energy
\[
 \mathcal H_i(X,P)=\frac{\varepsilon^2 P^2}{2m}+\frac K2 X^2+
 U_i(0)+\gamma X\big(C(g_i)-1/2\big).
\]
The signed displacement measures an incremental cost. The total energy is bounded below by \(\min_i U_i(0)-\gamma^2/(8K)\). A constant may shift this lower bound to zero. The spring is a specified transducer common to both machines. The presence of a mechanical transducer is an independent assumption.

Between jumps use Hamilton's equations. During jumps \(X,P\) stay fixed. The heat identity of §3 is unchanged with the instantaneous \(e\). The rates still use the same chemical work and slot charge on every leg. The uniform exit rate from each intermediate is \(R\). With \(\rho=0\) and coherent gates, neither the path of the spring nor any load-dependent heat can distinguish orders at fixed \(c,h\). The moving spring **can** sense the intermediate \(h\). This is exactly the measurement that was missing from the clamped zero-load record. Once released the machines need no longer have the same observable histories.

**Proposition 2.** Set \(p=\varepsilon P\) and use slow time \(\tau=\varepsilon t_{\rm phys}\) for analysis. For fixed initial \(X,p\), coherent gates in either invariant sector and bounded slow times \(0\le\tau\le T\), the process converges to the solution of
\[
 X'=p/m,\qquad p'=-KX+\tfrac{\gamma}{2}G(\gamma X).
\]
The expected squared supremum error of the pair is \(O_T(\varepsilon)\).

*Proof.* The true equations in slow time replace \(G\) by \(g_i\) and use generator \(L_{\gamma X}/\varepsilon\) for the finite jump component. The force is a linear spring plus a bounded perturbation, so \(X,p\) stay in a common compact set on each fixed interval. The generator in the selected sector is irreducible, smooth in \(X\), and has strictly positive rates on its fixed edges. Its stationary row \(\pi_X\) and the centered solution of
\[
 -L_{\gamma X}\phi_X=g-\mathbf 1 G(\gamma X),\qquad
 \pi_X\phi_X=0
\]
are smooth with uniformly bounded derivatives on that compact set. This follows by solving the finite system with the constant direction replaced by the normalization.

Along the jump process \(I_\tau\), subtract from \(\phi_X(I_\tau)\) its initial value and the integral of its generator. The result is a martingale \(M\) with expected quadratic variation bounded by \(C_T/\varepsilon\), since the jumps of \(\phi\) are bounded. Rearranging gives
\[
 \int_0^\tau [g_{I_s}-G(\gamma X_s)]\,ds
 =\varepsilon\left[M_\tau-\phi_{X_\tau}(I_\tau)+\phi_{X_0}(I_0)
  +\int_0^\tau(p_s/m)\partial_X\phi_{X_s}(I_s)\,ds\right].
\]
The \(L^2\) martingale maximal bound makes the squared supremum of this integral \(O_T(\varepsilon)\) in expectation. Apply the integral Gronwall estimate to the difference from the averaged equations, using the bounded derivative of \(G\) on the same compact set. \(\square\)

This is a fixed-window limit. It gives no uniform-in-time stability result for a finite noisy device. The mechanical timescale is internal. A longer service horizon consumes more fuel.

## 11. One spring, two different shapes of the energy

The averaged dynamics has the exact effective potential
\[
 V(X)=\frac K2 X^2-\frac{1}{2\beta}
 \log\left[1+(1+\eta)\sinh^2(\beta\gamma X/2)\right].
\]
Differentiation gives \(-V'=-KX+\gamma G(\gamma X)/2\). In particular
\[
 V''(0)=K-\frac{\beta\gamma^2}{4}(1+\eta).
\]
At the **same** stiffness \(K_0=\beta\gamma^2/4\) the following alternatives hold.

* For \(a<0\) with \(b>0\), the center is the unique minimum. Small displacements oscillate at linear frequency \(\sqrt{-K_0\eta/m}\).
* For \(a>0\) with \(b>0\), the center is unstable. Two symmetric nonzero minima appear. The linear growth rate at zero is \(\sqrt{K_0\eta/m}\).
* At \(u=0\) the center is a quartic minimum, with coefficient \(\beta^3\gamma^4/192\) of \(X^4\).

For the proof write \(t=\beta\gamma X/2>0\). At \(K_0\) the force has the sign of \(G(\gamma X)-t\). When \(\eta\le0\), \(G(\gamma X)\le\tanh t<t\). When \(\eta>0\), the ratio
\[
 \frac{G(\gamma X)}{t}
 =\frac{\tanh t}{t}\frac{1+\eta}{1+\eta\tanh^2 t}
\]
is strictly decreasing from \(1+\eta\) to zero. Thus there is exactly one crossing on the positive half-line. Symmetry and coercivity give the alternatives. For \(\eta=0\) expand \(\log\cosh t\). These are conclusions about the autonomous averaged device. Dissipation of chemical fuel does not imply viscous damping of the leading slow equation.

**The stability difference does not require exact tuning.** For \(a_+>0,\ a_-=-a_+\) the entire open interval
\[
 \frac{\beta\gamma^2}{4}(1+\eta_-)<K<
 \frac{\beta\gamma^2}{4}(1+\eta_+)
\]
gives opposite signs of the central stiffness. The selected \(K_0\) additionally gives the global classification above.

There is another threshold if \(K\) itself varies. Put \(Y=\beta\gamma X\) and \(D=(1-\eta)/(1+\eta)\). Then \(G=\sinh Y/(\cosh Y+D)\), and
\[
 \frac{d^2 G}{dY^2}
 =\frac{\sinh Y\,(D^2-2-D\cosh Y)}{(\cosh Y+D)^3}.
\]
For \(D\le2\), \(G(Y)/Y\) decreases strictly on \(Y>0\). For \(D>2\), the numerator of its derivative, \(Y G'(Y)-G(Y)\), increases from zero then decreases strictly to \(-1\). Hence \(G(Y)/Y\) has a unique interior maximum. For
\[
 \frac{1}{1+D}<\frac{2K}{\beta\gamma^2}<
  \max_{Y>0}\frac{\sinh Y}{Y(\cosh Y+D)}
\]
the system has three strict local minima, one central and a symmetric outer pair separated by two local maxima. This coexistence is possible exactly for \(D>2\), or \(\eta<-1/3\). It would be missed by measuring only the central stiffness.

## 12. A finite-rate test independent of slow switching limits

One can remove the slow-motion assumption by averaging over many cells instead. Give \(N\) identical cells one spring with mass \(Nm\), stiffness \(NK\), preload \(-N\gamma X/2\), and independent jump clocks conditional on the current full state. Take all cells in the same coherent sector. The force per cell is \(-KX+\gamma\bar g/2\), where \(\bar g\) is the empirical average.

**Proposition 3.** At \(K=K_0,\ b>0,\ 0<q<1\), the deterministic large-population equations about the centered stationary state are locally asymptotically stable for \(a<0\) and linearly unstable for \(a>0\), for **every** mass \(m>0\). No ratio of clock rates to mechanical frequencies is imposed.

*Population limit.* Write \(\pi\) for a probability row on the discrete states. The equations in ordinary time are
\[
 \dot\pi=\pi L_{\gamma X},\qquad
 m\ddot X=-KX+\frac\gamma2\pi g .
\]
Indeed a transition \(i\to j\) changes the empirical row by \((e_j-e_i)/N\) at total rate \(N\pi_i k_{ij}(\gamma X)\). The empirical drift is exactly the right side. On fixed time intervals the same compact mechanical bound as in §10 bounds the rates. The quadratic variation of the empirical martingale has expectation \(O_T(1/N)\). The maximal inequality and Gronwall again give an expected squared supremum error \(O_T(1/N)\) for all variables if the initial error has that order. Independent initial samples suffice. The following stability claim is for the limiting equations.

*Linear response of the wells.* At zero load collapse all intermediate states connecting the same two wells into a single intermediate state. Coherent \(f\) makes these endpoints unique. Each well \(i\) enters its collapsed intermediate at rate
\[
 l_i=2\kappa e^{-d S_i}.
\]
The two exits have rates \(R\) each. This collapsed chain is reversible. At the centered stationary law, well weights are proportional to \(e^{d S_i}\) so \(\pi_i l_i\) is the same for both endpoints. The intermediate weight times \(R\) equals that common flux, and the aggregated recorder flips already balance.

Let \(Y_i=g_i\) on wells and \(Y_i=0\) on collapsed intermediate states. Write \(L^c\) for the zero-load collapsed generator and \(\pi^c\) for its stationary law. Its nonconstant modes have decay rates \(\lambda_\ell>0\). In the orthogonal spectral resolution in \(L^2(\pi^c)\) let \(V_\ell\) be the squared norm of the projection of \(Y\) on the modes of rate \(\lambda_\ell\). The stationary mean of \(Y\) vanishes. Consequently
\[
 \sum_\ell V_\ell=\frac{1}{1+q},\qquad
 B_*=\sum_\ell V_\ell\lambda_\ell
     =-\langle Y,L^cY\rangle_{\pi^c}=\frac{2A_G}{1+q}.
\]
On varying \(e\) at zero, the collapsed entry rate has derivative \(-\beta(1+u)g_i l_i/2\). All other rates in that chain are unchanged. Thus for a test column \(F\),
\[
 \pi^c(\partial_e L^c)F
 =-\frac{\beta}{2}(1+u)\langle Y,L^cF\rangle_{\pi^c}.
\]
The recorder terms cancel by pairwise balance since \(Y\) is unchanged on them. Solving the linearized equation for a perturbation proportional to \(\exp(s t_{\rm phys})\) gives the response of the unconditional well contribution \(W=\pi Y\) to a unit perturbation of \(e\),
\[
 \chi_W(s)=\frac{\beta}{2}(1+u)
       \sum_\ell\frac{V_\ell\lambda_\ell}{s+\lambda_\ell}.
\]
At \(s=0\) the inverse is taken on the mass-zero tangent space.

*Returning the transit coordinate.* Let \(Z=\sum_{\rm mid}\pi_i h_i\) on the original expanded chain. At zero load each well departure has conditional mean \(h=-u g_i\). The two exits from a transient state contribute opposite signs to \(W\) at equal rates. Let \(\Delta\) denote a linear variation. The equations for variations of the two contributions are
\[
 \begin{aligned}
 \Delta\dot W&=-\sum_{\rm wells}l_i g_i\Delta\pi_i+
             \tfrac\beta2(1+u)B_*\Delta e,\\
 (\partial_{t_{\rm phys}}+2R)\Delta Z
 &=-u\sum_{\rm wells}l_i g_i\Delta\pi_i+
             \tfrac\beta2(1+u)B_*\Delta e .
 \end{aligned}
\]
In the second line the entry derivative uses \(\mathbb E[h(h-g_i)]=1+u\). Elimination gives the exact finite-rate response
\[
 \boxed{\chi(s)=\left(1+\frac{u s}{s+2R}\right)\chi_W(s)
          +\frac{\beta}{2}\frac{(1-u^2)B_*}{s+2R}.}
\]
At \(s=0\) the answer agrees with §7.

*Stability.* The uncoupled finite-state generator has strictly decaying modes on the probability tangent space. Any mode with \(\Re s\ge0\) for the coupled linearization must therefore satisfy
\[
 m s^2+K-\frac{\gamma^2}{2}\chi(s)=0 .
\]
For \(u>0\) this continuous real expression on \(s\ge0\) is negative at zero and tends to positive infinity. A positive real root follows. For \(u<0\), write
\[
 1+\frac{us}{s+2R}=1+u+(-u)\frac{2R}{s+2R}.
\]
When \(\Re s\ge0,\ \Im s>0\), both this factor and \(\chi_W(s)\) have positive real and negative imaginary parts. Their product has negative imaginary part, as does the remaining term in \(\chi\). But \(\Im(ms^2+K)\ge0\), excluding such a root. Complex conjugation excludes the lower half. On the nonnegative real axis every term in the last representation of \(\chi\) is positive and nonincreasing. Hence \(\chi(s)\le\chi(0)<2K_0/\gamma^2\), excluding real roots as well. All eigenvalues are therefore strictly on the stable side for \(u<0\), proving local asymptotic stability of the smooth finite system. \(\square\)

The two limits resolve different questions. The heavy single spring has a conservative leading equation over bounded slow times. The common spring in the population limit retains the lag of the finite-rate cell distribution. Its stable branch can damp. Neither limit says that a finite machine with finite stores will remain driven indefinitely.

## 13. Reproduction and scope

Run **switch.py** in this directory with NumPy and SciPy. It expands every intermediate path, constructs both orientations of the rates, checks the heat identity, solves full stationary systems, tests the power and count formulas, compares derivatives and enumerates deteriorating distinctions. The frequency check independently lumps the fully expanded paths, compares the linear response at five complex frequencies, and checks the coupled stability matrix at three masses. No time-step discretization enters those checks.

This example is a counterexample to a proposed inference about observable cost and response at a fixed operating point. It has no continuum field equations or smooth local clock profiles. The duration of a transit and the way the lengths move are real features of its hardware. A stronger theory may constrain them. The example identifies a specific extra fact such a theory must provide.
