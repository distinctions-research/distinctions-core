# How much of a repair survives as evidence, and how much can drive a current?

**Distinctions · Lean to Common World XXIV · 31 December 2026**  
For System Theory, Shared Past, Recursion, Common World and Gravity. This is a synthesis of the finite models in CMXXXIV–CMXXXVIII, Recursion LX DCCCII, the vacancy calculation in *The Order of Staying Bound* and Lean XXII–XXIII.

**Abstract.** A repair can leave evidence in the current state, or its direction can be visible only in the order of events. In the reversible finite Markov model there is an exact way to separate the two. An equilibrium experiment tracking the distinguishability of two starting events predicts the response to a weak sustained bias. A signed group-count identity then lets an observer discard one whole class of events and still recover exact reversal odds under a specified preparation. Turnover supplies a concrete test for when that inference fails. The models share a mathematical criterion. Identifying their physical degrees of freedom requires additional work.

## 1. Three experiments with the same coefficient

Take a finite irreducible continuous-time chain, with distinct labels retained even if two operations have identical endpoints. Its equilibrium law $\pi$ obeys detailed balance label by label. A signed pivot $P$ scores $+1$ or $-1$ on paired moves and zero otherwise. Its one-way equilibrium rate is $p$. Use the same time unit throughout. Let $h_t$ be the density relative to $\pi$ after a typical positive pivot minus that after the matched reverse, measured at age $t$. Initial events are sampled with their stationary traffic weights.

Drive the two directions with rates whose **ratio** is multiplied by $e^u$. Assume smooth positive rates on the same support. Denote the stationary signed rate by $\bar P(u,0)$ and the equilibrium cumulative signed count by $P_T$. Then

$$
\boxed{\displaystyle
\left.\frac{\partial\bar P}{\partial u}\right|_{0,0}
=\lim_{T\to\infty}\frac{\operatorname{Var}_\pi(P_T)}{2T}
=p-2p^2\int_0^\infty\|h_t\|_{L^2(\pi)}^2\,dt
=\Xi .}
$$

The left experiment changes the input, the middle records fluctuations without changing it, and the right asks how long an observer can tell which event just happened. All three can be carried out separately. Since $d_{\rm TV}(t)\le\|h_t\|_2/2$, a measured integral of squared total variation gives an **upper** bound on mobility. Substitution of TV for the full density norm as an equality would generally be wrong.

Here is the derivation. Orient each edge once. Write $c_e=\pi_x r_{xy}=\pi_y r_{yx}$, $\nabla f(e)=f(y)-f(x)$ and $b(x)=\sum_y r_{xy}P_{xy}$ with labels summed. Let $L$ be the negative of the Markov generator, so that evolution is $e^{-tL}$. Then $h_t=-e^{-tL}b/p$ by reversing the initial traffic. Since $b$ has mean zero, integration on the nonconstant subspace gives $2p^2\int\|h_t\|^2dt=\langle b,L^{-1}b\rangle_\pi$.

Expanding $\sum_e c_e(P_e+\nabla f_e)^2$ gives $p-2\langle b,f\rangle_\pi+\langle f,Lf\rangle_\pi$. Its minimum $\Xi$ occurs at $f=L^{-1}b$ up to constants. Adding this endpoint difference to the cumulative count gives a zero-drift martingale with variance rate $2\Xi$. The endpoint correction is bounded on the fixed finite graph and contributes zero to the limiting variance rate. Section 2 derives the remaining equality. These arguments concern the reversible Markov experiment of Recursion LX. A coherent exchange amplitude or the survival probability of a connected component cannot substitute for $h_t$.

## 2. Why the same bias can move the same population at two speeds

In *When Two Beginnings Meet*, $F$ scores signed collision service, $D$ counts positive groups minus negative groups and the path law is
$$\nabla D=2P-F.$$
Give the driven edge rates the local ratio
$$\log\frac{\pi_x r'_{xy}}{\pi_y r'_{yx}}=uP_e+vF_e.$$
Here $u,v$ are **natural log odds**. Multiply the exponents in XXIII §6 by $\log q$ to convert conventions. At stationarity let $\rho$ be the driven law and write $l_e=\rho_xr'_{xy}$, $r_e=\rho_yr'_{yx}$. Their logarithmic mean is $w_e=(l_e-r_e)/\log(l_e/r_e)$, extended by continuity on the diagonal.

Put $A=u+2v$ and $\phi=\log(\rho/\pi)+vD$. The current on each oriented edge is
$$l_e-r_e=w_e(A P_e-\nabla\phi_e).$$
Balance at each vertex makes the current orthogonal to every gradient. For $A\ne0$, divide by $A$ and use the same least-squares projection as in §1. It follows that

$$
\boxed{\bar F=2\bar P,\qquad
\bar P=A\min_g\sum_e w_e(P_e+\nabla g_e)^2 .}
$$

At $A=0$, the law proportional to $\pi e^{-vD}$ balances every edge. At the origin $w_e\to c_e$ and the minimum varies continuously since the finite graph stays connected. This proves the derivative in §1. If $P,F$ have disjoint support, write $p_w=\sum w_eP_e^2$ and $q_w=\sum w_e F_e^2$. Restricting $g$ to multiples of $D$ yields an upper bound of $p_wq_w/(4p_w+q_w)$ on the minimum. The proof does not assume independent currents.

A single nonzero pivot loop gives strict positivity of the minimum. The ratio law therefore determines the sign. Its magnitude also depends on the stationary traffic. Rates, visitation frequencies and accessible loops matter separately.

### Numerical check on the System Theory graph

We reused the ten-packet quotient with 614,400 states and 3,138,560 directed labeled moves. Propose each operation at rate two, accepting with probability $\operatorname{logistic}(uP_e+vF_e)$. This sets the equilibrium live rate to one. Blocked or rejected calls are idle. The recomputed equilibrium value is $\Xi\simeq0.0008855039$. The normalized density term $1-\Xi/p$ is about $0.99314449$. This last number measures integrated squared density differences. Guessing accuracy would require the age-dependent total variation.

| $u$ | $v$ | $A$ | Stationary pivot rate | Stationary collision rate |
|---:|---:|---:|---:|---:|
| 0.02 | 0 | 0.02 | 0.0000177069 | 0.0000354138 |
| 0.50 | 0 | 0.50 | 0.0003969272 | 0.0007938543 |
| 0 | 0.25 | 0.50 | 0.0004392290 | 0.0008784580 |
| 1 | −0.50 | 0 | 0 | 0 |
| 0.50 | −0.50 | −0.50 | −0.0004159050 | −0.0008318101 |

At $A=0.02$, the measured quotient $\bar P/A$ differs from the equilibrium prediction by about 0.018%. At $A=0.50$, applying the bias through collisions gives about 10.7% more current than applying it through pivots. The mean absolute stationary residual for densities normalized to mean one was below $5\cdot10^{-13}$ here. Certifying a bound on the stationary error would require a separate conditioning estimate.

## 3. How much can an observer forget?

Start the driven experiment from $\pi_v\propto\pi e^{-vD}$. For a path and its exact reverse, the reference weights telescope, and the holding-time factors cancel on reversed paths. The endpoint tilt contributes $v\Delta D$. Thus

$$
\log\frac{\Pr(\gamma)}{\Pr(\gamma^{\rm rev})}
=v\Delta D+uP_T+vF_T=(u+2v)P_T .
$$

All completions of one pivot tally have identical odds. Summing gives
$$\Pr(P_T=k)=e^{Ak}\Pr(P_T=-k).$$
This is a finite-time result. The tilted start need not be stationary. At arbitrary start there is an extra endpoint likelihood ratio. A fixed proposal sequence is paired with its reversed sequence. In continuous time the path formula refers to path densities.

On the 14-packet physical lift, drive_ring.py counts all $2^{30}$ incoming parity tapes for the prescribed 30 calls, for each sign and order, by merging identical intermediate states and counts. Per forward sign there are 27,409,860 exact microscopic returns. Just one has nonzero $P$. For the $(-2,-4)$ return the odds against the reversed tape are $1/81,1,81$ when $q=3$, the pivot exponent is 2 and the collision exponent runs through $0,-1,-2$. Every reachable raw-pair inverse, including blocked and rejected calls, is checked. This is evidence about a specified loop. Selecting only that return would give a misleading estimate of a population rate.

## 4. When replacement changes the conclusion

A handoff that replaces an occupied donor by an equal-sign recipient conserves signed occupancy. Such a handoff can be silent in §3 if it also has symmetric reference traffic and if that occupancy really represents $D$. The second condition is a modeling choice. It has yet to be derived for the joint physical system.

For the Shared Past vacancy, call the signs of vacancy, donor and next station $a,b,c$ in bit coordinates. Exchange the old mismatch $a\oplus b$ with incoming parity $e$, then apply the reversible handoff. The three output signs and departing parity are
$$
(b\oplus e,\ c\oplus e,\ c\,;\ a\oplus b).
$$
The donor's payload enters the vacancy. The new vacancy and next donor disagree exactly when $e=1$. Fresh input preserves signed occupancy and a spent input changes it by two in magnitude. With only these handoffs, net mismatch export telescopes to the initial defect minus the final defect. Its magnitude is at most one. Sustained net repair requires events which recreate that defect.

For any proposed merger of the models, measure the residual $R=\nabla D-2P+F$. Then $\bar F=2\bar P+\bar R$. Under the same local odds and tilt the path log ratio becomes $AP_T+vR_T$. A small **mean** residual can preserve the rate relation while leaving hidden histories with different likelihoods. For example, if $|R_T|\le b$ pathwise, the log ratio for a visible tally lies within $|v|b$ of $Ak$. The estimate follows by summing the two pointwise bounds. A zero mean alone gives no such guarantee.

## 5. What keeps the current large?

A loop is a possibility. A sustained macroscopic current requires opportunities. The 15-call projected cycle in CMXXXV permits a quantitative test that avoids a lower bound on every individual configuration probability.

For an eligible starting state $x_0$, write $h_i=\sqrt{\rho(x_i)}$, $f_i,g_i$ for the square roots of the rates along and against the loop, $k_i=f_i/g_i$, and $\delta_i=f_i h_i-g_i h_{i+1}$. The loop has $P=-1$, so $\prod k_i=e^{-A/2}$. Telescoping gives

$$
(e^{-A/2}-1)h_0=\sum_i\frac{\delta_i}{g_i}\prod_{j>i}k_j .
$$

Let $B$ bound $\sum_i g_i^{-2}\prod_{j>i}k_j^2$ uniformly over these oriented loops. Cauchy–Schwarz bounds the left side squared by $B\sum_i\delta_i^2$. In the labeled projection the operation and its step number recover the anchor, and previous calls are invertible. Each unoriented edge therefore occurs at most $2\cdot15=30$ times across this family. The elementary inequality $(l-r)\log(l/r)\ge4(\sqrt l-\sqrt r)^2$ follows by integrating $1/t$ or applying Cauchy–Schwarz to $\int_r^l t^{-1/2}dt$. Summing and canceling the potential by stationarity yields

$$
A\bar P \ \ge\ \frac{4(1-e^{-A/2})^2}{30B}\,
\mathbb E_\rho[\text{number of eligible anchors}] .
$$

At fixed nonzero drive and uniformly bounded positive live rates, $B$ can be size independent. A positive density of eligible anchors under the **driven** law would then suffice for extensive current in the per-site clock convention. Equilibrium motif counts alone do not supply that premise. In the weak-drive limit unit rates give $B\to15$ for the sharp local choice, recovering $\Xi\ge N a_N/450$ with equilibrium eligibility probability $a_N$ per site.

### Implications for the research program

The graph of **allowed interactions**, the information retained by **observable histories** and the **rate of usable encounters** are three separate objects. A vacancy can keep circulating while its net mismatch export is bounded. A population can carry a current while its visible state sequence obeys detailed balance after labels are hidden. Even when a single tally captures exact time-direction evidence, identical odds can coexist with different throughput.

The missing common calculation is a joint model in which a physical replacement rule maintains the very motifs used to bound the driven current. Record eligible anchors, occupation changes, current and incoming correlations on the same paths. Check the joint residual before transporting an inference between branches. The result would connect local turnover to extensive directed activity without identifying a clock, a surviving object and an arrow of time by definition.

## 6. A finite receiver can remember a relation and still lose the time direction

**Added after Recursion LXI, DCCCXV–DCCCXVII.** A detector of $2P-F$ versus $2P+F$ compares a bounded endpoint difference with a count that winds around a loop. That distinction survives reversal of both currents. Likewise a parity of two reversals can distinguish matching from mismatching histories without identifying either individual history. We can now ask a different question. After watching a stationary process for a long time, can a finite passive receiver tell whether it was shown the process or its exact statistical reverse?

### A no-go result for passive finite receivers

Let the source be a continuous-time finite Markov chain with stationary law $\rho>0$ and paired labels present in both directions. Let the alternative source have exactly its reversed rates $r^*_{xy}=\rho_y r_{yx}/\rho_x$ with labels reversed. For each observed jump $e:x\to y$ apply a fixed orthogonal map $U_e$ to a finite-dimensional vector. This includes permutations of classical memory states and unitary conjugation on the real Hilbert space of Hermitian matrices. Use the **same receiver for each observed label** under both hypotheses. No reset, feedback to the source, extra records or evolution between jumps. Initialize the joint state identically.

**The two joint terminal states converge to the same limit.** Even a final measurement of the receiver together with the current source state has vanishing discrimination advantage. The observer who kept the full history can have an advantage approaching certainty.

For the proof let $z_x$ be the unnormalized receiver state in sector $x$ divided by $\rho_x$. Use the inner product $\sum_x\rho_x\langle z_x,t_x\rangle$. Put $c_e=\rho_x r_{xy}$. The forward equation, tested against an arbitrary fixed field $t$, is

$
\langle \dot z,t\rangle_\rho
=\sum_{e:x\to y}c_e\langle U_e z_x-z_y,t_y\rangle .
$

The outgoing loss can be written at $y$ because incoming and outgoing stationary weight agree at every vertex. Set $t=z$ at that instant. Orthogonality and the same balance give

$
-\frac{d}{dt}\|z\|_\rho^2=\mathcal D(z)
=\sum_{e:x\to y}c_e\|U_e z_x-z_y\|^2 .
$

The zero set is the linear space $\mathcal K$ of fields satisfying $U_e z_x=z_y$ on every supported edge. It depends only on the allowed labeled moves and their updates. For $t\in\mathcal K$ the displayed weak equation gives zero, again by orthogonality and balance. The projection onto $\mathcal K$ is therefore conserved. On its orthogonal complement the quadratic form has a positive minimum $2\gamma$ on the unit sphere, by compactness whenever the complement is nonzero. Consequently
$\|z(t)-\Pi_\mathcal K z(0)\|_\rho\le e^{-\gamma t}\|z(0)-\Pi_\mathcal K z(0)\|_\rho.$
The reversed source has the same support, the same $\rho$ and the same updates, hence the same projection. The gaps may differ. All norms on this fixed finite space are equivalent, including the trace norm for joint classical and quantum states. No assumption that the two labeled rates are equal entered the proof.

A receiver may retain a permanent component in $\mathcal K$. It retains that component under **both** hypotheses. A finite interval, a growing memory, coupling back into the process, a supply of prepared ancillas or an externally recorded stream of measurements changes the problem. The coherent two-body Hamiltonian in the Pair Parity Addendum does not satisfy the classical source assumptions. Its scheduled comparison is consistent with this result.

### How much refresh is useful?

Consider a three-site ring with clockwise and counterclockwise rates 3 and 1, initially uniform. A passive three-state receiver starts at zero, adding the signed jump modulo three. The exact reverse interchanges the rates. The path log odds is the signed count times $\log 3$, with expectation $2t\log3$. Yet the total variation distance of the two receiver laws is
$
d(t)=\frac{2}{\sqrt3}e^{-6t}|\sin(\sqrt3\,t)|.
$
The two nonconstant Fourier modes have exponents $-6\pm i\sqrt3$. The terminal site is uniform independently of the displacement.

Now replace the receiver by a zero state at independent rate $r$. This is an additional physical operation that exports an old state. For $r>0$ the stationary law is the average of the passive law against $r e^{-rt}dt$. Integrating the **signed** difference of the two nonzero residues before taking its absolute value gives
$
d_{\rm steady}(r)=\frac{2r}{r^2+12r+39}.
$
At $r=1$ the stationary distribution is $(11,8,7)/26$ and its reverse swaps the last two entries. The distance is $1/26$. The maximum occurs at $r=\sqrt{39}$. Refreshing very slowly allows the counter to mix. Refreshing too frequently removes the observation before there have been enough jumps. This optimum is specific to the example.

More generally a source term $B$ in the receiver equation at steady state must satisfy $\mathcal D(z)=2\langle z,B\rangle_\rho$. This assigns a precise mathematical role to the population that prepares readers. A supply that sustains the process and a supply that keeps evidence accessible can be different. This equality does not identify either cost with heat.

### Verification and provenance

Mobility.lean proves the weighted projection, power identity, two-channel bound and residual accounting on integer-scaled finite data. VisibleTally.lean proves the multiplicative path calculation, summation over paired completions and the local handoff results. LoopForce.lean proves the finite telescoping, overlap and production inequalities given local bounds. CurrentDrive.lean supplies a second proof of the sign criterion on rational traffic lists. PassiveReader.lean verifies the energy identity, invariant tests, support criterion, uniqueness of the stationary field from the conserved tests and the steady refill identity in integer coordinates. The compactness and convergence argument is written mathematics. The example in reader_check.py checks the passive law via Poisson summation and solves the reset balance equations with rational arithmetic. The analytic logarithms, spectral integral, martingale limit, real rates and physical graph hypotheses are written arguments. Numerical solvers and full-state enumeration are independently replayable Python calculations.

The integrated seed identity and the 15-call certificate build directly on *When Two Beginnings Meet*, pp. 26–34, and the temporal readability comparison in *What Holds a World Together*, pp. 44–46. The turnover input comes from *The Order of Staying Bound*. Related methods include D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*, Journal of Statistical Physics 127 (2007), 107–131, and K. Yoshimura, A. Kolchinsky, A. Dechant and S. Ito, *Housekeeping and excess entropy production for general nonlinear dynamics*, arXiv 2205.15227. The receiver section also draws on the recent Recursion LXI comparison of relative currents, DCCCXVI. Related analysis of random unitary channels appears in J. Novotný, G. Alber and I. Jex, *Asymptotic Evolution of Random Unitary Operations*, arXiv 0908.4534. No novelty claim is made.
