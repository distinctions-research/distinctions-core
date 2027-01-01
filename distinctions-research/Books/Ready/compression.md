# How often can one observer be ready?

Technical supplement to *The Cost of Returning Ready*

The information bound in *How an Observer Builds a Standard*, §§29E–F, charged all earlier comparisons to a single later cut. Here each answer can expire after a single return. We charge the physical operation of becoming ready for the next comparison. For a pure qubit, the best common contrast over N possible stopping times is 1/√N for the latest sign. Actually reporting the sign at every return reduces it to 1/N under unital readout. Both bounds are attained.

Natural logarithms are used. A contrast \(d\) is the maximum difference of yes probabilities for two alternatives. It is the total variation distance for probability vectors and half the trace norm distance for states. With equiprobable alternatives the best one-shot success probability is \((1+d)/2\). Small contrast by itself is weak evidence.

## 1. A return at which the question is still open

Let \(M\) be the entire retained observer. In a given round a fair sign \(X_i\), independent of the retained state, selects one of two channels. Dependence on the round number is allowed. The channels can act on all of \(M\), including any internal controllers and repair information. An uncounted external controller that remembers earlier inputs is excluded. The state after forgetting the newest sign is the average of its two successors. A test of the sign uses only the resulting system. Its choice can depend on the requested index and the round. The prior history is unavailable to this test.

A demand at several possible return times means that the observer could be stopped and read at any one of them. Actually exporting many answers uses further resources. The tests need not commute. No assumption is made that an unknown outside bit can be delivered without a carrier.

The basic closed model uses a unital channel conditional on each sign. Unitary dynamics on the retained hardware obeys this condition. For classical records the condition means a doubly stochastic transition matrix, including permutations. Unitality on a selected subsystem does not follow from unitarity of a larger world. Sections 2 and 8 account for the difference.

## 2. A purity budget even when answers expire immediately

Write \(\rho_i\) for the average retained state after round \(i\) and \(\sigma_i^\pm\) for the states conditioned on the new sign. Write \(d_i\) for the newest contrast. Put
\[
  \psi(d)=\ln 2-h((1+d)/2),\qquad
  h(p)=-p\ln p-(1-p)\ln(1-p).
\]
For unital conditional channels on \(D\) levels,
\[
 \boxed{\quad \frac12\sum_i d_i^2\ \leq\ \sum_i\psi(d_i)
      \ \leq\ S(\rho_N)-S(\rho_0)\ \leq\ \ln D-S(\rho_0).\quad}      \tag{1}
\]

**Proof.** The optimal binary decision has error \((1-d_i)/2\). Given that decision, the sign is specified by its error flag, whose entropy is at most \(h((1-d_i)/2)\). Data processing bounds the resulting information by the Holevo information
\(S(\rho_i)-[S(\sigma_i^+)+S(\sigma_i^-)]/2\).
Entropy is nondecreasing under each unital channel, by data processing of relative entropy to \(I/D\). Sum and use \(\psi(0)=\psi'(0)=0,\ \psi''(d)=1/(1-d^2)\geq1\). ∎

**Correlation and repair ledger.** Let the new classical label \(X_i\) instead have any law and be correlated with the pre-state. Write \(\rho_{i-1|x}\) for the conditional input and \(\sigma_{i|x}\) for the conditional output on the same retained space. Define
\[
 g_i=\sum_x p_x [S(\rho_{i-1|x})-S(\sigma_{i|x})].
\]
Then the exact identity is
\[
 I(X_i:M_{\rm after})-I(X_i:M_{\rm before})
       =S(\rho_i)-S(\rho_{i-1})+g_i .                         \tag{2}
\]
The times in the two information terms refer to that round. This follows by subtraction of the two ensemble entropies. The term \(g_i\) can be negative. For binary weights \(p,q\) the outgoing information is at least \(2pq d_i^2\), by a binary decision followed by Pinsker's inequality. For a larger alphabet, a chosen pair of weights \(p,q\) gives \(2pq d_i^2/(p+q)\), by grouping that pair first. Positive predictability before the round is a genuine allowance.

If a private resource \(R\) and \(M\) undergo a conditional unitary, entropy conservation gives
\[
  g_i=\Delta S(R\mid X_i)+I(M:R\mid X_i)_{\rm before}
                    - I(M:R\mid X_i)_{\rm after}.
\]
This formula uses classical conditioning and includes all degrees of freedom participating in the unitary. An independent fresh stock of dimension \(d_R\) therefore pays at most \(\ln d_R-S(R)\). A previously correlated stock can also spend its correlations. A reusable stock included throughout in \(M\) must not be counted again as fresh. A stock outside \(M\) can replenish its purity by exporting entropy, and the recipient must be tracked. These are entropy accounts, with no presumed temperature.

## 3. A stronger classical constraint

For a probability vector \(p\) on \(D\) states set
\[
 \Phi(p)=\sum_{a<b}|p_a-p_b|
        =2\sum_{k=1}^{D-1}P_k-(D-1),
\]
where \(P_k\) is the sum of its \(k\) largest entries.

**Theorem 1.** In the classical unital model with fair independent signs and any sequence of conditional doubly stochastic matrices,
\[
 \boxed{\sum_{i=1}^N d_i\leq\Phi(p_0)-\Phi(p_N)\leq D-1.}      \tag{3}
\]
The total budget is sharp. For fixed \(D\geq2\) and a pure starting state, the largest achievable common lower bound on newest contrast is asymptotic to \((D-1)/N\) as \(N\) grows.

**Proof.** Take one round, with input \(p\), conditional outputs \(u,v\), average \(q=(u+v)/2\). Sort coordinates by decreasing \(q\). Let \(U_k,V_k,Q_k\) be the prefix sums in this order. Each of \(U_k,V_k\) is at most \(P_k\). Indeed the coefficients of the input in that sum lie between zero and one and add to \(k\). Thus \(|U_k-Q_k|\leq P_k-Q_k\). Since the first and last cumulative differences vanish at \(k=0,D\),
\[
  d=\|u-q\|_1\leq2\sum_{k<D}|U_k-Q_k|
       \leq\Phi(p)-\Phi(q).
\]
This telescopes. For weights \(p_+,p_-\) other than one half the same argument gives \(2\min(p_+,p_-)d\leq\Phi(p)-\Phi(q)\), by bounding either sign of \(U_k-V_k\) using the weighted average.

For equality, choose two adjacent sorted entries. One sign leaves the vector alone. The other swaps those entries. The contrast equals their gap, the average equalizes them, and the decrease of \(\Phi\) is exactly the gap. Repeated cyclic sweeps converge to the uniform vector. Each averaged pair reduces squared norm by half the squared gap. Hence touched gaps go to zero, the individual changes vanish and every adjacent gap goes to zero along sweeps of bounded length.

For a finite uniform target \(d\), use a partial swap with probability \(d/\mathrm{gap}\) on the second sign whenever some adjacent gap is at least \(d\). The average remains sorted and the decrease is exactly \(d\). Since
\[
 \Phi(p)=\sum_{k<D}k(D-k)(p_{(k)}-p_{(k+1)}),\qquad
 K_D=\sum_{k<D}k(D-k)=D(D^2-1)/6,
\]
a step is possible whenever \(\Phi(p)\geq K_D d\). Choosing \(d=(D-1)/(N-1+K_D)\) guarantees \(N\) steps. The schedule is computed from the average states alone, so it can be fixed in advance. Realizing partial swaps uses randomness or another implementation of a stochastic map. The upper bound applies even without such access. ∎

A useful extension replaces unitality by a measured expenditure. For arbitrary \(u,v\) the same cumulative-sum argument gives
\[
 d\leq \Phi(p)-\Phi(q)+
  2\sum_{k<D}\big[\max\{U_k,V_k\}-P_k\big]_+ .                 \tag{4}
\]
One can bound the extra term with sorted top masses of each successor. This records how much a repair process can sharpen selected parts of the distribution. Merely discarding a degree of freedom changes the model.

## 4. One coherent two-level observer

Let the initial Bloch radius be \(r_0\). For a qubit with unital conditional updates, the exact achievable newest contrasts are
\[
                 \boxed{\sum_i d_i^2\leq r_0^2.}             \tag{5}
\]
If the mean Bloch radius must end at least \(r_*\), replace the right side by \(r_0^2-r_*^2\).

**Proof.** A unital qubit channel maps the Bloch ball linearly into itself, so neither conditional radius exceeds the input radius. The parallelogram identity gives
\[
 r_i^2+d_i^2=(|u|^2+|v|^2)/2\leq r_{i-1}^2
\]
for the two output vectors \(u,v\). Conversely choose a plane containing the mean initial direction. At step \(i\), rotate the Bloch vector in this plane by \(+\theta_i\) or \(-\theta_i\) with \(\sin\theta_i=d_i/r_{i-1}\) and \(0\leq\theta_i\leq\pi/2\). The mean stays on the original axis with radius \(r_i=r_{i-1}\cos\theta_i\). A single fixed test along the perpendicular direction distinguishes the newest alternatives. Once the radius vanishes all remaining demands must be zero. ∎

A real two-level rotation in Hilbert space by half the specified angle suffices by choosing the Bloch \(xz\) plane. There is no complex gate convention to distribute. The signal can be driven by the fixed form \(X_i\otimes Y\), with \(X_i\) a sign observable on the visiting carrier and \(Y\) the Pauli generator of real rotations. This realizes the controlled rotation on contact for the corresponding interaction time. The controls, duration or pulse area, and delivery of the signs are physical resources.

For nonunital qubit updates the additional allowance in (5) is exactly the sum of conditional gains of squared Bloch radius relative to the input, using the parallelogram identity. If every round also contracts the plane uniformly by \(\eta\) after the signed rotation, \(0<\eta\leq1\), then
\[
 r_i^2+d_i^2=\eta^2 r_{i-1}^2,\qquad
 \sum_i\eta^{-2i}d_i^2\le r_0^2 .
\]
This weighted region is attainable by the same angle choice with denominator \(\eta r_{i-1}\). For \(\eta<1\) fixed the common contrast decays exponentially with the horizon. A nonvanishing fraction of the \(N^{-1/2}\) scale needs \(N(-\ln\eta)=O(1)\) in this noise model.
## 5. How long does a sign survive?

Use a pure initial qubit, independent fair signs and the rotations in §4. With no decoder access to the other signs the contrast for the \(i\)-th sign at return \(t\geq i\) is
\[
 d_{i,t}=\sin\theta_i \prod_{1\leq j\leq t,\ j\ne i}\cos\theta_j. \tag{6}
\]
This follows by averaging the other rotations in the common plane. Every contrast can be measured by the same perpendicular test. In particular one actual answer can correlate weakly with many signs. It cannot reconstruct their whole history.

**A repeated identical contact.** For each of \(N\) visits use one fixed angle \(\theta\). All signs at the terminal cut have contrast \(\sin\theta\cos^{N-1}\theta\). The maximum occurs at \(\sin^2\theta=1/N\). The optimum is asymptotic to \(1/\sqrt{eN}\). It is also optimal over any predetermined sequence of commuting signed rotations about this axis in the plane. Indeed if the smallest tangent is \(a\), the minimum contrast is
\[
 a\prod_j(1+\tan^2\theta_j)^{-1/2}\leq a(1+a^2)^{-N/2}.
\]
The endpoints follow by limits. For \(N=1\) the optimum is one. A repeated physical angle \(\theta\) can equivalently be fixed first, with a service horizon chosen afterwards of order \(\theta^{-2}\) for small \(\theta\).

**Rolling deadlines.** Suppose every sign must remain testable for \(L\) returns including its own, truncated at \(N\). For arbitrary unital qubit dynamics a common contrast never exceeds \(1/\sqrt N\) by (5). For \(L=o(N)\) this is asymptotically attainable simultaneously at all the required cuts. Set \(h=\lceil\sqrt{NL}\rceil\) and \(\sin^2\theta_i=1/(N+h-i+1)\). Telescoping (6) gives
\[
 d_{i,t}^2=\frac{N+h-t}{(N+h)(N+h-i)}
 \ \geq\ \frac{1-(L-1)/h}{N+h}.
\]
This common lower bound is \((1-o(1))/N\) for squared contrast. The time-dependent angles require a schedule. The identical contact suffices for the same exponent without a schedule of changing angles.

**Exact deadline test for this rotation family.** Let \(T_i\geq i\) be the last demanded return for sign \(i\), with threshold \(b_i>0\), and use finite \(x_i=\tan^2\theta_i\). Define
\[
 \mathcal F_i(x)=b_i^2\prod_{j\le T_i}(1+x_j).
\]
Because (6) is nonincreasing after \(i\), feasibility is \(x\geq \mathcal F(x)\). Iterate from the zero vector. The iterates are nondecreasing and below any feasible solution. Finite feasibility is equivalent to bounded iteration, since then the limit is a fixed point by continuity. Equivalently the feasibility conditions are convex inequalities in the log variables \(\ln x_i\) by convexity of \(\ln(1+e^u)\). An angle of \(\pi/2\) would kill subsequent signs, so only the last step could use it, with no earlier still active requirement. Handle that step separately by its limit.

## 6. What changes with explicit history access?

The previous experiment charges retained control information. Instead suppose each sign is encoded into a terminal quantum state by a general history-dependent procedure. The decoder can ask at a prefix \(h\) which of two successors occurred, conditional on this known prefix. This is the stronger side-information allowance of §29E in *How an Observer Builds a Standard*. A binary branching tree can have arbitrary conditional probabilities and demands. We give an exact qubit solution.

**Theorem 2.** At each leaf assign maximal feasible radius one. At a node with child maxima \(a,b\), probabilities \(p,q>0\), \(p+q=1\), and required trace distance \(d\), declare impossibility if either child is impossible or \(2d>a+b\). Otherwise the maximum conditional Bloch radius is
\[
 R^2=p a^2+q b^2-pq\max\{(a-b)^2,4d^2\}.                    \tag{7}
\]
The tree is feasible if and only if the recursion succeeds. A lower bound on the root radius is feasible exactly when it does not exceed the computed maximum. This is an endpoint statement, with no bound on encoder workspace or state preparation complexity.

**Proof.** For two child mean vectors of lengths \(x,y\), their separation is at least \(\max(|x-y|,2d)\) and at most \(x+y\). The squared length of their weighted mean equals \(px^2+qy^2-pq\|u-v\|^2\). The upper bound from minimum separation is the minimum of \((px+qy)^2\) and \(px^2+qy^2-4pqd^2\), nondecreasing in both lengths. Thus both maxima are optimal. Rotate the two attaining subtrees in a common plane to give the smallest permitted separation by the triangle inequalities. This preserves all descendant distances. Induction proves the result including nodes with one zero length. ∎

For independent fair signs and the same requirement \(d_i\) at every prefix of depth \(i-1\), (7) reduces to \(\sum_i d_i^2\leq1\). Here there is a direct sequential implementation. Set \(R_j^2=1-\sum_{k>j}d_k^2\), and choose \(\cos\theta_j=R_{j-1}/R_j\), \(\sin\theta_j=d_j/R_j\), taking zero angle if both radii vanish. A pure initial qubit is rotated according to the current sign only. Averaging over the suffix multiplies its prefix Bloch vector by \(R_j\). A decoder knowing the prefix can rotate the test direction accordingly. This achieves all demands. The angles differ from the newest-sign solution.

A single classical binary endpoint instead permits exactly \(\sum_i d_i\leq1\) for these uniform prefix demands. At every node the two children differ in their probabilities of terminal output one by at least \(d_i\). Always following the higher child increases the probability by at least \(d_i/2\) at each step, and always following the lower decreases it as much. The two paths must fit in the unit interval. Conversely use output probability \((1+\sum_i X_i d_i)/2\) with \(X_i=\pm1\). This can use a randomized encoder. For unrestricted offline encoding and unconditional tests, majority already gives order \(N^{-1/2}\) per fair bit with one terminal classical bit. It does not meet all prefix demands and its working state is larger.

## 7. Endpoint sharpening under homogeneous classical controls

For one classical bit with two fixed conditional stochastic maps, even allowing nonunital actions, the sharp largest minimum unconditional contrast over all signs at the final cut is
\[
 \frac{2}{N}(1-1/N)^{N-1},\qquad N\geq2.
\]
Represent the state by its mean \(m\in[-1,1]\). The updates are \(a_\pm m+b_\pm\), \(|a_\pm|+|b_\pm|\leq1\). The average slope is \(a\). The absolute difference of conditional means divided by two is at most \(2(1-|a|)\). Indeed \(|a_+-a_-|\leq2-2|a|\) and \(|b_+-b_-|\leq2-2|a|\). All later averaged updates contract the first contrast by \(|a|^{N-1}\). Maximize the resulting upper bound. Equality holds for every sign from \(m_0=1\), the identity on plus and \(m\mapsto(1-2/N)m-2/N\) on minus. The solution uses an absorbing state. Any time-dependent sequence of such maps has sum of terminal contrasts at most two by telescoping \(2(1-|a_i|)\prod_{k>i}|a_k|\).

## 8. What this costs in a closed observer

The coherent construction is implementable with an ordered qubit and a tape of \(N\) fair control signs in the maximally mixed classical state. A sign-controlled rotation is unitary on the qubit and visiting cell. The source tape can subsequently be inaccessible to the answering port. A swap with a clean identical module moves the observer's state to that module and leaves a clean old module, which can be reused. Swapping alone never restores the spent purity of the logical qubit. This implements turnover with no cumulative reset of the qubit by replacement. A carrier route, control-sign stock, calibration of rotation strengths and a schedule of encounters remain required. A static repeated contact is economical in control variety.

This realization occupies \(2^{N+1}\) joint dimensions for tape and register, before any routing clock or spare module. There is no claim that one qubit produces \(N\) fair independent signs. The entropy increase of the register equals its mutual information with the intact tape, since the marginals of the tape and the conditional purities are unchanged. Reversing the interactions in reverse order with access to that tape restores the starting state. Reusing the same signs gives correlated histories and an observer allowed to query the tape has a larger cut. Both changes matter to (2).

For example a repeated copy of one old fair sign can have contrast one forever without charging one nat every round. Its preexisting information is already present. Another escape is a fresh blank each time. Swap a new sign directly into the answering port and export the old state. This uses nonunital operations on the port conditioned on the sign, and the old information has a recipient elsewhere. If the sign carrier itself is a permitted extra answering port while present, no inscription on the retained system is being tested.

An orthogonal conditional history and a physically coherent path are different inputs to these results. The fair-sign bounds use an actual classical ensemble. The test can be applied to correlated labels by (2) or to a conditional prefix by (7), with their respective costs.

For small branch differences \(d\geq c s^\nu\) and fresh unital service on fixed finite hardware, the maximal number of latest returns scales at most as \((D-1)/(c s^\nu)\) classically. For a pure qubit the sharp value is \(\lfloor1/(c^2s^{2\nu})\rfloor\) with scheduled rotations. The first-order recoil and second-order order discrepancy give \(\nu=1,2\) only when these are the actual probability contrasts after calibration. A record with an insensitive readout may cost less. Exact recovery of a persistent original word, ongoing readiness for fresh alternatives, and delayed use of many independently significant alternatives are distinct operational requirements.

## 9. What changes when the observer actually reads the sign on every return?

This last distinction has a sharp answer. Section 4 gives the readiness of a coherent memory that could be queried at any one of several cuts. If the observer actually runs a readout on every return, the same retained quantum system obeys a linear budget under a physical condition on the readout. No joint measurability across times is assumed.

For a density matrix write \(\Phi(\rho)\) for §3's functional on its eigenvalues. Equivalently for descending eigenvalues \(p_j\), put \(c_j=D+1-2j\), so \(\Phi(\rho)=\sum_j c_j p_j\).

**Theorem 3.** Each round begins with a fresh fair sign and unital conditional updates of the retained \(D\)-level system, including counted controls. The two conditional states \(u,v\) then enter a common quantum instrument, with binary report \(y=\pm1\) and CP maps \(\Lambda_y\). Its sum \(\Lambda\) is trace preserving and unital. The classical report need not be retained after this round. The averaged post-instrument state is the input to the next round. Then
\[
 \boxed{\quad \sum_i d_i^{\rm reported}
         \leq \Phi(\rho_0)-\Phi(\rho_N)\leq D-1 .\quad}       \tag{8}
\]
Here \(d_i^{\rm reported}\) is the absolute conditional difference in yes probabilities. In particular every sharp projective readout or ordinary Lüders readout qualifies, regardless of the angle or strength of that readout. The total constant cannot be improved even with classical devices by Theorem 1.

**Proof.** Within one round let \(p\) be the descending input spectrum. Both \(u,v\) have spectra majorized by \(p\). Indeed a rank-\(k\) projector pulled back by a unital trace-preserving map is an effect of trace \(k\). Its expectation on the input is at most the top-\(k\) mass. More generally an effect of real trace \(t\) on \(u\) or \(v\) has expectation at most the top-\(t\) mass of \(p\) with fractional interpolation. This follows by filling the largest eigenvalue positions first, using diagonal weights in \([0,1]\), and interpolating the majorization inequalities.

Let \(P_j\) be a rank-one eigenbasis decomposition in descending order for \(q=\Lambda((u+v)/2)\). Define
\[
 C_{jy}=\Lambda_y^*(P_j),\qquad w_{jy}=\operatorname{tr}C_{jy}.
\]
These operators are a POVM. The sum over \(y\) of the traces at each \(j\) is one by unitality. Choose the report labels to give positive contrast. Then
\[
 \sum_{jy} (c_j+y)\operatorname{tr}(C_{jy}u)
       \leq \sum_j p_j\sum_y w_{jy}(c_j+y).
\]
To prove the inequality sort the coefficients in descending order, first by increasing \(j\) and then by decreasing \(y\). This is a valid order since neighboring \(c_j\)'s differ by two. Every prefix of the POVM is an effect. Its total probability on \(u\) is bounded by the interpolated top mass at that prefix's trace. Every group of fixed \(j\) uses exactly one unit of trace, so these bounds are precisely the prefix sums of the reference weights \(p_jw_{jy}\). Summation by parts proves the inequality, since the two total masses are one. For \(v\) use \(c_j-y\) and reverse the order within each group. Average the results. The \(c_j\) terms on the left give \(\Phi(q)\), the signed terms give the report contrast, and the right side gives \(\Phi(p)\). Sum over rounds. ∎

**Biased and correlated alternatives.** For probabilities \(p_+,p_->0\), put \(m=\min(p_+,p_-)\). Replace the two coefficients by \(c_j+my/p_+\) and \(c_j-my/p_-\), then weight the resulting inequalities by the two probabilities. An independent sign now costs \(2m d_i^{\rm reported}\) in (8). If the two conditional pre-states have descending spectra \(a,b\) instead, with conditional updates still unital, the same proof uses the two separate top-mass bounds. One obtains the per-step inequality
\[
 \Phi(q)+2m d_i^{\rm reported}
 \le p_+\Phi(a)+p_-\Phi(b)+m\|a-b\|_1 .
\]
Indeed the uncancelled terms on the right are \(m\sum_j(a_j-b_j)\sum_y y w_{jy}\), bounded by the last term. The excess of this price over \(\Phi(\rho_{i-1})\) accounts for a possible resource in conditional pre-states, even when their spectra agree and their eigenbases differ. If one allows a nonunital update before the common readout, the same displayed inequality remains valid using the two actual spectra entering the instrument.

The same proof applies to any scored outcome in \([-1,1]\) by randomized binary coarse graining. The apparatus can use past reports in later rounds only through counted retained information. A controller outside the system that remembers previous signs would invalidate the common averaged update. Likewise, reading directly on the incoming sign carrier grants an extra port. A nonunital channel can refresh the retained memory by moving the cost elsewhere.

**A useful special case.** If the hypothetical binary query commutes with the current mean state, it can be implemented by a Lüders instrument that leaves that mean unchanged. Thus even hypothetical queries in that commutant obey (8). This reasoning uses the fact that the next input sign is fresh and the future dynamics needs only the current averaged state for the newest-report test. It need not preserve correlations with earlier inputs. In the optimal qubit construction the informative axis is transverse to the mean whenever the latter is nonzero. Actually reading those transverse observations changes the resource available at the next return.

For example take a qubit with initial mean radius \(r\) along \(x\) and signed rotations by \(\pm\theta\) in the \(xz\) plane. Measure \(z\) with the Lüders effects \((I\pm\lambda Z)/2\), \(0\leq\lambda\leq1\). The report contrast is \(r\lambda\sin\theta\). The surviving mean radius is \(r\cos\theta\sqrt{1-\lambda^2}\). Their sum is at most \(r\) by Cauchy–Schwarz, with equality at \(\lambda=\sin\theta\). Choosing both \(\lambda_i^2=\sin^2\theta_i=1/(N-i+1)\) gives \(N\) actual reports of equal contrast \(1/N\) from a pure qubit. Thus for a qubit the linear bound is attained at every finite horizon. The recording substrate for a genuinely classical exported outcome still belongs in the physical accounting of the wider observer.

This sharpened result applies to the first-order recoil and second-order ordering tests only if the proposed contrast is present in actual outcomes on each return or in the commuting queries just described. A hypothetical incompatible question allowed at only one stopping time remains governed by the quadratic budget.

## 10. Checks

Run `python compression.py` with Python and NumPy. The script tests the sharp classical budget, local and terminal contrasts, arbitrary biased trees, finite-lifetime schedules, the purity loss under a rotating attenuated qubit, and the sharper cost of reporting at every return. Tests use exact distributions or enumerations with floating point tolerances, without sampling. These checks accompany the proofs and make no claim about physical implementation error.

