# What returns and what remains observable

Two readers compare their records before and after an operation. Neither sees a change. Could the order of two such operations still leave a mark? For a pure two-qubit state, [the exact answer](Distinctions/Blind/Selection.lean) depends on whether the first marginal is maximally mixed.

The experiments below differ in what the reader can access. A [returning meter](Distinctions/Work/Synthesis.lean) must give consistent readings around closed paths. A propagation experiment can miss a [shortcut through memory](Distinctions/Front/Shortcut.lean). To recover a signal point by point, even a [single blind frequency](Distinctions/Flight/Minimum.lean) can be fatal. To [exclude a whole spectral channel](Distinctions/Radiation/Silence.lean), the experiment can instead look for a witness somewhere on each mass shell. Each conclusion uses the controls specified for that experiment.

For reconstruction from time samples see [Inverse](Distinctions/Observer/Inverse.lean). For the effect of distant operations on a local reading see [Horizon](Distinctions/Observer/Horizon.lean).

## 1. What two readers can miss

Represent a pure bipartite state by its amplitude matrix. An observer with access to both parts can test the joint density matrix. Multiplying the amplitude by a global phase leaves that matrix unchanged.

**Which changes escape both local tests?** [Fiber](Distinctions/Blind/Fiber.lean) proves `orbit_iff` for rectangular amplitudes. Equality of both marginals is equivalent to a first-wing unitary orbit under the commutant of the first marginal. Singular marginals are allowed.

**When does order matter?** For two binary readers, `order_iff` says that some two allowed first-wing unitaries yield different joint states in the two orders exactly when the first marginal is $I/2$. The converse ranges over all marginal-preserving unitaries. An apparatus with fewer controls can fail to see the witness.

**What does repetition amplify?** In the presence of such a witness, [Projective](Distinctions/Blind/Projective.lean) and `fiber_iff` give a unit quaternion representation with exactly antipodal identifications. [Archive](Distinctions/Blind/Archive.lean) and [Quaternion](Distinctions/Blind/Quaternion.lean) construct the repeated states. At length $L$, each reader remains blind and the **amplitude** overlap is $(r\cdot s)^L$. Squaring its modulus gives a different statistic.

**How many independent directions?** [Tangent](Distinctions/Blind/Tangent.lean) shows that **two** first-wing velocities with a nonzero phase-free two-by-two minor already force maximal mixing. At maximal mixing the proof gives actual differentiable paths. [Minimax](Distinctions/Blind/Minimax.lean) bounds the weakest quadratic response of three contacts by one third of the squared velocity budget. Equality forces isotropy, and `sharp_iff` constructs an optimizer at every positive budget exactly when the order witness exists.

This identifies isotropy at one point. To compare the resulting tangent metrics at different locations one still needs a collective interaction law and access to the required paths.

## 2. What it costs to read a return

Write $c(x,y)$ for the reading between records $x,y$. If it equals $H(y)-H(x)$, a trip around any triangle sums to zero. Conversely, if all [three-record cycles](Distinctions/Work/Meter.lean) sum to zero, fixing one reference record recovers a potential. If every cycle error is at most $\varepsilon$, the explicit antisymmetrized reference potential makes an error of at most $5\varepsilon/3$ on every pair. The estimate needs complete triple coverage.

Now suppose the data are directional readings $F(a,v)=\sum_i\cos(p_i(a))q_i(v)$ with finitely many real linear forms $p_i,q_i$. Take the frequencies $p_i$ distinct up to sign. Can these readings arise from a single returning pair meter?

[Gradient](Distinctions/Work/Gradient.lean), [Modes](Distinctions/Work/Modes.lean) and `meter_iff` answer this question in *What a Returning Observer Can Measure*. A unique meter with the stated diagonal directional calibration exists exactly when

$$
p_i(u)q_i(v)=p_i(v)q_i(u)
$$

for every mode and every pair of directions. For nonzero $p_i$ this says $q_i$ is proportional to $p_i$. Translation filters separate the bands without a control that excites them individually. A zero frequency permits a constant covector and a linear potential. [Gram](Distinctions/Work/Gram.lean) adds symmetric polarization and per-band positivity in the tested frames. Opposite frequency signs in two frames force that charge to vanish. A frame of positive frequency determines a unique positive semidefinite comparison form.

**Paying for depth and survival.** A second experiment asks a clock to identify when it was sampled and to survive. [Clock](Distinctions/Work/Clock.lean) works with a finite classical Markov channel, a stationary reference $G$ and an initial law $P_0$ supported on that reference. For a uniform label among $N$ sampled depths, let $s$ be decoding success, $v$ the average survival probability and $r$ reference survival. For binary relative entropy $d$ in nats,

$$
D(P_0\Vert G)\;\ge\;d(s\Vert 1/N)+d(v\Vert r).
$$

Randomized decoders and survival tests are included. Perfect performance implies $r>0$ and costs at least $\log(N/r)$. Adding the two costs is the substantive step. Each task draws on the same initial divergence. A quantum clock and the infinite autonomous construction remain separate problems.

## 3. Which routes can carry a response

**Count the hidden routes.** A memory can carry a signal even when neither visible leg looks capable of transmitting it. In [Shortcut](Distinctions/Front/Shortcut.lean) two reversible isometries separately pass a test on the visible sector. Together they transfer a unit signal through memory at arbitrary separation.

To bound propagation, assign weights to slots and follow their total, the tally. [Archive](Distinctions/Front/Archive.lean) bounds a tally jump by the number of changed slots times their maximum weight variation. [Cost](Distinctions/Front/Cost.lean), [Relay](Distinctions/Front/Relay.lean) and [Scaling](Distinctions/Front/Scaling.lean) propagate such bounds through a product of operator exponentials. The stages can fail to commute. If every generator has jump at most $k>0$, total norm action is at most $bN$ and the detector and input norm product stays bounded, the signal tends to zero at separation at least $rN$ for $r>e k b$.

The sufficient bound requires the same estimates on internal routes and on the controller.

**Reading out position.** [Tomography](Distinctions/Front/Tomography.lean), [Cone](Distinctions/Front/Cone.lean) and [Position](Distinctions/Front/Position.lean) treat the linear Pauli symbol. The active dimension is $\dim(P/\ker B)$. The resolved weights separate binary density matrices exactly at active dimension three. Below it the proof constructs a missed antipodal pair. With three equally mixed directions mapping to an orthonormal coordinate basis, the unlabelled mean position is one third of the Bloch vector. The characteristic determinant is $(\omega-a)^2-\lVert Bp\rVert^2$. This uses the specified velocity and projector readout law.

**How much freedom remains at contact?** [Retarded](Distinctions/Front/Retarded.lean) covers pointwise scalar responses after contraction with tests. With two finite forward speed bounds and skew discrepancy polynomial along affine lines off the vertex, `finite_speed` proves equality away from contact. An exterior open patch kills the polynomial ambiguity. The counterexamples `crossing`, `contact_freedom` and `no_gap` explain the hypotheses. A distributional Fourier support theorem is still needed to derive the polynomial premise.

## 4. Four sizes for recovery, one for spectral detection

A blind frequency defeats pointwise recovery. To exclude a spectral channel under the positivity and support assumptions below, however, one open patch on each mass shell suffices. The distinction explains why the two experiments need different numbers of sizes.

### Pointwise reconstruction

[Radical](Distinctions/Flight/Radical.lean) proves integer independence of $1,s,s^2,s^3$ from $s^4=2$. Let $s$ be the positive root. [Windows](Distinctions/Flight/Windows.lean) uses the sizes $1,s,s^2,s^3$ on four real projected legs satisfying $t_0+t_1=t_2+t_3$. A factor is

$$
R_b(t)=\frac{1-\exp(2\pi i b t)}{t},\qquad R_b(0)=-2\pi i b.
$$

If all four products vanished, each would require a nonzero integer resonance. Independence forces four different legs. Closure would then be a forbidden integer relation. Thus the products $w_j$ cannot all vanish. For data $d_j=w_j f$, the decoder $\sum_j \overline{w_j}d_j / \sum_j |w_j|^2$ recovers $f$. [Stability](Distinctions/Flight/Stability.lean) proves continuity at the removable value and a uniform bound $C_K\varepsilon$ for componentwise errors at most $\varepsilon$ on any nonempty compact set of closed projections.

For the fixed square with legs $a\pm vx,a\pm vy$ and $v>0$, [`three_fail`](Distinctions/Flight/Minimum.lean) constructs a common loss for any three positive sizes on $a^2=x^2+y^2+z^2$, with $a$ above any prescribed threshold. Choose one resonance for each size in a short common interval far out, solve for $a,x,y$, then use the free coordinate $z$ to meet the light cone. The lower bound concerns the scalar window of this fixed orientation. It does not bound arbitrary measurements using additional frames.

### Conditional exclusion of scalar and massive channels

The protocol uses one duration and three rotated settings. The proof combines the settings to cancel two readouts, finds a nonzero residual on an open patch and then uses positivity to rule out cancellation between channels.

1. [Stress](Distinctions/Radiation/Stress.lean) derives conservation of the symmetric cubic stress from four-momentum closure, including zero projections. For linear readouts $A,B$ on three stresses, their two-by-two minors give coefficients annihilating both readouts.
2. [Axis](Distinctions/Radiation/Axis.lean) computes the three rotated settings with energy one. [Pulse](Distinctions/Radiation/Pulse.lean) uses the full frequency-dependent screen and ray windows. [Basis](Distinctions/Radiation/Basis.lean) checks a common mass shell and proves that the restriction of the pulse to **every** transverse plane is a scalar quadratic form. Where the screen collapses, the pulse itself vanishes.
3. Fix $0<p<1$ and any duration $b>0$. For each mass $m$, [Shell](Distinctions/Radiation/Shell.lean) proves that every positive interval of radii contains an axial witness. At that point both the trace and $3m^2 D^{00}+|k|^2\operatorname{tr}D$ are nonzero. The second quantity would vanish for a massive pure scalar. [Patch](Distinctions/Radiation/Patch.lean) lifts each witness to a nonempty open set in spatial momentum.
4. [Silence](Distinctions/Radiation/Silence.lean) treats arbitrary mixtures using nonnegative Lebesgue integrals. Assume full support on each shell, the stated measurability, and a total payment dominating the tested sector contributions. In a scalar channel zero fee must imply zero trace. In a massive spin-two channel it must imply the two specified components of a pure scalar. These implications need hold only almost everywhere. **If the total is zero, the outer measure of these tested channels is zero.** No density for the outer spectrum is required.

Both massless helicities remain possible. Their relative weights, the coupling and the static force are undetermined. To use the argument experimentally one must still justify the spectral classification and implement the signed filters in a compact region. Exact silence is a hypothesis. Small positive payments require a quantitative estimate.

## 5. Additional calculations by manuscript

| Source | Modules | Scope |
|---|---|---|
| Gravity Evolution | [Account](Distinctions/Gravity/Account.lean), [Front](Distinctions/Gravity/Front.lean), [Matter](Distinctions/Gravity/Matter.lean), [Price](Distinctions/Gravity/Price.lean), [Reciprocity](Distinctions/Gravity/Reciprocity.lean), [Ward](Distinctions/Gravity/Ward.lean) | Closed prices, scalar propagation and exchange, symbol-level conservation and gauge identities |
| Space | [Order](Distinctions/Before/Order.lean), [Register](Distinctions/Before/Register.lean), [Relations](Distinctions/Before/Relations.lean), [Repair](Distinctions/Before/Repair.lean) | Characteristic forms, transport, relational coefficients and majority repair |
| Collision | [Row](Distinctions/Collision/Row.lean), [Matrix](Distinctions/Collision/Matrix.lean) | The exact integer witness sends the selected rows to the pivot rows. Vanishing of the former implies vanishing of the latter. The physical derivation of the table remains outside the certificate. |
| Return | [Checks](Distinctions/Transport/Checks.lean) | Area, finite shifts, variance and algebraic field checks |
| Reciprocity | [Return](Distinctions/Reverse/Return.lean) | Sign, resonance, calibration, echo and virial identities |
| Closed Observer | [Ordered](Distinctions/Closure/Ordered.lean), [Tests](Distinctions/Closure/Tests.lean) | Ordered exchange and ledger examples |
| Returning Observer | [Chain](Distinctions/Scale/Chain.lean) | Accumulated errors for nonexpansive comparisons, polarization and purity estimates |

All of these files build with the same Lean 4.19.0 project. The collision calculation runs under a finite heartbeat limit. The [build instructions](README.md#reproduce-the-checks) explain how [check.py](check.py) audits and replays the proofs.

## Next proof obligations

1. Prove or falsify access to the three contact directions under the actual collective interaction. Derive the position law at the scale where the controller and archive are both charged.
2. Establish the continuous-frequency return theorem and derive shell positivity from the complete price. Check whether correlations between unresolved bands hide individual fees.
3. Construct the real, smooth, compact signed translations, track their shell support and give quantitative lower bounds on a calibrated mass band. Tiny total payment alone supplies no uniform bound without such calibration.
4. Bridge distributional zero modes to the line-polynomial hypothesis and control the equal-time chiral term. Only then compare separated responses to a static inverse-square law.
