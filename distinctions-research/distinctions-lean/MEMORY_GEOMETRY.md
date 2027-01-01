# From reversible registration to a ball

*What a Memory Must Do*, §§6–12 · Lean 4 · `Distinctions.Memory`

Suppose a memory can carry two perfectly distinguishable messages. The capacity alone leaves many possible shapes for its set of states. Impose a further requirement. For every boundary preparation, some reversible interaction with a blank memory registers it and a partner as opposite pointer readings. The experimenter may choose a different interaction at every point.

**Under the finite-dimensional composition and readout assumptions below, the state space is affinely equivalent to a Euclidean ball.** From dimension two onward a compact connected group acts transitively on the boundary in those same coordinates. Finite circuits approximate its motions.

The delicate step is taking a derivative. The hypotheses give no continuity of the experimenter’s choice of readers. The proof differentiates a formula for the answer in matrix coordinates. A circuit then realizes that derivative as a physical velocity.

[One-minute illustration](../Films/README.md) · [Sharp test formula](Distinctions/Memory/RoundEffects.lean#L31) · [Why one or three dimensions?](SYSTEMS_FOUNDATIONS.md#1-the-single-memory-theorem)

| Question | Lean entry point |
| --- | --- |
| What is assumed about a reader and a composite? | [Reader and Access](Distinctions/Memory/Registration.lean), [Pair](Distinctions/Memory/States.lean), [Wiring](Distinctions/Memory/Circuit.lean), [Registration](Distinctions/Memory/Operational.lean) |
| Does a normalized analytic eigenbranch actually exist? | [Branch.exists_analytic_unique](Distinctions/Memory/Branch.lean), [Reader.analytic_branch](Distinctions/Memory/BranchReader.lean) |
| How can irregularly selected readers cover a sphere? | [Critical.countable_constrained](Distinctions/Memory/CriticalConstrained.lean), [Registry.boundary_constant](Distinctions/Memory/Coverage.lean) |
| What is derived in one chart? | [Registration.geometry](Distinctions/Memory/Geometry.lean), [BallChart](Distinctions/Memory/RoundEuclidean.lean) |
| How much control is needed? | [Registration.finite_transport](Distinctions/Memory/FiniteTransport.lean), [Registration.moves](Distinctions/Memory/Moving.lean) |
| What happens when a trace remains? | [Registration.trace_gap](Distinctions/Memory/ExactTrace.lean), [Registration.onset](Distinctions/Memory/Onset.lean) |

## Operational premises

1. **States.** A preparation is a point of a compact convex base $K$ spanning a finite-dimensional real space $V$, normalized by $u(x)=1$. The pair has its own compact base and real span. The starting norms are arbitrary. Call a preparation *full* if, for every state $y$, it admits a decomposition giving $y$ positive weight. The decomposition may depend on $y$. [Full support](Distinctions/Memory/RoundCoordinates.lean) is [relative interior](Distinctions/Memory/RoundBoundary.lean). Write $d=\dim\ker u$.
2. **Composition.** The composite has bilinear products, linear marginals, conditional tests and tomography. Products span the pair space. The permitted reversible pair gates form a group closed in forward and inverse matrix coordinates. [ClosedControls.ofChannels](Distinctions/Memory/ClosedControlsChannels.lean) constructs this from a closed monoid of channels by requiring both directions to be available. The wiring rule allows a specific fresh-ancilla circuit on one port while preserving the other port, including for correlated inputs.
3. **Capacity.** Some binary test perfectly distinguishes two inputs. No permitted ternary decoder perfectly distinguishes three. The proof only needs the decoders that read a pointer, restore the known pointer on one outcome, invert the gate and apply a binary test. Capacity must include those experiments.
4. **Registration.** Every non-full preparation has a partner and an available reversible pair reader. On a pure blank, the two inputs produce the two distinct pure pointer values with certainty. The readout has a positive linear operation retaining the other wire with the correct mass and product rule. The complementary branch is positive. The original inputs may leave arbitrary residual states. The requirement includes any mixed boundary inputs. Purity is a conclusion.
5. **Templates.** A countable family of templates fixes the blank, selected pointer and retaining operation. The gate and partner may vary arbitrarily. [Registration.ofFixed](Distinctions/Memory/FixedReadout.lean) derives the template and complementary positivity conditions for one fixed blank and two complementary readout orientations. The tests fix their endpoints by strict convexity and their retaining maps by the product span.

**A useful weakening.** In the closed theory, suppose the list of templates is finite and allows every permitted gate substitution. The set of calibrated inputs is then a compact projection. [Dense.dense_approximate](Distinctions/Memory/Dense.lean) allows the input to approach each tested point and both pointer errors to tend to zero together. The tested points need only be dense on the boundary. Rates may vary. `Dense.registration` applies the decoding and capacity conditions to this same closed theory. This argument needs errors approaching zero. A fixed error floor breaks the limiting step.

## Why a smooth branch exists

[Capacity](Distinctions/Memory/Registration.lean) forces every strict mixture of a distinguishable pair to be full. Otherwise the reader for that mixture would also register its two constituents on the same pure pointer. Undoing the selected outcome would separate both constituents from the opposite partner, giving three messages. [Purity and the rank-one filter](Distinctions/Memory/Purity.lean) follow by applying a positive branch at a full mixture whose selected output lies on an extreme ray.

Fix a reader with gate $C$ calibrated at $x$. To isolate its answer, attach the blank ($B_b$), run a gate $W$, retain the selected branch and reattach the known pointer ($J$), undo $W$ and discard the pointer ($D$). At calibration the resulting filter has rank one. Writing $e$ for its success probability gives

$$
M(W)=DW^{-1}JWB_b,\qquad M(C)v=e(v)x,\quad e(x)=u(x)=1.
$$

To apply the inverse function theorem we need an open domain. We therefore work in matrix space, varying the forward and inverse matrices independently off the group. Consider

$$
\Phi(M,v)=\big(M,\ u(Mv)v-Mv\big).
$$

At the calibrated point the derivative of the second component in direction $h$ of the vector variable is $e(h)x+h-e(h)x=h$. Thus the full derivative is block triangular with invertible diagonal. The analytic inverse function theorem now supplies a locally unique eigenvector $\xi$ with $u(\xi)=1$ and eigenvalue $u(M\xi)$ near one. At any nearby normalized rank-one filter the eigenvalue remains nonzero, so its one-dimensional range fixes the answer. This works even when we know nothing in advance about the proximity of the two answers. Away from calibration the analytic continuation can leave the physical body.

**Why two passes suffice.** The coverage argument only uses the value and first derivative of this eigenvector. Fix one full preparation $m$ and apply the filter twice

$$
s(M)=\frac{M^2m}{u(M^2m)}.
$$

At calibration the denominator is $e(m)>0$. Differentiating the inner application contributes a multiple of $x$ which normalization cancels. On the calibrated input $x$ the complementary positive branch vanishes, so along any two-sided physical gate curve its first derivative there vanishes too. The [two-pass selector](Distinctions/Memory/BranchSelector.lean) and the eigenbranch have the same value and derivative $M'(0)x$ there. Thus one rational formula works at every calibration in the template, even if its value elsewhere fails the eigenvector equation.

## Why the boundary has one radius and one orbit

How does a derivative in matrix coordinates restrict the shape of a memory? A circuit turns the derivative into a physical motion. Any analytic quantity stationary under all these motions must then be constant on the boundary in dimension at least two. We apply this twice, first to a quadratic form and then to an invariant of the motion group.

**A physical derivative.** [Reader.circuit](Distinctions/Memory/Circuit.lean) first runs $C$ on the input and blank. Keep the second wire untouched. On the first wire attach a fresh copy of the selected pointer, apply $C^{-1}$ followed by $W$, and discard that fresh partner. Run $W^{-1}$ on the two remaining wires and keep the first. At $W=C$ this channel is identity on every input. Along any differentiable two-sided variation its derivative at the answer is exactly the selector velocity. There is no need to choose a differentiable map from answers to gates.

**The constancy argument.** Let $f$ be analytic on the preparation span. Suppose that at each calibrated reader the derivative of $f$ annihilates every such velocity. To prove constancy, first show that the range of $f$ on the boundary is at most countable.

1. The [allowed matrix pairs](Distinctions/Memory/ClosedControls.lean) are compact because both maps preserve a compact spanning base. [Orbit.zero_set](Distinctions/Memory/Orbit.lean) writes their image as a common zero set of analytic equations. For a point outside a compact orbit, choose a polynomial peaked near a point on the orbit. A sufficiently high power has different [Haar averages](Distinctions/Memory/OrbitMoment.lean) on the two orbits. Subtract the first average to get a separating equation.
2. [Critical.countable_constrained](Distinctions/Memory/CriticalConstrained.lean) handles any subset of a simultaneous analytic zero set in finite dimension. The scalar needs to be analytic only at the selected points. Its derivative must vanish on curves in the **whole constraint set** through those points. Where a defining equation first has a nonzero derivative of order $k$, a derivative of order $k-1$ gives a regular equation on that stratum. [Analytic charts](Distinctions/Memory/CriticalChart.lean) lower the dimension. Second countability gives countable covers. Where all constraints are flat, analyticity gives a common neighborhood on which they vanish and the [unconstrained argument](Distinctions/Memory/Critical.lean) applies.
3. Apply this result to $f\circ s$ on the allowed gate set, at the subset of successful calibrations of one template. [Coverage](Distinctions/Memory/Coverage.lean) takes the countable union over templates. In $d\ge2$ the [boundary is path connected](Distinctions/Memory/RoundBoundary.lean) by radial parametrization from a full state. A connected countable set of real values contains at most one point.

### A common radius

The [polar construction](Distinctions/Memory/Metric.lean) makes a positive definite quadratic form without choosing a Euclidean metric for the memory,

$$
K^\circ=\{\ell\in V^*\mid |\ell(x)|\leq 1\ \text{for every }x\in K\},
\qquad q(v)=\int_{K^\circ}\ell(v)^2\,d\ell.
$$

Pullback by a local channel takes the polar into itself. For a two-sided channel curve through identity, both the volume ratio and the volume-corrected second moment have a maximum there. [Body.zero_strain](Distinctions/Memory/MetricSkew.lean) gives zero first variation of $q$. The circuit therefore supplies the stationarity hypothesis. [Registry.ball](Distinctions/Memory/Ball.lean) obtains one boundary energy. The [radial inequalities](Distinctions/Memory/Round.lean) identify the whole body with the corresponding sublevel set on $u=1$. The [center](Distinctions/Memory/RoundCenter.lean) is the normalized dual of $u$ for this form. In dimension one [interval reflection](Distinctions/Memory/RoundInterval.lean) handles the two endpoints separately.

Subtract this center and rescale to make the boundary radius one. The resulting affine chart parametrizes all normalized vectors uniquely. Physical states fill $\|z\|\le1$. The non-full states form the sphere $\|z\|=1$. Every affine automorphism of the body acts orthogonally. [Sharp tests](Distinctions/Memory/RoundEffects.lean) have antipodal endpoints and probability $(1+\langle n,z\rangle)/2$. Each unit $n$ has an available reader. This part uses the single-step circuit and no closure assumption on local channels.

### One boundary orbit

If $L(0)=I$ is a channel curve with derivative $A$, [Flow.powers](Distinctions/Memory/Flow.lean) proves $L(t/n)^n\to\exp(tA)$ for either sign of $t$. For every $\delta>0$, require both the local channel to be within $\delta$ of identity and the forward and inverse pair matrices to be within $\delta$ of their calibrated values. [SmallSteps](Distinctions/Memory/SmallSteps.lean) intersects the closures of the corresponding finite words over all $\delta$. The same exponentials belong to that intersection. Consider the [identity component of its units](Distinctions/Memory/LocalGroup.lean). If two boundary orbits differed, [LocalGroup.separate](Distinctions/Memory/Transitive.lean) would give an analytic invariant distinguishing them. It is stationary since every reader velocity is realized by one of those exponentials. Boundary constancy rules this out.

For every $\delta,\varepsilon>0$, [finite_library](Distinctions/Memory/FiniteTransport.lean) supplies one finite list of words, with a common length bound, approximating every group element in operator norm. In $d\ge2$, `finite_transport` gives a library for **all ordered pairs** of boundary states at those tolerances. Exact transitivity holds in the closure. Word lengths may depend on both tolerances and on the model. The result sets no bound on total cost and does not require the calibrated reader itself to be close to identity.

## When the original memory retains a trace

Let $a_1,a_0$ be the two residuals and let $Z$ be the joint output with selected probability $p$. Write $Z_L,Z_R$ for its marginals. Apply the same unnormalized retention operation $T$ to the joint output and to the product of its marginals. As maps from the original input to the first wire, [both branches have rank one](Distinctions/Memory/ExactTrace.lean). Hence

$$
Z_L=pa_1+(1-p)a_0,\qquad
T(Z)-T(Z_L\otimes Z_R)=p(1-p)(a_1-a_0).
$$

If the residuals differ, **every uncertain readout certifies a nonproduct output**. At balance the discrepancy has exactly one quarter of the residual distance. It measures a particular linear witness. Inferring entanglement or signalling would require a different test. The earlier [equatorial argument](Distinctions/Memory/Trace.lean) needs only a ball chart and the single selected branch to give a lower bound for at least one of two antipodal inputs.

For the next claim assume $d\ge2$ and [Spectator](Distinctions/Memory/Spectator.lean). Each finite local step can also run on the first wire of a pair with the second untouched, inside a closed monoid of physical pair channels whose units are permitted gates. Compactness lifts limits. The product span makes the two lifted directions inverse and [forces continuity](Distinctions/Memory/MotionLift.lean).

[Registration.moves](Distinctions/Memory/Moving.lean) gives a one-parameter motion $c(t)$ moving any prescribed boundary input $x$ at nonzero velocity $w$. If all reader velocities vanished, even the probability of a sharp test would be constant on the boundary, contradicting its calibrations. Exponentiate a nonzero velocity and use transitivity to transport its starting point to $x$.

Conjugate the lift of $c(t)$ by the original reader $C$. This gives an allowed continuous one-parameter group $F(t)$ on the pair, even when $C$ belongs to a disconnected component. Use the **fixed product** $a_1\otimes r_1$ as input. Then $Z(t)=F(t)(a_1\otimes r_1)=C(c(t)x\otimes b)$. In the derived Euclidean coordinates, [chord_leakage and leakage_limit](Distinctions/Memory/Leakage.lean) give

$$
1-p(t)=\frac{\|Q(c(t)x)-Q(x)\|^2}{4},\qquad
\lim_{t\to0}\frac{1-p(t)}{t^2}=\frac{\|Q(w)\|^2}{4}=\kappa>0,
$$

where $Q$ removes the mass component and takes coordinates. Thus [Registration.onset](Distinctions/Memory/Onset.lean) proves

$$
\lim_{t\to0}\frac{T(Z(t))-T(Z_L(t)\otimes Z_R(t))}{t^2}
=\kappa(a_1-a_0).
$$

The output is nonproduct for every sufficiently small nonzero time. Only first-order motion on the sphere was used to obtain this second-order response.

## What remains open here

* **Existence and composition.** [Selection](Distinctions/Memory/Selection.lean) proves $d=3$ and the single-memory qubit representation under the onset hypotheses, including $d\ge2$. [The reader example](Distinctions/Dimension/Example.lean) verifies the controlled bit flip and its inverse. A complete operational model, the full attainable group and the extension to arrays remain open.
* **Noisy coverage.** With errors bounded away from zero, quantify the deviation from a ball. A natural target is an inner and outer radius ratio in the polar metric, with explicit conditioning assumptions on the bodies and instruments.
* **Control cost.** Bound the length of the finite words and the accumulated disturbance in terms of the two tolerances. Determine which controls admit exact finite synthesis.
* **Experimental witness.** Test the vector identity on multiple preparations with the same $p$, and the quadratic law at both signs of time. A failure of the identity would challenge the registration or branch assumptions before invoking dimension selection.

See the [system theory guide](SYSTEM_THEORY.md) for transfer and finite-pulse results, and the [project guide](README.md) for reproducible checks.
