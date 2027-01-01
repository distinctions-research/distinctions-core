# How a residual trace restricts the dimension

A reader transfers one of two perfectly distinguishable messages to a pointer. Look back at the original memory. Can you still distinguish the two preparations at all?

A swap leaves the same blank in both cases. Now suppose some available reader leaves different residual states, however close. Under the [registration and spectator assumptions](#assumptions-to-inspect), that difference rules out a disk and every ball of dimension four or higher. **The two remaining possibilities are an interval and a three-dimensional ball.**

This is the dimension argument of *Why three directions?*, §10, for the model of [Registration.onset](Distinctions/Memory/Onset.lean). Three other calculations in this guide have separate premises. The [forgetting identity](#2-forgetting-and-records) compares finite probability laws, [capacity reconstruction](#3-capacity-and-signed-transport) starts from signed responses, and the [return meter](#4-finite-returns) takes a complex unitary as input.

## 1. The single-memory theorem

Let $u$ be the normalization functional. The plane $u(x)=1$ has $d=\dim_{\mathbb R}\ker u$ independent directions. Under the hypotheses below, even one pair of distinguishable inputs that leave distinct residuals after successful registration forces $d\in\{1,3\}$.

If two independent directions exist, $d=3$. The normalized state space is affinely equivalent to the complex two-by-two density matrices. Each unit vector $n$ has an available binary readout with probability

$$
p_n(x)=\tfrac12(1+\langle n,x\rangle)=\operatorname{Re}\operatorname{Tr}(\rho(x)\rho(n)).
$$

[Selection.lean](Distinctions/Memory/Selection.lean) separates the conclusions. In `Distinctions.Memory`, `Registration.bit_or_three` gives the alternatives. `Registration.dimension_three` uses $d\ge2$ to exclude the interval. The matrix representation is `Registration.qubit`. [Bloch.lean](Distinctions/Dimension/Bloch.lean) gives the matrix map and inverse, mixture preservation, the equivalence between positivity and the ball inequality, and the identification of unit vectors with trace-one projections. The [geometry guide](MEMORY_GEOMETRY.md) explains the chart and its relation to the preparation space.

### Assumptions to inspect

| Source | Content used by the theorem |
| --- | --- |
| [Body and Pair](Distinctions/Memory/States.lean) | Finite-dimensional real spaces with convex normalized spanning preparations, bilinear products and marginal maps. Conditional tests split the second marginal and separate joint states. |
| [Reader and Access](Distinctions/Memory/Registration.lean) | Pure blank and pointer labels, reversible registration, positive retained branch, sequential decoding, registration at every non-full state and no perfect three-message decoding by the specified tests. |
| [Registration](Distinctions/Memory/Operational.lean) | Compact bodies, a perfectly distinguishable pair, closed pair controls, product span and wiring, permission to run the readers, positive complementary branches and countably many reader templates. |
| [Spectator](Distinctions/Memory/Spectator.lean) | A closed family of pair channels can run each finite local step while leaving the second wire alone. Reversible elements qualify as allowed controls. |
| [The experiment](Distinctions/Memory/Selection.lean) | Two valid inputs of one available reader give opposite certain pointer labels and distinct first marginals. The proof with $d\ge2$ excludes the interval separately. |

**Can the assumptions all hold at once?** The theorem establishes necessity. Constructing a Lean instance of the entire interface remains open. The [two-qubit example](Distinctions/Dimension/Example.lean) verifies one reader in detail. A controlled bit flip with a rank-one blank leaves each basis label readable in both marginals. For an arbitrary input both marginals are diagonal. For the equal coherent superposition, the off-diagonal coefficient $1/2$ survives in the joint $(00,11)$ entry. Applying the inverse restores the input and resets the blank. The remaining work includes covering every boundary state and verifying the required operations on pairs.

### How the proof selects three

The algebraic object to look for is a nonzero equivariant map from directions to skew operators. It assigns an infinitesimal rotation to a direction, compatibly with the symmetries already established for the memory. Steps 1–4 construct it. Steps 5–6 use its commutators to count axes.

1. [TraceMotion](Distinctions/Dimension/TraceMotion.lean) applies the earlier quadratic onset theorem to a fixed product. Both marginals lose purity at every sufficiently small nonzero time. [OneParameter](Distinctions/Fresh/OneParameter.lean) derives differentiability from the continuous group law.
2. [Marginals](Distinctions/Marginals/Tangent.lean) takes the first derivatives of the two outputs. Write $\alpha$ for dependence of first-wire velocity on the partner and $\beta$ for the reverse dependence. The first slices are skew. [Motion](Distinctions/Marginals/Motion.lean) forces $\alpha\ne0$. [Reciprocal](Distinctions/Marginals/Reciprocal.lean) proves $\ker\beta\subseteq\ker\alpha$ for all body generators. If the second wire evolved autonomously, pure inputs there would stay pure. Factorization and a nonconstant test near zero would eliminate the corresponding first-wire response.
3. [Partner](Distinctions/Fresh/Partner.lean) uses a fresh partner on the original allowed curve. Only after this step does [OrbitSpan](Distinctions/Intertwiner/OrbitSpan.lean) transport the identity by first-wire symmetries and extend by linearity. This order avoids assuming that every mathematical change of coordinates is an available control.
4. [Extract](Distinctions/Intertwiner/Extract.lean) chooses a minimal stable subspace on which a fixed first response survives. A single scalar component of the reverse response supplies a vector by Riesz representation. Its kernel is stable and proper, so the first response vanishes there. Its range contains every direction by transitivity. Factoring through it supplies a nonzero equivariant map $j$ from directions to skew operators. No invariant choice of section is required.
5. [Slices](Distinctions/Intertwiner/Slices.lean) and [Bracket](Distinctions/Dimension/Bracket.lean) differentiate equivariance and use the tangent span to obtain the commutator identities. [Peak](Distinctions/Dimension/Peak.lean) excludes a second independent commuting axis. Such an axis would force infinitely many distinct eigenvalues $c/(1+k^2)$ of one finite-dimensional operator, with $c>0$.
6. [Triple](Distinctions/Dimension/Triple.lean) obtains three mutually orthogonal axes from a plane of least speed. [NoExtraPlane](Distinctions/Dimension/NoExtraPlane.lean) rules out a nonzero invariant orthogonal complement. [Three](Distinctions/Dimension/Three.lean) turns the resulting linear bijection into the dimension equation.

The three axes are coordinates of **one memory**. Determining its full attainable rotation group, composing arrays, implementing arbitrary operations and dispensing with product span all require further work. The argument leaves the dimension of spacetime open.

## 2. Forgetting and records

Consider two hypotheses about a pair of bits. Each bit has exactly the same distribution under the two hypotheses. Yet asking whether the bits agree recovers the entire relative entropy $(\log 3)/2$ in the [worked example](Distinctions/Forgetting/Controls.lean). A report can be sufficient even when it discards both individual bit values.

The common probability type is [FiniteProbInfo.Law](Distinctions/Core/FiniteProbInfo.lean). The real-valued relative entropy requires support inclusion. All the following statements are finite.

| File | What to reuse |
| --- | --- |
| [Replacement](Distinctions/Forgetting/Replacement.lean) and [Conditional](Distinctions/Forgetting/Conditional.lean) | `kl_chain` splits total KL into reported and hidden parts. `hidden_mean` evaluates the latter as a mean conditional divergence. `sufficient_iff` tests exact preservation. |
| [Reset](Distinctions/Forgetting/Reset.lean) and [Schedule](Distinctions/Forgetting/Schedule.lean) | A channel preserving the reference can dissipate KL before conditional replacement. `Schedule.budget` sums both losses for time-varying channels and reports with a common stationary reference. `Schedule.no_loss` characterizes equality at every finite horizon. |
| [Fluctuation](Distinctions/Forgetting/Fluctuation.lean) and [Films](Distinctions/Forgetting/Films.lean) | Support correction for the exponential average, a negative tail bound, involutive reversal and the cost of a finite observation history. |
| [Response](Distinctions/Records/Response.lean) and [Repair](Distinctions/Records/Repair.lean) | Compression defect, hidden response rank and renewal weights. The erasure and between-event identities appear as hypotheses where required. |
| [FirstMemory](Distinctions/Records/FirstMemory.lean) and [Leakage](Distinctions/Records/Leakage.lean) | Drift, reserve and waiting costs, and selected algebraic bounds for leakage, witnesses and exceptional rounds. |

In [Swap](Distinctions/Forgetting/Swap.lean) a bit can return in a closed experiment. In the singular case the exponential average is $1/2$. The support correction matters even in these small examples.

## 3. Capacity and signed transport

A signed response matrix raises two different questions. Can we assign a positive capacity to each site so that the weighted response is symmetric? Will nonnegative initial profiles stay nonnegative as the system evolves?

**Symmetry.** In the scalar basis [reconstruct_iff](Distinctions/Capacity/Reconstruction.lean) characterizes the existence of positive capacities $\mu$ with $\mu_i T_{ij}=\mu_j T_{ji}$. Every active edge must have a positive forward-to-reverse ratio, and the sum of the log ratios must vanish around every closed walk. On connected support the capacities are unique up to a common scale. The [symmetric basis](Distinctions/Capacity/Symmetric.lean) instead uses a positive null vector $v$ and capacity $v^2$. Its uniqueness test concerns the nullspace.

**Forward positivity.** The [evolution criterion](Distinctions/Capacity/Evolution.lean) requires nonnegative off-diagonal rates. [Dissipation](Distinctions/Capacity/Dissipation.lean) and [Probe](Distinctions/Capacity/Probe.lean) compute the entropy derivative for positive profiles. When the original response has signs, the absolute values define an **auxiliary experiment**. On connected support its initial dissipation vanishes exactly at proportional volume. This does not make the original signed generator stochastic.

[Controls](Distinctions/Capacity/Controls.lean) checks an inconsistent triangular loop, a negative balanced response and two disconnected components with incompatible volume. [Symmetric](Distinctions/Capacity/Symmetric.lean) also gives ambiguity on complete signed support.

## 4. Finite returns

A unitary $W$ acts on a payload of dimension $n$. How much damage can a meter assign to this return if a phase enters its experiment only once?

[Scalar](Distinctions/Return/Scalar.lean) derives the first harmonic from a fixed sesquilinear readout of $x+zy$ for $|z|=1$. A zero minimum at $z=1$ eliminates the sine term. The two-excursion response $1-\operatorname{Re}(z^2)$ fails the same one-use condition.

[Meter.classify](Distinctions/Return/Charge.lean) assumes a common scalar law, additive accounting on diagonal slots, and the cut rule for arbitrary unitary segments. It yields one $c\ge 0$ for every unitary $W$ of the given size. [Diagonal](Distinctions/Return/Diagonal.lean) proves the unitary spectral decomposition using the commuting Hermitian parts. [Damage](Distinctions/Return/Damage.lean) proves the squared norm identity, nonnegativity, reversal symmetry and rigidity. Together these give

$$
D(W)=c\,[n-\operatorname{Re}\operatorname{Tr}W]
     =\frac c2\sum_{i,j}|(I-W)_{ij}|^2.
$$

`half_meter` supplies a consistent example with $c=1/2$. [Periods](Distinctions/Return/Periods.lean) proves that a phase-blind scalar law calibrated at identity forces zero charge even without a one-use restriction. For a sensitive meter, zero charge at every tested length with greatest common divisor one forces the elementary unitary to be identity. The implicit Cayley equation then forces the generator to vanish.

[Meter.response](Distinctions/Return/Charge.lean) connects the classification to [survival_deriv](Distinctions/Return/Survival.lean). Assume an entrywise derivative $T'(0)=-D(W) B$ and $\operatorname{Tr}(T(0)^m)>0$. With $T=T(0)$, differentiating the normalized trace of the ordered product gives

$$
-\left.\frac{d}{d\epsilon}\log S_m(\epsilon,W)\right|_{0}
=m\,\frac{\operatorname{Tr}(B T^{m-1})}{\operatorname{Tr}(T^m)}\, D(W).
$$

The multiplier $m$ counts the possible positions of a single insertion. [Challenged](Distinctions/Return/Challenged.lean) expresses the coefficient as a mean over returning edges with nonnegative weights. [Profile](Distinctions/Return/Profile.lean) treats finite mixtures of lengths, pooled derivatives, size bias and cancellation for an inverse-length signal. Changing the placement of challenges can therefore change the length dependence. The calculation also assumes the slope law, a coherent bypass and a readiness model.

## 5. Reproduction and extension

Use the pinned toolchain and manifest in this directory. The first two commands check local infrastructure and the source graph. The last command verifies proofs.

~~~sh
python3 -B -m unittest test_check
python3 check.py --sources-only
lake exe cache get
python3 check.py
~~~

* Add a small module at the lowest layer that needs its imports. Use `lake build Distinctions.Memory.Selection` or another specific target during development. Run `python3 check.py --sync-root` after adding modules. It regenerates the root import list, then runs all checks.
* [Contracts](Distinctions/Checks/Contracts.lean) restates the public applications of dimension selection, qubit readout, signed capacity and the amplitude-based return law. It catches changes that make these applications require more assumptions. It cannot establish that a structure definition is physically appropriate or inhabited.
* [Audit](Audit.lean) checks transitive dependencies against `propext`, `Classical.choice` and `Quot.sound`. [Replay](Replay.lean) loads upstream prerequisites separately and resubmits safe total local declarations through Lean's kernel in module order. It verifies presence of every project theorem, including private and generated declarations. [check.py](check.py) compares the audit and replay totals and checks the module count. Both checks trust the installed kernel and its upstream dependencies.
* The [verifier regressions](test_check.py) use temporary projects and simulated process output. They cover stale roots, missing imports, cycles, rejected proof escapes, root preservation and misleading success output. The mathematical examples are built as normal project modules.

### Next proof obligations

1. **Exhibit the whole experiment.** Build a concrete two-qubit `Pair` over Hermitian real spans, including the spanning and conditional separation proofs. Supply reversible registration at every boundary point, the capacity argument, fresh wiring and a spectator channel implementation. Apply `dimension_three` on that instance as a consistency test.
2. **Identify actual motions.** Distinguish operationally approximable rotations from the larger family used to transport identities. Establish the full connected action in dimension three, then address extensions to composite memories and the hidden-direction case.
3. **Quantify finite sensitivity.** Derive spectral error bounds for the return coefficient with explicit primitivity and gap assumptions. Vary the challenge support independently of the payload and retain the distinction between survival and expected count.
4. **Identify the missing hypotheses for gravity.** The exact finite field branches, boundary selection, continuum estimates and any Einstein limit require additional proofs. Neither single-memory dimension nor finite return sensitivity supplies them.
