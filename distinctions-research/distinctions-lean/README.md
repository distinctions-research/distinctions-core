# Distinctions in Lean 4

[Proof index](../maps/lean/README.md) · [Run the checks](#reproduce-the-checks) · [Shared mathematics](#shared-mathematics) · [Open problems](FOLLOW_UPS.md) · [Repository](../README.md)

An affine binary test answers yes with certainty at one state of a memory and no with certainty at another. **What can it say about a third state?** In ball coordinates the answer takes one line. Let $u$ be the state giving a certain yes. It lies on the unit sphere. At $v$ the probability of yes is $p=(1+u\cdot v)/2$. The longer argument explains why you may choose ball coordinates in the first place.

| To inspect | Read | Check in Lean |
|---|---|---|
| Exact and approximate readiness | [Why one sixteenth stays ready](../Guide/FiveVisits.md) | [Rank identity](Distinctions/Observer/EncounterRank.lean) and [conditional floor](Distinctions/Observer/EncounterFloor.lean) |
| Spin visits | [Compare sizes](../Reader/visits.html) | [Independent arms](Distinctions/Observer/EncounterCone.lean) and [sixteen spins](Distinctions/Observer/EncounterCycleExample.lean) |
| A new partner | [Promised inputs](../Guide/Partners.md) | [Optimal guarantee](Distinctions/Observer/EncounterPartnerOptimum.lean) and [actual trajectories](Distinctions/Observer/EncounterTrafficGaps.lean) |
| What a carrier keeps | [Angular record](../Guide/AngularRecord.md) and [loans](../Guide/Lending.md) | [Four modes](Distinctions/Observer/EncounterAngularTight.lean) and [reciprocal operation](Distinctions/Observer/EncounterLoanOverlap.lean) |
| Deadlines and returning jobs | [Eight crossings](../Guide/Renewal.md) | [Shell guarantee](Distinctions/Observer/RenewalCycle.lean) and [job obstruction](Distinctions/Observer/RenewalStale.lean) |
| A receiver with one visit | [The two-copy test](../Guide/Access.md) | [Necessity](Distinctions/Observer/RenewalAccess.lean) and [qubit construction](Distinctions/Observer/RenewalAccessGate.lean) |
| Correlated signs on a grid | [One traveler](../Guide/Frontier.md#one-traveler-cannot-count-the-innovations) | [Path bijection](Distinctions/Observer/RenewalParityPath.lean) |
| Unknown partners and Bell mixtures | [How to count the occupied directions](../Guide/Pairings.md) | [Four equivalent tests](Distinctions/Observer/MatchingCriterion.lean) and [sharing gate](Distinctions/Observer/ServiceGateSharing.lean) |
| A coherent program waiting for a reset | [The first fault](../Guide/FirstFault.md) | [Dimension bound](Distinctions/Observer/FirstReplacement.lean) |
| Late flags and a changing law | [Three visits](../Guide/FirstFault.md#which-report-can-arrive-late) | [Deadline optimum](Distinctions/Observer/DeadlineOptimal.lean) and [probe cost](Distinctions/Observer/ProbeRun.lean) |
| Occupied registers and changing partners | [Two trials and a loop](../Guide/Occupied.md) | [Transfer optimum](Distinctions/Observer/TransferBell.lean#L74) and [selector fidelity](Distinctions/Observer/PartnerChangeOptimum.lean#L79) |
| Evidence of a shared past | [What can two survivors prove?](../Guide/Occupied.md#what-can-two-survivors-prove) | [Joint test](Distinctions/Observer/FormationYield.lean#L27) and [PPT optimum](Distinctions/Observer/FormationOptimum.lean#L35) |
| Contacts and memory | [Which past does the switch read?](../Guide/Contacts.md) | [Delivered signal](Distinctions/Observer/MemorySwitchSignal.lean#L60) and [exchange witness](Distinctions/Observer/PersistenceGradientWitness.lean#L56) |
| Encoding after a mistake | [The fourth visit](../Guide/Repair.md) | [Quantum minimum](Distinctions/Observer/LearnerOptimal.lean), [unequal budgets](Distinctions/Observer/CollisionSchedule.lean) and [Hamiltonian](Distinctions/Observer/LearnerSpectrum.lean) |
| Preparation costs and cold matter | [How much must be ready?](../Guide/Supply.md) | [Recovery](Distinctions/Observer/FormationRecovery.lean) and [correlation time](Distinctions/Observer/ColdTime.lean) |
| The probability calculation | [One-minute film and derivation](../Films/README.md) | [The two extrema fix the test](Distinctions/Memory/RoundEffects.lean#L31) |
| The shape of a two-message memory | [Reversible registration](MEMORY_GEOMETRY.md) | [Ball coordinates and boundary motions](Distinctions/Memory/Geometry.lean) |
| The dimension of that ball | [How a residual trace restricts the interaction](SYSTEMS_FOUNDATIONS.md) | [Quadratic onset](Distinctions/Memory/Onset.lean) and [dimension one or three](Distinctions/Memory/Selection.lean) |
| How much a single probe can reconstruct | [From clicks to positive kernels](SYSTEM_THEORY.md) | [Four signed words](Distinctions/Probe/SignedCounts.lean) |
| A joint signal invisible to both readers separately | [Two-reader experiments](RETURN_AND_ACCESS.md) | [Order criterion](Distinctions/Blind/Selection.lean) |
| Which window sizes suffice to recover a signal | [Pointwise recovery and spectral detection](RETURN_AND_ACCESS.md#pointwise-reconstruction) | [Four sizes](Distinctions/Flight/Windows.lean) and [conditional spectral exclusion](Distinctions/Radiation/Silence.lean) |

For an example with a sharp bound and an explicit optimizer, try the [external witness](Distinctions/Physics/Witness.lean) and its [equality case](Distinctions/Physics/Saturation.lean). For a finite search, inspect [which reversals have zero cost](Distinctions/Arrow/Cost.lean).

From the repository root, look up a theorem by suffix and inspect what it depends on.

~~~sh
python3 tools/find.py --show Registration.bit_or_three
~~~

[Distinctions.lean](Distinctions.lean) imports this entire library. The [three earlier projects](../Guide/Formalization.md) have separate builds and counts.

[Finite problems](#combinatorics-probability-and-observers) · [CHSH and recoil](#the-physics-of-a-record) · [Relays](#signals-and-cones) · [Formation](#how-a-system-forms) · [Permutation audits](#distinctions-50)

## Time and the next reader

A machine receives the same instruction each day. How much internal space does it need if an experimenter may stop it on any day? The [clock example](../Books/CLOCKS.md) works through 24 days. [ForcedClock](Distinctions/Observer/ForcedClock.lean) gives the dimension bound, an age measurement and two stopping laws.

Now let a second reader ask whether each supplier is ready. [Protecting the answer](Distinctions/Observer/ProtectedReadout.lean) limits how much a first reader can use a missed route. Two changes to the experiment lead to different bounds. [Shutter](Distinctions/Observer/Shutter.lean) dephases the input. [Forecast](Distinctions/Observer/Forecast.lean) bounds the size of timing programs using pairwise overlaps. The [successor guide](../Books/SUCCESSORS.md) gives the respective tests.

Under **approximate** protection, how long can a supplier stay unready? Compare [two tests and a delayed job](Distinctions/Observer/RepairLaw.lean) with [three tests on ordinary jobs](Distinctions/Observer/ThreeRepair.lean). The [repair guide](../Books/REPAIR.md) derives a finite survival bound and identifies the outstanding conditions on an implementation.

[Crossed wires and frequency probes](../Books/CONNECTIONS.md) collects two examples where pair tests miss a constraint. For crossed wires, [RawService](Distinctions/Observer/RawService.lean) turns safety of a single crossed miss into an averaged score bound, and [RawScore](Distinctions/Observer/RawScore.lean) finds the exact scalar threshold. [ToneExchange](Distinctions/Observer/ToneExchange.lean) studies phase slips on independent frequency probes.

## When one signal returns

One packet checks two routes for agreement on [the span of its trajectory](Distinctions/Observer/ReturnLoss.lean). To identify a receiver beyond that span, inspect which additional inputs are available. The [return guide](../Books/RETURNS.md) separates the spectral and mixing assumptions from the algebra.

- Can a return meter detect a nontrivial unitary? Under the [finite meter axioms](Distinctions/Return/Charge.lean), one nonzero scalar phase reading ensures that only the identity gives zero. A meter blind to every scalar phase is blind to every unitary.
- [DarkPort](Distinctions/Observer/DarkPort.lean) gives the obstruction for two energies and bounds failure under stated block estimates.
- [Receiver](Distinctions/Observer/Receiver.lean) constructs the matched reverse for coherent reception with a stationary marginal. The two-level example detects a misplaced adjoint.
- Related calculations cover [record compression](Distinctions/Observer/Weight.lean), [response horizons](Distinctions/Observer/Horizon.lean) and [scalar residues](Distinctions/Observer/Residues.lean).

## Reproduce the checks

With Git, elan and Python 3 installed, run these commands from the repository root.

~~~sh
cd distinctions-lean
lake exe cache get
python3 check.py
~~~

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.19.0 and Mathlib v4.19.0 with its transitive revisions. Set `LEAN_NUM_THREADS=2` if memory is limited. Some finite checks use `decide +kernel` and can take longer than the surrounding proofs.

[check.py](check.py) verifies import coverage and the Lean version, scans for proof escapes and runs `lake --wfail build`. It then asks two questions.

1. **Which axioms does each proof use?** [Audit](Audit.lean) follows dependencies transitively. It allows `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses remain obligations for the caller. For example, an application of the general [two-deletion bound](#two-deletions) can require a combinatorial estimate.
2. **Will the kernel accept the stored declarations again?** [Replay](Replay.lean) starts from a fresh environment containing the upstream prerequisites. The driver checks the module count and requires audit and replay to agree on the number of theorems, including private proofs and generated helpers.

After adding a module, use `python3 check.py --sync-root` to rebuild the import list and rerun verification. Run `python3 -B -m unittest test_check` for the driver tests. [Contracts](Distinctions/Checks/Contracts.lean) guards selected theorem applications against changes in their hypotheses.

## Shared mathematics

| Module | Main statements and conventions |
| --- | --- |
| [FiniteLanguage](Distinctions/Core/FiniteLanguage.lean) | For a factorial language with $m$ residuals, `duration_iff_cycle` and `finite_test_iff_cycle` characterize unbounded survival in the unordered residual-pair graph. In the absence of a reachable cycle, `surviving_length_lt` gives length strictly below $\binom{m}{2}$. `Realization.cross_splice_bound` works for nondeterministic presentations. `residual_bound` uses unique present states. |
| [FiniteProbInfo](Distinctions/Core/FiniteProbInfo.lean) | Real probability weights on arbitrary finite types, mean, variance, covariance, Jensen and log-sum inequalities. Finite real KL requires support inclusion. `kl_eq_zero_iff` proves the equality criterion and `kl_map_le` proves data processing for deterministic maps. |
| [FiniteGroupAvg](Distinctions/Core/FiniteGroupAvg.lean) | `fixed_iff`, `idempotent`, `orthogonal` and `commutes` describe subgroup averaging. Orthogonality uses inner-product preservation and commutation uses normality. `commutant_mono` gives the inclusion for commutants. `inventory` proves invariance under reordering after projection onto commutator invariants. |
| [FiniteMatrixQuantum](Distinctions/Core/FiniteMatrixQuantum.lean) | Complex matrices indexed by finite types, density matrices, binary contractions, trace pairing, partial trace with preservation of positivity and trace, and Pauli algebra. `XZ_same_channel` exhibits global-phase cancellation. |

### Finite-group inventory decay

[Estimator](Distinctions/Physics/Estimator.lean) gives the combined statement `word_contraction`. An inventory keeps the number of occurrences of each letter and discards the order. A generating alphabet fixes a common positive block length $B$. Each full-support block law admits a single $0\leq\alpha<1$ for which the mean squared prediction error at time $t$ is at most

$$
\alpha^{\lfloor t/B\rfloor}\,\lVert v-\Pi v\rVert^2.
$$

The theorem constructs both conditional means from fiber sums, including null fibers. It uses an isometric action, independent full blocks and a remainder, a report determined by the block observations and remainder, and a representative word with the reported inventory. [Inventory](Distinctions/Physics/Inventory.lean) proves the loss from two orderings and gives the rate $1-\delta/4$ for minimum block mass $\delta$. [Blocks](Distinctions/Physics/Blocks.lean) handles coarsening into a single report. Almost-sure convergence and compact groups remain outside this argument.

## Combinatorics, probability and observers

### Two deletions

Suppose the origin stays in the convex hull of a finite labelled configuration after erasing at most two labels. How few labels can we retain while preserving this guarantee? Repeated points still count separately. Write $f(d,2)$ for the least size that works uniformly in dimension $d$.

For $d\geq1$, set $a=\lfloor(2(d+2)+2)/3\rfloor$. The local library studies the following bound, proved exact for finite sets in the separate project below.

$$
f(d,2)=\max\left\{3(d+1),\ a+(d+2-a)\binom{a}{2}\right\}.
$$

[SmallDimensions](Distinctions/TwoDeletions/SmallDimensions.lean) proves `small_certificate_exact`, giving **6, 9 and 12** in dimensions 1, 2 and 3. In every positive dimension, [Uniform](Distinctions/TwoDeletions/Uniform.lean) proves `bracket`. The displayed expression is a lower bound and a sufficient size is

$$
\max\left\{3(d+1),\ d+2+\left\lfloor\frac{(d+1)^2}{4}\right\rfloor+
\left\lfloor\frac{4(d+1)^3}{27}\right\rfloor\right\}.
$$

**What the local Lean 4.19.0 proof assumes for $d\geq4$.** `certificate_exact_restricted` needs only `ResidualUpper d`. The [reduction](Distinctions/TwoDeletions/Reduction.lean) and [fan estimates](Distinctions/TwoDeletions/FanBound.lean) leave rank-at-most-$d$ critical hypergraphs with transversal number three for which **every** legal choice of witness pairs satisfies [`Pairs.Intermediate`](Distinctions/TwoDeletions/Residual.lean). A single legal choice outside this class rules out the family as a counterexample.

[Geometry](Distinctions/TwoDeletions/Geometry.lean) gives `hull_exact_two` and `certificate_exact_two` via the stronger `VmaxThree d` premise for $d\geq2$. [Optimum](Distinctions/TwoDeletions/Optimum.lean) states it to match XunDi Bai’s `SetPair.vmax_three` from the Tuza set-pair formalization. The upstream proof targets a different Lean release and is not imported here. The [lower constructions](Distinctions/TwoDeletions/Exact.lean) and the tetrahedron bound `certificate_tetrahedron`, $4(t+1)\leq f(3,t)$, are independent of that premise.

**Separate verification on Lean 4.37.1.** In `distinctions-core` at `20fa6b1`, `barany_kalai_two` proves the formula for finite sets of distinct points and arbitrary targets in every positive dimension. It imports Bai’s theorem. The [verification note](../Systems/Two_Deletions.pdf#page=9) identifies the proof and its source. This settles the first part of Bárány–Kalai Problem 7.4. The second part varies the number of losses in dimension three and remains open here.

### Autonomy and emergence

| Entry point | What is proved | Scope |
| --- | --- | --- |
| [Crossing](Distinctions/Autonomy/Crossing.lean) | `Visits.crossing` gives $F_i-H_{i-1}=n_i^2\operatorname{Cov}_i(A,C)$ with the common reserve correction. | Uses finite pooled visits and the incoming balance equation. |
| [Intervals](Distinctions/Autonomy/Intervals.lean) | `optimal_intervals` maximizes the interval sum by placing consecutive splits in the middle, with end gaps differing by at most one. | Monotone surjective prefix counts and interval weight base $\kappa\ge1$. Optimization of the full cap-corrected lifetime remains open. |
| [Repair](Distinctions/Autonomy/Repair.lean) | `feedback`, `lifetime_bound`, `parity_attains` and `zero_value` treat paired marks, tracking and alternating repair. At zero reversible statistic the alternating solution attains the tracking bound. | Uses the specified arrival-count constraints. Derivation from continuous-time dynamics remains open. |
| [HalfWindow](Distinctions/Emergence/HalfWindow.lean) | `insertionWeights_eq` gives the ordering matrix. Both inverse identities are proved. `recover_ratios` recovers $v/u$ and $b/a$, and `raw_false_positive` checks the selection effect. | Uniform insertion ranks and the finite product model. |
| [WindowPaths](Distinctions/Emergence/WindowPaths.lean) and [SmallTime](Distinctions/Emergence/SmallTime.lean) | `joint_poisson` gives the two-window law. `accepted_expansion`, `placement_expansion` and `parity_expansion` give small-time estimates. `observed_ratios` recovers the ratios from limiting observations. | A bounded common clock, finite hidden state, virtual transitions, rejection of forbidden events and positive state-dependent postselection. |
| [Information](Distinctions/Emergence/Information.lean) | `information_limit` identifies $\lim_{t\downarrow0} I(t)/t$. `coefficient_pos` and `information_pos` give a positive coefficient and positive information for sufficiently small $t>0$ when $v\ne u$. | The leading coefficient is proved. Quantitative control of the next term remains open. |
| [Influence](Distinctions/Emergence/Influence.lean) | `witness_iff_path` equates a response/readout witness with two directed influences on three distinct coordinates. | Positive Boolean rates, with a word transporting the context between tests. |

### Before Observers and Which Reversal

- [Cube](Distinctions/BeforeObservers/Cube.lean) starts with the graph after marked vertices have been removed. `intrinsic_recover` reconstructs coordinates from incidence of opposite square edges, connectivity, cardinality and commuting steps. `recognized_iff`, `unique_coordinates` and `two_components` give the converse, uniqueness up to permutations and bit flips, and the cut after deleting a direction.
- [Maintenance](Distinctions/BeforeObservers/Maintenance.lean) proves `motzkin_straus` by moving mass onto a clique and `maintenance_peak` gives the sharp value $\beta(1-1/\omega)/4$. The stochastic lifetime estimates for $T_N$ in the logarithmic, cube-root and exponential regimes remain open.
- Among the **764** involutions on eight states, exactly **2** reverse the symmetric example at zero cost. The asymmetric example admits **none** (`zero_cost_counts`). [Involutions](Distinctions/Arrow/Involutions.lean) verifies the enumeration (`total_involutions`) with no omissions or duplicates. [Cost](Distinctions/Arrow/Cost.lean) connects the finite test to real edge KL.

## The Physics of a Record

### Operators and CHSH

In a Clauser–Horne–Shimony–Holt (CHSH) experiment, each party chooses between two binary measurements. A score above 2 violates the classical bound. Whether a fragment of the environment can predict an outcome puts a second constraint on that score.

- [Sharp](Distinctions/Physics/Sharp.lean) proves `sharp_broadcasting` from four positive joint effects with a sharp marginal. It gives $PQ=QP=M_{11}$. [Tensor](Distinctions/Physics/Tensor.lean) proves `fragment_complementarity` for anticommuting axes and separate reflection tests.
- [CHSH](Distinctions/Physics/CHSH.lean) proves `bell_square` for reflections and `tsirelson` for arbitrary binary contractions in finite dimensions. [Swaps](Distinctions/Physics/Swaps.lean) computes the score on the multiplicity qubit. [ThreeSpin](Distinctions/Physics/ThreeSpin.lean) derives those matrices from literal permutations of three spins, identifies the symmetric complement (`fixed_iff`) and proves the collective action (`spin_action`). With three spins per party, `state_invariant` and `physical_chsh` give a state invariant under independent collective $SU(2)$ rotations and score $5/2$ without postselection.
- [Product](Distinctions/Physics/Product.lean) solves the compressed two-qubit problem. [Gram](Distinctions/Physics/Gram.lean) transports binary tests between finite vector families with the same Gram matrix, including singular cases. [Branches](Distinctions/Physics/Branches.lean), [BranchTests](Distinctions/Physics/BranchTests.lean) and [BranchBias](Distinctions/Physics/BranchBias.lean) implement the reduction and discrimination on both sides.
- **When does the fragment permit a violation?** Consider two equal-amplitude product branches with arbitrary normalized complex fragment and environment vectors in finite dimensions. Let $D_F,D_E$ be the spectral trace distances between the two conditional states on each subsystem. After discarding the environment, a violation is possible exactly when $D_F>D_E$. In [BranchTrace](Distinctions/Physics/BranchTrace.lean), `trace_threshold` gives the attained maximum $2\max\{1,\sqrt{1+D_F^2-D_E^2}\}$. This includes identical and orthogonal vectors.
- **Why assume product branches?** With correlations, $D_F>D_E$ can hold without a violation. In [Flags](Distinctions/Physics/Flags.lean), `flag_counterexample` proves $D_F=7/10$, $0.6321<D_E<0.6322$ and maximum CHSH score exactly $2$, with both distinguishabilities expressed as optimal binary biases.

### Sharp external witness bound

Suppose one observer can predict a qubit measurement from a distant fragment. How large a CHSH score can the qubit still achieve with another fragment?

[Witness](Distinctions/Physics/Witness.lean) proves `external_witness` for a mixed state of a qubit and two arbitrary finite fragments. The witness predicts a traceless qubit reflection with mismatch at most $\varepsilon\leq 1/2$. The CHSH tests and the external predictor may be binary contractions. Then

$$
\lvert S\rvert\leq 2\sqrt{1+4\varepsilon(1-\varepsilon)}.
$$

Perfect prediction caps the score at $2$. At error $1/2$, the bound reaches $2\sqrt 2$. [Saturation](Distinctions/Physics/Saturation.lean) proves `external_witness_attained` by constructing a three-qubit state and measurements with exactly that error and score for every $\varepsilon\in[0,1/2]$.

### Discrimination, speed and recoil

[SpeedHelstrom](Distinctions/Physics/SpeedHelstrom.lean) defines trace distance by half the sum of absolute eigenvalues of the state difference. `helstrom` gives the attained minimum equal-prior error $(1-D)/2$, and `trace_contraction` proves contraction under partial trace. The same distance appears in `trace_threshold` above.

For matrix evolution $U_t=\exp(-itG)$, `trace_speed_limit` gives

$$
\arcsin D(\rho_s,\rho_t)\leq |t-s|\sqrt{\operatorname{Var}_\rho(G)}.
$$

The proof differentiates the [unitary evolution](Distinctions/Physics/SpeedUnitary.lean), applies the [mixed-state variance inequality](Distinctions/Physics/SpeedVariance.lean) and takes a limit of [damped arcsines](Distinctions/Physics/SpeedAngle.lean) to cover the endpoints.

[RecoilDynamics](Distinctions/Physics/RecoilDynamics.lean) treats specified readouts. In [RecoilTrace](Distinctions/Physics/RecoilTrace.lean), `ProbeSystem.trace_recoil` chooses optimal tests on the reader marginals. Write $D_j$ for their trace distance at parameters $s$ and $s+d/\hbar$. With at most $k$ readers per cluster,

$$
\Delta\operatorname{Var}(P)\ \geq\ \frac{\hbar^2}{k d^2}\sum_j \arcsin^2 D_j.
$$

The finite model allows a mixture with a different partition in each component. Tensor support and product conditions across cluster cuts imply locality and factorization of cross moments. The input is independent across particle and probe, and the final observable is specified as $P\otimes I-I\otimes B$. Deriving that impulse law for an unbounded pointer remains open.

- [RecoilSharp](Distinctions/Physics/RecoilSharp.lean) proves `trace_saturation` at $k=1$ for every finite list of errors in $[0,1/2]$, using the actual exponential and one-spin marginals.
- `trace_packed_recoil` uses a total distinguishability deficit. For $R>0$ perfect records, `perfect_recoil` strengthens the multiplier $R/k$ to $\lceil R/k\rceil$ in front of $(\hbar^2/d^2)(\pi/2)^2$. In [RecoilPacking](Distinctions/Physics/RecoilPacking.lean), `hundred_record_depth` shows that 100 perfect readers at variance budget $(\hbar^2/d^2)25\pi^2/16$ require **$k\geq17$**.
- [RecoilNoise](Distinctions/Physics/RecoilNoise.lean) proves `depth_from_subset`. The same depth bound holds if any 97 readers have total optimal error at most $1/100$. In particular `noisy_hundred_depth` permits average optimal error up to 0.01% across 100 readers.

## Signals and cones

[Order](Distinctions/Cones/Order.lean) proves `order_test`, the equivalence of a detectable signal, an order effect and a nonzero commutator with a source operator. The source is a qubit. Product preparation families must span the relevant spaces. `pauli_witness` reduces the source test to $X$ or $Z$, and `no_signal_channel` covers local trace-preserving Kraus operations on correlated states.

### From a controlled gate to a serial relay

1. [Cut](Distinctions/Cones/Cut.lean) computes the partial trace of the gate for a fixed input bit and independent target. [Phase](Distinctions/Cones/Phase.lean) proves `single_cut` even with a finite auxiliary system correlated with the receiving qubit. [Single](Distinctions/Cones/Single.lean) attains the bound with one qubit. [Capacity](Distinctions/Cones/Capacity.lean) proves the optimum over target states exists.
2. [Double](Distinctions/Cones/Double.lean) proves `double_both_ways`. A first use writes to the target, a local unitary encodes into an eigenbasis, and a second use returns a perfectly distinguishable phase. [DoubleProtocol](Distinctions/Cones/DoubleProtocol.lean) realizes every binary channel and proves `implemented_eq` for the measured relay.
3. [Records](Distinctions/Cones/Records.lean) proves multiplication of binary probability gaps. [Allocation](Distinctions/Cones/Allocation.lean) and [Serial](Distinctions/Cones/Serial.lean) prove `serial_formula`. For $h$ links and $T\geq h$ uses, double the weakest links first. The optimal gap is the product of the strongest $\max(2h-T,0)$ single-use coefficients. For example, five uses on three links leave just the strongest coefficient in the product. Six suffice for certainty.

For coherent AND lifts, `implemented_profile` gives worst optimal gap $2^{-\max(2h-T,0)}$. The [directional gate](Distinctions/Cones/Direction.lean) with blocks $(Z,Z,I,X)$ attains 1 forward and $2^{-h}$ backward at $T=h$. For its reverse chain `serial_certainty` gives certainty exactly when $T\geq2h$. These chain converses use a **classical bit between successive links**. Arbitrary interleaving and coherent memory across links remain open.

## How a System Forms

### Four-slot first passage

[Finite](Distinctions/Formation/Finite.lean) checks the rates and all 72 live configurations. [Uniqueness](Distinctions/Formation/Uniqueness.lean) proves uniqueness of the real Bellman solution. [Uniformization](Distinctions/Formation/Uniformization.lean) and [FirstPassage](Distinctions/Formation/FirstPassage.lean) construct a rate-50 clock chain, normalize finite path weights, bound survival by $(99/100)^n\,\mathrm{ticks}(x)$ and prove that the first-hit probabilities sum to one. `duration_hasSum` identifies the expected duration with the Bellman solution. For the aligned start, `aligned_duration` gives

$$
\sum_{n\geq0}\frac{n}{50}\Pr(N=n)=\frac{191639237}{123475200}.
$$

This is an expectation computed from the clock count $N$. Construction of a continuous-time sample-path measure is separate.

### Critical launch and variational price

The launch estimate is conditional on a trajectory. The price estimate holds uniformly throughout the resulting numerical interval, whether or not a trajectory exists at each value.

[Launch](Distinctions/Formation/Launch.lean) and [Barriers](Distinctions/Formation/Barriers.lean) prove $0.26039<z<0.26046$ for any `CriticalCurve` with $z\geq0$ and $g(0)=z^2$. Existence of such a curve and identification of the basin boundary remain open.

[AnalyticGiant](Distinctions/Formation/AnalyticGiant.lean) proves existence and uniqueness of the positive solution $\alpha=1-e^{-2\alpha}$ and places it in $(0.79681,0.79682)$. Let $W$ take values $63/65$ and $3/5$ with probabilities $13/25$ and $12/25$. [AnalyticTilt](Distinctions/Formation/AnalyticTilt.lean) bounds $\phi(t)=\mathbb{E}\log\cosh(tW)$ and its derivative by rational enclosures. For **every** $z$ in the launch interval, [AnalyticPrice](Distinctions/Formation/AnalyticPrice.lean) proves

$$
0.0960319\ <\ \sup_{t\geq0}\frac{tz-\alpha\phi(t)}{\log 2}\ <\ 0.0960869.
$$

`optimizer_interval` places the unique maximizer in $(0.529,0.53)$. `refined_price` bounds the full supremum using a supporting line. `price_of_critical_curve` composes this with the launch theorem. `price_sensitivity` and `uniform_width` show that an interval covering every launch in the given bracket must have width greater than 0.0000534. Identifying this expression in bits per part with the operational coding threshold remains an additional theorem.

## Distinctions 50

An auditor suspects someone permuted the profiles assigned to a table of sites. Each Boolean probe checks one site. The task is to decide whether the table changed. Two 37-site examples show that their rank profiles alone cannot price the audit.

[Adaptive](Distinctions/Fifty/Adaptive.lean) proves `budget_iff_order` for finite adaptive Boolean audits of the identity permutation. Following the identity path produces a fixed identifying trace. Conversely a fixed trace gives a decision tree. [Recurrence](Distinctions/Fifty/Recurrence.lean) characterizes feasible budgets by the cost of isolating one site and solving the remaining problem, even when some sites cannot be isolated.

[Counterexample](Distinctions/Fifty/Counterexample.lean), [Audit](Distinctions/Fifty/Audit.lean) and [Quadratic](Distinctions/Fifty/Quadratic.lean) give the following exact worst-case probe counts. Each profile uses eight bits.

| Table | Rank profile | Parity | Quadratic |
| --- | --- | --- | --- |
| `easy` | $(1,9,37)$ | 64 | 36 |
| `hard` | $(1,9,37)$ | 65 | 36 |

[Random](Distinctions/Fifty/Random.lean) proves `tape_prices`. Randomized trees with certainty and a worst-case cap have the same optima. Typical tapes may depend on the input permutation. [Expected](Distinctions/Fifty/Expected.lean) proves `expected_prices` on any probability space. The same counts are optimal for worst-case expected cost under almost-sure correctness, even without a uniform depth cap. Bounded error remains open.
