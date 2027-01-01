# From measured clicks to a comparison space

Run a sequence of pulses forwards and backwards. Flip every sign and repeat both runs. Under the fourth-difference bound below, averaging these four readings gives a quadratic estimate. Reversing the sequence swaps the order of every pair, so the experiment can skip all other permutations.

The [four-word calculation](Distinctions/Probe/SignedCounts.lean) sits between two distinct uses of rank. A bound on the response to **one inserted control** limits the error. The rank of the [limiting kernel](Distinctions/Probe/Comparison.lean) determines how many coordinates the eventual comparison space needs. Keeping these ranks separate matters when several probes run in parallel.

This guide follows three manuscripts. *When Observers Compare* gives a representation theorem. *One Local Probe* builds its input from experiments. *What a Memory Must Do* asks a related question about [transferring arbitrary states after calibrating two answers](Distinctions/Memory/Transfer.lean). The [project guide](README.md) includes [build and audit commands](README.md#reproduce-the-checks) for all three. Lean names below are relative to `Distinctions`.

## When Observers Compare

Encode histories by group elements. Suppose $f$ assigns each history a real response with $f(1)=1$. Insert a move $m$ between $g$ and $h$ on a fair coin toss. The replacement law asks the average response to factor

$$
\frac{f(gh)+f(gmh)}{2}=f(g)f(h).
$$

[`comparison_iff`](Distinctions/Comparison/Representation.lean) proves that the following three conditions are equivalent (Theorem 1).

1. The group embeds in a larger one with a bounded response extending $f$ and satisfying replacement.
2. Every finite matrix $[f(g_i^{-1}g_j)]$ is positive semidefinite.
3. A real orthogonal action with a distinguished unit vector represents $f$ as the overlap of that vector with its translate.

For the implication from replacement to positivity, [`Replacement.posSemidef`](Distinctions/Comparison/Positive.lean) allows repeated histories and signed coefficients. The proof uses [moments on finite-dimensional profile balls](Distinctions/Comparison/Moments.lean). Starting from positivity, the construction of the cyclic inner product space works before completion.

**How many coordinates?** [`PositiveKernel.minimum_dimension`](Distinctions/Comparison/Dimension.lean) finds a list of distinct histories whose Gram rank equals the least model dimension whenever the ranks are bounded. `unbounded_lists` gives every natural rank in the other case.

**Why a fair coin?** [`two_moves`](Distinctions/Comparison/TwoMoves.lean) proves Theorem 1A. With independent profiles, the rank-one and blank calibrations force a fair coin. Both moves preserve the blank profile and their relative move satisfies replacement. The independence premise matters because identical moves can preserve a rank-one response at any weight.

## One Local Probe

### From clicks to geometry, §§6–8 and 22B–C

Let $Q_b(wR^j h)$ be the probability of outcome $b$ after inserting power $j$ of the control $R$ between the surrounding histories $w,h$. Treat each $j$ as a column, with rows indexed by $(b,w,h)$. Choose a dark reference coordinate, one that gives probability zero on the empty history.

**Bound four insertions.** [`rank_four_bound` and `rank_four_weak`](Distinctions/Probe/Weak.lean) require rank at most four for this entire array of probabilities in $[0,1]$ and a nonzero reference signal at some even power. Include the total click as a coordinate when using it as the reference. A sum of resolved rows contributes no additional rank. For the symmetrized reference rate $q_j$ at powers $\pm 2j$, every four-insertion difference is bounded by $Cq_j^2$ with one constant for all contexts.

The [recurrence](Distinctions/Probe/Spectrum.lean) is derived from the rank bound and two-sided bounded shifts. After differencing two steps apart the response obeys $\Delta_{i+2}=t\Delta_{i+1}-\Delta_i$ with $t^2<4$. [Even-power coordinates](Distinctions/Probe/EvenPowers.lean) give $q_j/q_1=u_j^2+t u_jv_j+v_j^2$. This controls each switch, including its inverse.

**Average four words.** [`Experiment.signed_counts`](Distinctions/Probe/SignedCounts.lean) bounds the error of the four-run protocol above (Lemma 1). [Reversibility cancels the cubic terms](Distinctions/Probe/Cubic.lean) up to three fourth differences. For $m$ slots and fourth-difference bound $\eta$ through length $\max(m,4)$, the absolute error against the signed quadratic form is at most

$$
\left(\tfrac12\binom m2+\tfrac32\binom m3+\binom m4\right)\eta .
$$

For example, at $m=4$ the three terms contribute $3$, $6$ and $1$. The resulting $10\eta$ bound applies to the average. Individual orders can give different readings. For a positive reference rate $q$, write $qK$ for the kernel of the quadratic form in raw probabilities. Divide the reading and its error bound by $q$ to estimate the normalized form with kernel $K$.

**Take weak pulses.** [`Series.ofRankFour`](Distinctions/Probe/Series.lean) supplies this normalized estimate along a positive rate sequence tending to zero, assuming darkness and equal symmetrized single-pulse measurements across the frames. `Series.lower` also works when the normalized error tends to zero separately for each fixed length. [`limit_psd` and `extract_calibrated`](Distinctions/Probe/Counts.lean) pass from repetitions to arbitrary real coefficients and extract a common subsequence for countably many frames and settings with finite remote outputs.

**Reconstruct the comparison.** [`Series.reconstruct`](Distinctions/Probe/Comparison.lean) combines these proofs. Assuming normalization, a common aggregate, left invariance and binary calibrations, it recovers positive outcome kernels and an orthogonal comparison model for their sum. The rank determining this model's dimension is the **limiting Gram rank**. The rank of the single-control insertion array is a separate quantity.

### Finite-rank binary reconstruction

[`ProbeKernels.finite_commuting`](Distinctions/Probe/FiniteCommuting.lean) takes the invariant kernels and a bound on the aggregate Gram ranks. It constructs a real inner product space with a unit vector, positive effects on both sides, and the calibrated probabilities for **both** Alice outcomes. The space dimension is the largest finite aggregate Gram rank. This is the minimum for representing that aggregate, which may carry more information than the observed table.

Why can one space accommodate all the outcomes? Removing one outcome leaves a sum of positive kernels, so each resolved kernel is dominated by the aggregate. [`subkernel_operator`](Distinctions/Comparison/Subkernel.lean) shows that its form descends through null combinations and is represented on the finite cyclic space. [The remote operators](Distinctions/Probe/RemoteEffects.lean) sum to the identity and commute with every translation. For a marker $g$, [Alice's minus effect](Distinctions/Probe/Alice.lean) is $(2I-U_g-U_{g^{-1}})/4$. Its complement gives the other outcome. Only Alice is restricted to binary measurements.

### Sharpness and privacy

**What fails at rank five?** [`FairTable.sharpness`](Distinctions/Probe/FiveSharp.lean) realizes fair binary tables with a reversible quartic detector. For finite Alice settings and a nonempty remote setting set the insertion rank is exactly five. The construction uses an extra label bit. Its doubling ratio tends to 16 and its normalized fourth difference tends to 24. This identifies exactly which small-error test fails, even though the calibrations hold.

**How well can a third observer predict Alice?** [`monogamy`](Distinctions/Probe/Monogamy.lean) gives $S_{AB}^2+S_{AC}^2\le 8$. At maximal Alice–Bob score all four Alice–Charlie correlators vanish. [`Record.guess_bound`](Distinctions/Probe/RemoteRecord.lean) covers optimal finite-record prediction, including private randomness. At Alice–Bob score $|S|\ge 2.8$ a finite remote record can predict Alice’s answer with probability at most $0.6$ for either setting.

[`Series.tests`](Distinctions/Probe/Series.lean) feeds [`pulse_monogamy`](Distinctions/Probe/RemotePulse.lean) with just the empty frame and two markers. The unknown inter-marker entry need only converge along a subsequence. [The matrix route](Distinctions/Probe/RemoteMatrix.lean) permits mixed states, binary contractions and joint remote effects commuting with Alice. It imposes no pairwise commutation on the remote effects.

## What a Memory Must Do

### A memory that can register two answers, §§6–12 and 36–37

[States](Distinctions/Memory/States.lean) are normalized points of a convex set spanning its real vector space. `Pair` specifies products, marginals, conditional experiments and the tomography needed to prove factorization at a pure marginal. `Full` means that **each** preparation occurs with strictly positive weight in some decomposition of the given state.

[Registration](Distinctions/Memory/Registration.lean) specifies which tests are available. For each state lacking full support, some reader must cover it. The sequential reset, inverse gate and binary test must be available together. If a strictly interior mixture of two distinguishable preparations lacked full support, this circuit would distinguish three messages. The two-message capacity bound therefore gives `Access.full_pair` at every weight strictly between zero and one. With compactness, [`boundary_pure`, `strict_convex` and `filter_eq`](Distinctions/Memory/Purity.lean) give pure boundary states, full support on open chords and a rank-one conditional filter.

**Exact transfer.** Let $b$ be a pure blank. Suppose two reversible gates $C,W$ satisfy

$$
C(x_i\otimes b)=W(b\otimes r_i),\qquad i=0,1.
$$

If some mixture of $r_0,r_1$ has full support, [`Pair.two_answers`](Distinctions/Memory/Transfer.lean) proves that $W^{-1}C(z\otimes b)=b\otimes Tz$ for every $z$ in the span. The forward and inverse maps are explicit prepare, run and discard circuits. Finite dimensionality upgrades the one-sided inverse to a two-sided inverse. [`Access.automatic_transfer`](Distinctions/Memory/Uniform.lean) supplies the mixture premise when an available test distinguishes the reference pair.

**Approximate transfer.** What can replace perfect calibration? [`Body.Full.uniform`](Distinctions/Memory/Uniform.lean) extracts one weight $\kappa>0$ valid for every preparation in a compact finite-dimensional body. The uniform weight prevents the noise estimate from degenerating when the preparation changes. Suppose two returned blanks fail the exposing test by at most $\varepsilon$. Let $\delta$ bound the joint state's distance to its product with the blank at test error $\varepsilon/\kappa$. When $2\delta<1$, [`Pair.stability`](Distinctions/Memory/Stability.lean) gives

$$
\|Tx-a\|,\|Ty-a\|\le\alpha
\quad\Longrightarrow\quad
\|x-y\|\le\frac{2\alpha}{1-2\delta}.
$$

The [norm assumption](Distinctions/Memory/Gauge.lean) identifies the unit ball on the normalization kernel with the difference body, for both the local and joint spaces. `small_modulus` proves arbitrarily small $\delta$ is possible for a sufficiently accurate exposed blank on a compact joint body. It gives no universal numerical rate.

**From readers to a ball.** For the next implication, the [geometry guide](MEMORY_GEOMETRY.md) traces the [analytic eigenbranch](Distinctions/Memory/BranchReader.lean), [two-pass formula](Distinctions/Memory/BranchSelector.lean), [physical reader circuit](Distinctions/Memory/Circuit.lean) and [coverage proof](Distinctions/Memory/Coverage.lean). Under [Registration](Distinctions/Memory/Operational.lean), [geometry](Distinctions/Memory/Geometry.lean) recovers one Euclidean ball chart and the sharp probability in every direction. From affine dimension two onward the connected group of reversible limits acts transitively, even with arbitrarily small local steps.

**When a trace remains.** Write $p$ for the selected outcome probability and $a_1,a_0$ for the residual states of the calibrated inputs. [The exact discrepancy](Distinctions/Memory/ExactTrace.lean) between the retained joint output and the retained product of its marginals is $p(1-p)(a_1-a_0)$. If the residuals differ and finite steps admit [a spectator](Distinctions/Memory/Spectator.lean), [onset](Distinctions/Memory/Onset.lean) gives a continuous one-parameter pair group creating a nonproduct output at every sufficiently small nonzero time in dimension at least two.

### Tests of the five-pattern example

Five independent columns can arise in at least two ways. A single detector can have a quartic response, or two synchronized copies can contribute extra modes. The experiments below distinguish the rank tests from the routing and feedback assumptions.

| Question | Checked conclusion | Scope |
| --- | --- | --- |
| Does composition preserve a fixed rank ceiling? | [`Modes.independent`](Distinctions/Memory/Parallel.lean) gives $2n+1$ independent real columns at **any** distinct $2n+1$ counts for $n$ synchronized independent copies. | The one-copy complex row span contains $1,z,z^{-1}$ for a nowhere-zero injective sequence $z$. This already permits five columns at two copies. |
| Can individually consistent pairs fail together? | [The three-marker limit](Distinctions/Memory/TriangleProbe.lean) has diagonal 1 and off-diagonal $-1$. Every pair passes. [The unique optimal correction](Distinctions/Memory/Triangle.lean) changes each off-diagonal to $-1/2$. | Entrywise tolerance is at least $1/2$ with the diagonal fixed. |
| How much can two disjoint readers recover? | [`two_readers` and `fair_swap`](Distinctions/Memory/Retention.lean) give sharp mean success $3/4$ whether the branch label is public or hidden. | One input-dependent output wire per lottery branch is a hypothesis. |
| Can feedback amplify a hidden distinction? | [`bank_criterion`](Distinctions/Memory/BanksSeparation.lean) proves that every bank with $Nq\to0$ tends to chance exactly when the worst single-use affinity loss is $O(q)$. Otherwise some subsequence permits reliable discrimination. | [Finite feedback bounds](Distinctions/Memory/BanksBounds.lean) allow answer-dependent alphabets. In [the quartic example](Distinctions/Memory/BanksQuartic.lean) the bare detector tends to chance and a shifted detector tends to perfect discrimination at the same budget. |
| Can five phases certify rank? | For $M_{ij}=\sin^4((j-i)\pi/5)$ the [minimum Frobenius error](Distinctions/Memory/TriangleSpectral.lean) at rank at most three is $5\sqrt 2/16$. [One positive stride](Distinctions/Memory/TriangleSampling.lean) suffices to obtain a rank-five sample. | With an aperiodic control, phase tolerance $d$ and maximum entry error $e$, a rank-four fit requires $8d+e\ge1/16$. Rank three requires $8d+e\ge\sqrt2/16$. |

### One finite pulse, §§30–33

[Plane rotations](Distinctions/Memory/FinitePulseRotation.lean) supply the single and paired responses. [`SecondVariation.word_law`](Distinctions/Memory/FinitePulseWords.lean) gives the ordered expansion from dark, smooth nonnegative click experiments and the one- and two-slot restrictions. [Reversing a four-step loop](Distinctions/Memory/Reciprocity.lean) forces reciprocity, the adjoint relation in finite dimension, block positivity and contraction.

One can avoid the weak-pulse limit if the experiment already supplies a ball carrier and the required tests. Then [`BallExperiment.comparison_kernels`](Distinctions/Memory/FinitePulseSource.lean) works at one strength $0<q<1$. It gives $d_b/[4q(1-q)]=(p_b-K_b)/2$ exactly. `old_bell` bounds the uncorrected score by $|S_{\rm old}-2q\langle B_0\rangle|\le 2\sqrt2(1-q)$. [`finite_monogamy` and `finite_guess`](Distinctions/Memory/FinitePulsePrivacy.lean) carry that correction into the remote-record bounds.

## Remaining proof obligations

1. **From single memories to composites.** [Dimension selection](SYSTEMS_FOUNDATIONS.md) gives the three-direction conclusion for the [onset experiment](Distinctions/Memory/Onset.lean). Construct a complete model of its hypotheses, identify the attainable rotation group and establish which joint-state and array conclusions follow. Quantitative noise and control costs remain open.
2. **Beyond finite binary reconstruction.** Replace the finite-dimensional duality argument by bounded forms on the completion. Prove the normalization criterion for several Alice outcomes, the converse experiment, and the conversion to a tensor-product model. The current commuting model uses a single finite real space.
3. **From reversible quartic dynamics to routing.** Prove the automorphism classification needed to obtain one dependent wire per branch, or find a reversible interaction outside that class. This determines how far the $3/4$ result extends.
4. **Quantify robust transfer.** Compute $\kappa$ and the exposure modulus for concrete state spaces. The compactness proof provides existence. Explicit rates would turn the bound into a numerical noise budget.
5. **Separate local and parallel rank.** Derive the three one-copy modes from operational assumptions, then test restrictions that survive adding independent spectators. A rank-five observation alone is insufficient to identify a quartic mechanism.
