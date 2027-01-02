# Open problems in the formalization

The [proof index](README.md) lists checked statements. Here the gaps range from a single combinatorial inequality to a missing physical model. An open item means the proof is absent from this library. In particular, the [two-deletion problem](#4-two-deletions-in-dimension-four) has since been solved in a separate Lean 4.37.1 project.

For questions about the [single-memory theorem](Distinctions/Memory/Selection.lean), see [composition and dynamics](SYSTEMS_FOUNDATIONS.md#next-proof-obligations). For commuting measurements, reversible routing, robustness and parallel rank, see [system theory](SYSTEM_THEORY.md#remaining-proof-obligations).

## 1. What is the least recoil compatible with unequal reader errors?

For $R$ perfect records and depth cap $k$, [`perfect_recoil`](Distinctions/Physics/RecoilTrace.lean) gives a cost of at least $\lceil R/k\rceil$ in units of $(\hbar^2/d^2)(\pi/2)^2$. With 100 records and budget $25/4$ in these units, the linear bound gives $k\geq16$. A cap of 16 would require at least seven clusters, so the integer bound forces **$k\geq17$**.

[`subset_packed_recoil`](Distinctions/Physics/RecoilNoise.lean) allows any reader subset $S$. For every positive integer $n$ with $(n-1)k<|S|$, put $\varepsilon_j=(1-D_j)/2$ and choose $0\le q\le 1-2\sum_{j\in S}\varepsilon_j/n$ when possible. The lower bound is $(\hbar^2/d^2)n\arcsin^2 q$. Thus even **97 readers** with combined error at most $1/100$ force depth at least 17 at the same budget. The proof can ignore the other three readers. If $k\le16$, then $6k<97$ and we may take $n=7$. The error allowance permits $q=0.997$. Since $\arcsin q\geq9\pi/19$, the resulting cost in these units is at least $7(18/19)^2>25/4$. The optimal noise tolerance remains open.

**A candidate for unequal errors.** First hold the partition fixed and sum the largest squared arcsine in each cluster. Among partitions, the candidate minimizer sorts $D_j$ in decreasing order and groups consecutive blocks of $k$. Count how many clusters the first $mk+1$ entries must occupy. Can each cluster attain its term using one logical probe and distinct physical outputs? [`trace_saturation`](Distinctions/Physics/RecoilSharp.lean) already settles the independent case $k=1$.

**The first obstruction.** Take three readers and $k=2$. A hidden label can choose the pair $\{1,2\}$ in one component and $\{2,3\}$ in the other. Sorting the averaged data loses that choice. Compute the convex lower envelope of the fixed-partition costs. An equality proof also needs a realizable probe with the same generator and reader splits across the mixture. Can one set of marginal tests be optimal in both components?

## 2. Can coherent relays beat the measured chain?

[`serial_formula`](Distinctions/Cones/Serial.lean) solves the heterogeneous measured chain. The exact one-use bound [`single_cut`](Distinctions/Cones/Phase.lean) already permits an arbitrary receiver-side auxiliary correlated with the receiving qubit. Its target is independent and the sender supplies a basis bit. The composition step [`run_gap`](Distinctions/Cones/Records.lean) uses a classical bit.

**Smallest comparison.** Give each of two directional links one use in reverse. With a measured bit between links, the trace distance is $1/2\times1/2=1/4$. Can a lab with local quantum memory beat it? Assume an initial product across laboratories. Specify who retains each target, when the second gate can act, and which registers leave the experiment. Tracing out the first target changes the protocol class.

The difficulty in a general converse is the cut crossed once. One approach is to prove factorization of the fresh side just before that interaction, then pull the terminal binary test back through intervening local channels. If the remaining sender dependence reduces to a population gap after the appropriate trace, the multiplicative argument and [allocation theorem](Distinctions/Cones/Allocation.lean) become available. Continuous time also requires a norm or distance estimate for the circuit limit.

## 3. What limits the precision of the formation price?

[`refined_price`](Distinctions/Formation/AnalyticPrice.lean) gives $(0.0960319,0.0960869)$ bits per part uniformly over the launch interval. In the same file, `price_sensitivity` compares the two optimizing tilts. For $x<y$ in that interval,

$$
\frac{0.529(y-x)}{\log 2}<r(y)-r(x)<\frac{0.53(y-x)}{\log 2}.
$$

`uniform_width` tests two launch values just inside the endpoints. **Any interval covering every allowed launch value has width greater than 0.0000534**, over 97% of the checked width 0.0000550. The uncertainty concerns which launch is realized. The theorem makes no claim that all these values occur as critical orbits.

There are three separate tasks here. Only the first can narrow the interval for the critical launch.

**Locate the launch.** Construct the branch required by [`CriticalCurve`](Distinctions/Formation/Launch.lean) near the large-$p$ saddle, continue it to the launch section, and verify positivity of the first coordinate derivative on the open segment. The endpoint is singular in the graph equation. Treat tangency there separately. Prove that initial points on opposite sides enter the two claimed basins. For tighter numerical bounds, refine the two [barriers](Distinctions/Formation/Barriers.lean) first.

**Interpret the units.** Prove matching achievability and converse for the specified source and normalization. A useful separate lemma is a finite-block change of measure at the optimizer with explicit remainder. Track the giant-component fraction and any conditioning before taking the large-system limit. This would turn the checked variational price into an operational threshold.

**Connect the clock to elapsed time.** [`duration_hasSum`](Distinctions/Formation/FirstPassage.lean) computes the finite first-passage expectation by weighting the first-hit count $n$ by $n/50$. Couple the discrete path to independent exponential holding times and prove the continuous-time hitting-time identity. The geometric survival estimate already supplies a summable tail.

## 4. Two deletions in dimension four

[`small_certificate_exact`](Distinctions/TwoDeletions/SmallDimensions.lean) closes dimensions 1–3. In dimension four, [`bracket`](Distinctions/TwoDeletions/Uniform.lean) gives $16\leq f(4,2)\leq30$. A remaining local exercise is to prove `ResidualUpper 4` independently. In [`Pairs.Intermediate`](Distinctions/TwoDeletions/Residual.lean), the smallest graph witness must then have size two or three. The restriction holds for every legal choice of pairs.

**Size two.** Reuse [`small_six` and `small_four`](Distinctions/TwoDeletions/SmallPairs.lean) and account for overlap of the two covering fans before counting exterior sites.

**Size three.** Each witness has at most one site outside the pair union. Bound the number of such witnesses jointly with the size of the union. The target is 16 for the support, even if several witnesses use the same outside site.

**Completed on Lean 4.37.1.** In `distinctions-core` at `20fa6b1`, `BKBridge.lean` translates Bai’s `SetPair.vmax_three` to `VmaxThree`. The [finite-set theorem](../Systems/Two_Deletions.pdf#page=9) gives exactly 16 in dimension four. The local proofs in dimensions 1–3 remain independent of that import.

## 5. Which audit tradeoffs survive bounded error?

[`expected_prices`](Distinctions/Fifty/Expected.lean) gives **64 versus 65** for parity and **36 for both** with quadratic probes. Why does randomization fail to help? Every correct deterministic tree pays at least the optimal price on the **same** input, the identity. There are only finitely many permutations, so the intersection of all their probability-one correctness events still has probability one. Almost every tape must pay that price even without a uniform depth bound.

Allow a different exceptional set of tapes for each permutation, each of small positive probability. Their union could cover every tape. On a small site set, optimize a distribution over deterministic traces subject to a detection constraint for each nonidentity permutation. First test whether constraints for individual cycles suffice. Give a matching lower bound by a weighted distribution over hard permutations. Then compare the two 37-site instances. Distinguish one-sided error, where identity is always accepted, from two-sided error.

## 6. From infinitesimal information to a usable observation window

[`information_limit`](Distinctions/Emergence/Information.lean) gives $I(t)=ct+o(t)$ and $c>0$ for $v\ne u$. How long does the linear approximation remain accurate to within half the leading term? An estimate $|I(t)-ct|\leq Ct^2$ would give the answer $0<t\leq c/(2C)$ within its domain of validity for $C>0$.

Use [`parity_expansion`](Distinctions/Emergence/SmallTime.lean) to bound the scaled conditional probabilities away from zero uniformly over the three placements. Bound the logarithm on that compact interval, treating the complementary probabilities separately.

For a later readout, propagate the two receiver parities through the proposed observation channel. Check whether the channel gives positive background probability to both outputs. A positive background can cancel the linear term in binary KL and change which power of time carries the signal. Keep the postselection factor in the test at $v=u$.

## 7. Extensions that need additional models

| Starting point | Next verifiable statement |
| --- | --- |
| [Gram transport](Distinctions/Physics/Gram.lean) and [product branches](Distinctions/Physics/BranchTrace.lean) | For nearly equal Gram matrices, bound the loss of CHSH score. Compare purifications or square roots first. A bound using an inverse can diverge as two vectors become parallel. Keep the [correlated flag example](Distinctions/Physics/Flags.lean) as a test of the product premise. |
| [Three physical spins](Distinctions/Physics/ThreeSpin.lean) | Classify every operator commuting with the collective rotations. Verify that off-diagonal blocks between the symmetric and encoded sectors vanish and that rotations leave precisely the multiplicity matrix algebra on the encoded sector. |
| [Finite recoil](Distinctions/Physics/RecoilTrace.lean) | On a common dense domain for the momentum operator, prove the impulse identity by differentiating a position-dependent unitary. Establish preservation of finite second moments before passing to an unbounded pointer and Newton tracking. |
| [Block contraction](Distinctions/Physics/Estimator.lean) | Put all times on one probability space with a time-uniform contraction rate. Sum the Markov tail bounds and use Borel–Cantelli for almost-sure convergence. A compact-group extension needs an alternative to the minimum positive atom. Treat Haar averaging and Haar scrambling separately. |
| [Autonomy](Distinctions/Autonomy/Crossing.lean) | Derive pooled balance and arrival-count hypotheses from the stopped process. Then optimize lifetime including the cap term and check whether the [centered interval optimizer](Distinctions/Autonomy/Intervals.lean) persists. |
| [Maintenance](Distinctions/BeforeObservers/Maintenance.lean) | Convert the static peak into drift bounds for the specified finite-population process. Prove a hitting-time comparison in the subcritical regime first. The logarithmic, critical cube-root and exponential lifetime estimates require separate stochastic arguments. |
