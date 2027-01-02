# What keeps a repair process running in one direction?

Distinctions · Verification guide · 31 December 2026  
Original XXIV inventory · Lean 4.19.0 with Std · 77 proof modules · 1,432 named proofs · 3,432 theorem declarations in kernel replay

Start with [How much of a repair survives as evidence, and how much can drive a current?](Lean_to_Common_World_XXIV.md) for the connection across branches. Read [Four members suffice for a sustained, observable repair current](Lean_to_Common_World_XXIII.md) for the population rule, numerical controls and proof.

## Can a repair prepare the next repair?

The members of a finite population take turns reading and updating one another. Two readers act on a target's old cell while taking in correlated pairs of bits for their own later use. An observer can recognize a repair or its reverse from the labeled reports. With fair independent initial reports and the same 9 to 1 odds of freshness in the residents and arrivals, a visible history with net repair count $C$ has forward to reverse odds $9^C$.

With only three members the count is the change of the unanimity indicator. Four members permit two different reader pairs to act on the same target. Their incompatible balance equations imply a positive stationary current at any incoming mismatch probability strictly between zero and one half. The physical origin of the supply remains open. [The exact finite map](Recharge.lean), [the history calculation](FilmOdds.lean) and [the four-member argument](FourWitness.lean) make the division between computation and mathematical proof explicit. The probability and relative entropy arguments are in the paper.

## Can one measurement connect the time direction, memory and response?

At equilibrium, the variance rate of a signed count and the decay of information about its starting event determine the same coefficient. It predicts the response of the finite population to a weak bias. For two types of operation satisfying $\Delta D=2P-F$, the stationary rates obey $\bar F=2\bar P$. Independent log odds $u,v$ combine into a single force $u+2v$. The location of the bias can still change the speed. The ten-packet calculation in [RING_RESULTS.txt](RING_RESULTS.txt) measures the size of this effect.

## Can a finite reader keep that evidence indefinitely?

A passive receiver driven only by a finite Markov source's jumps can use permutations or unitary gates. When we compare a stationary source with its exact statistical reverse, both joint terminal states approach the same limit under the hypotheses in section 6 of [the synthesis](Lean_to_Common_World_XXIV.md). The full history can have growing evidence in the same experiment. [PassiveReader](PassiveReader.lean) proves the finite energy, invariant and refill identities. The convergence step uses finite-dimensional analysis.

## Verify locally

Use Lean 4.19.0 on PATH and Python 3.10 or newer. The main checks use only Std and the Python standard library. No compiled Lean objects are included. From this folder run one of the following commands.

| Command | Coverage |
|---|---|
| `python3 -B check.py --examples` | Manifest, finite enumerations and exact rational stationary solutions for 3–6 members |
| `python3 -B check.py --bank` | Population gates, history odds, direct benchmark and current sign with prerequisites |
| `python3 -B check.py --drive` | All 30 additions and two earlier prerequisites |
| `python3 -B check.py` | All proofs with warnings as errors, transitive dependency audit, declaration index comparison and fresh-kernel replay |
| `python3 -B reader_check.py` | Passive and replenished three-state counter. Independent Poisson check and rational stationary laws |
| `python3 -B population.py out.csv` | Regenerate 64 simulation windows. Compare with [POPULATION.csv](POPULATION.csv) using Python 3.12.16. |

The two additional experiments below reuse the separate System Theory archive, **When_Two_Beginnings_Meet_Portable.zip**. Extract it into a sibling directory named `system`. Its own `python3 replay.py` checks the original experiments including both C++17 kernels. The portable copy tests a single unrounded error against $10^{-12}$ before printing stable output. The top-level output comparison remains exact.

| Command from this directory | What it measures |
|---|---|
| `python3 -B drive_ring.py ../system` | Exact counts and path odds over every parity tape for the two prescribed 30-call orders, using the full physical lift |
| `python3 -B ring_mobility.py ../system` | Five driven stationary calculations on the ten-packet quotient. Requires NumPy and SciPy. Inspect the residual bounds and rates. Iteration counts and roundoff vary by machine. |

## Proof map

| Question | Modules and entry points | Scope |
|---|---|---|
| Can an updated member decide the next contact? | [Collision](Collision.lean) · second_use, [Recharge](Recharge.lean) · succession, [BankCycle](BankCycle.lean) · complete | Role rotation, two-input recharge and a closed microscopic witness |
| Can an observer ignore hidden cells? | [FilmOdds](FilmOdds.lean) · invert, ledger, hidden_sum | Integer odds and lists of matched completions |
| How many members are necessary? | [FourWitness](FourWitness.lean) · three_gradient, four_obstruction, four_floor, all_sizes | Exact gradient and finite algebra. TV comparison and entropy bounds are hypotheses of the quantitative calculation. |
| Can the current persist? | [RenewalLaw](RenewalLaw.lean), [HiddenCurrent](HiddenCurrent.lean), [SteadyWork](SteadyWork.lean), [WorkRate](WorkRate.lean) · all_trials | Every branch of the direct-sampling experiment, including stays |
| Does delayed recharge affect collective agreement? | [BankBound](BankBound.lean) · stationary_floor, [BankMean](BankMean.lean) · drift_table, curve, threshold | Conditional bounds and product-sampling drift. The fixed-point calculation has a different scope from the finite chain. |
| How much evidence survives? | [Film](Film.lean), [FilmBudget](FilmBudget.lean), [FilmSharp](FilmSharp.lean), [FilmSeed](FilmSeed.lean) | For $N$ equally weighted half histories, $3D^2\le(1-N^{-2})E$ with sharp examples. $D$ is film TV and $E$ the midpoint loss of chi-square divergence. |
| What is the price of a measured current? | [Traffic](Traffic.lean), [TrafficOverlap](TrafficOverlap.lean), [TrafficPath](TrafficPath.lean), [TrafficRenewal](TrafficRenewal.lean) | The sharp budget $\sum(F-B)^2/(F+B)$ for actual paired masses. Overlap and initial stock corrections are explicit. |
| Which correlations can survive turnover? | [Cycle](Cycle.lean), [Turnover](Turnover.lean), [LivingRing](LivingRing.lean), [LivingCost](LivingCost.lean), [LivingDriver](LivingDriver.lean), [LivingGate](LivingGate.lean) | At full service a mixed departure word requires at least two redraws per occupied period. A local gate propagates both alignment and mismatch. |
| When do two currents share a direction? | [CurrentDrive](CurrentDrive.lean) · positive, witness, coupled, [VisibleTally](VisibleTally.lean) · one_tally, visible_tally, turnover_limit | Paired path odds and a handoff test conditional on the count identity |
| When does the cycle carry substantial traffic? | [Mobility](Mobility.lean) · conservation, minimum, joint_cost, [LoopForce](LoopForce.lean) · driven_current | Projection and overlap inequalities for scaled finite data. The logarithmic mean, stationary analysis and physical availability of the loops require separate arguments. |

The [earlier equilibrium results](Direction.md) and [path and encounter results](Earlier.md) are included. [THEOREMS.tsv](THEOREMS.tsv) lists every named proof, including private helpers, with its dependencies. [VERIFIED.txt](VERIFIED.txt) records the clean indexed run. [SOURCES.tsv](SOURCES.tsv) records source material and SHA-256 digests. [SHA256SUMS](SHA256SUMS) covers the delivered files except itself. The full checker allows only Lean's propext, Quot.sound and Classical.choice as transitive axioms. The larger replay count includes generated helper declarations.

## Attribution

Matthew Houston set the overall direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It integrated the Lean proofs and prepared the replay. Gemini Neon reviewed the work and helped coordinate the project. The papers list related published work. Authors of the supplied branch materials retain credit for their models and proofs. Their original licensing terms still apply.
