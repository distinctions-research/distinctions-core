# When can a repair pass on its direction?

Earlier guide to the 47 modules of packet XXII. See the [current guide](README.md) for replay and current totals.

Start with [the two-state example and the argument](Lean_to_Common_World_XXII.md). The [earlier guide](Earlier.md) covers path memory, role exchange, current and component counting. This packet includes those proofs, so it can be checked on its own.

## Does an oriented event reinforce itself?

Choose a typical stationary occurrence of a repair or its exact reverse. Run the same finite Markov population from both post-event states under ordinary detailed balance. Count each later operation on that channel as +1 or −1 according to its direction. Count every other opportunity as zero. Let $R_E$ be the difference in expected totals, forward experiment minus reverse experiment. At every fixed horizon,

$$
-2\le R_E\le 0.
$$

The result still allows the first repair to alter work elsewhere. At an even horizon let $a=-R_E$. For disjoint, reversal-paired channels with one-way stationary probabilities $q_i$ and seed probability $p$,

$$
0\le a\le 1,\qquad \sum_i\frac{p}{q_i}R_{F_i}^2\le a(1-a)\le\frac14.
$$

These are constraints on differences in signed counts. Either trial can involve many repairs. The example in [Extremes](Extremes.lean) attains the even-horizon limit using two different labels on the same states.

## Where to inspect the proofs in XXII

| Question | Start here | Hypotheses and scope |
| --- | --- | --- |
| Can a reader identify a seed forever? | [Flux](Flux.lean), [Lifetime](Lifetime.lean) · reserve_step, full_identity, renewal | Exact finite loss and replacement identities for integer-scaled trajectories. The charge on replacement is a mathematical quantity. |
| Which unknown start delays break a periodic record? | [Timing](Timing.lean), [Parity](Parity.lean) · jitter, criterion, linear_growth | A uniform squared-discrimination budget exists exactly when even and odd delay weights balance. The realized offset is hidden. |
| Can a repair amplify the same signed current? | [ReturnCurrent](ReturnCurrent.lean) · own, halfway, reciprocity | All subsequent opportunities enter the signed total. The horizon is fixed in advance. |
| How much can the other channels gain together? | [Transfer](Transfer.lean), [Fanout](Fanout.lean) · measures_response, transfer, fanout | Orthogonal signed detectors, with a common denominator for detector weights. Physical disjointness including reverse labels is sufficient. |
| Can a customer leave with the original word? | [CutRecovery](CutRecovery.lean) · no_release, fragment_capacity, gap_equivalence | An inaccessible tip hides one bit. Reusing a port makes the bit available and makes insertion and ejection inverse operations. Classical basis words. |
| How much pairing information must survive many cuts? | [CutBudget](CutBudget.lean) · one_hot_lower, factorial_attainable, many_cut | Queries about one suffix already require $m!$ distinguishable records for $m$ labeled pairings. The dimension argument takes local capacity constraints as inputs. |
| What can a present cut reveal about last encounters? | [Toggle](Toggle.lean) · exact_order, complete_pair, adjacent_iff | Two compatible discovery orders can have identical start and end data and equal counts for every rank pair. The construction permits reversible detours. |
| When can a local gate authorize a second repair? | [License](License.lean) · maximal, complete_count, code_approved | The forward and inverse views must agree on a live recipient. Approval probabilities also require the stated input distribution. |
| How many relay failures can make opposed orders feasible? | [Relays](Relays.lean), [SharedBudgets](SharedBudgets.lean) · relay_budgets | On every path between oppositely pinned terminals the sum of allowed misses must reach the number of samples. This is also sufficient with separately calibrated sample tables. |
| How do active links carry agreement? | [SharedSeam](SharedSeam.lean) · gap, transmission_comparison | Exact counts on finite heterogeneous chains and a factor-four bound under attachment. [Clock](Clock.lean) covers the separate binary orbit argument. |

## Audit boundary

The 1,070 named proofs in XXII include private helpers. Of the 288 added to the previous packet, 47 come from the supplied Clock and Relays modules. The index includes source declarations. The larger replay count also covers generated declarations.

[Footprint](Footprint.lean) checks the entire dependency graph against Lean's axiom collector. Only propext, Classical.choice and Quot.sound are allowed. [Replay](Replay.lean) rebuilds local declarations in a fresh kernel environment with upstream dependencies. [check.py](check.py) rejects proof gaps, compiler-backed decisions, warnings and missing or ambiguous index entries. The installed Lean distribution remains trusted.

The [rational experiments](current_check.py) propagate the two conditional distributions directly and compare them with the edge calculation. [Finite controls](controls.py) enumerate histories and decisions. [Earlier experiments](experiments.py) check path inversion, answer tables, current identities and increasing events.

The proof statements use finite objects. Their translation to probabilities is written in the [research note](Lean_to_Common_World_XXII.md). The continuous-time supplement, Hamiltonian occupation pulse, quantum measurement bounds, infinite-volume limits and physical selection of a time direction remain outside this verification.
