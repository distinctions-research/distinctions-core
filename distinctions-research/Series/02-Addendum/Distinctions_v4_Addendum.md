<!-- part RESPONSE TO INDEPENDENT REVIEW -->

# When does search pay off?

**New evidence on rule reuse, league performance and exact abstraction**

Research addendum to *What can a distinction do?* · 25 December 2026

The independent review of v4 identified an ambiguity in §11.1. The template counter ran throughout the experiment. Where did the extra computation improve performance? I replayed the original input sequences, varied when the learner could search and transferred the saved rules separately from its other state.

> With lesson $Y$ alone, wider search before the target reached **94.50%**. The same per-step allowance available only on the target reached **58.46%**. Moving the saved rules into the learner that had skipped the extra search reproduced all but one of 15,360 target decisions.

### 1. Move search across the task boundary

In the ordered lessons, $X$ teaches a two-input rule. $Y$ adds an input by XOR. The target adds a fourth input by XOR. The $Y$-only condition replaces $X$ with a distractor. The learner always has its original pair search and can edit stored rules. The intervention changes only the added scan of three- and four-input templates.

| Extra scan, limit 1,000 | Before target | On target | Target accuracy |
|---|---:|---:|---:|
| Never | 0 | 0 | 51.06% |
| Before target only | 21,047 | 0 | 94.50% |
| On target only | 0 | 65,266 | 58.46% |
| Throughout | 21,047 | 2,271 | 94.50% |

Counts are mean additional templates tried per sequence in each phase. The limit is per eligible step. Target-only search spent more than three times as many additional tests as early search. It still trailed by 36.04 percentage points (paired standard error 1.17). Early search won on 95 of 96 seed averages and tied once.

At a limit of 30,000, target-only search reached 94.00%. The advantage of early computation therefore depends on the search limit. The comparison holds the rate limit fixed within each row group. It does not equate elapsed time or total work.

*Evidence.* New exploratory interventions on the independent I1 generator and v3 tapes. Each condition uses the same 96 seeds, two families per seed and 80 scored decisions per family. The training streams were already used in v4.

<!-- page -->

<!-- part REANALYSIS   /   SECTION 11.1 -->

## 2. What traveled with the rule archive?

For each $Y$-only sequence, train two copies through the earlier lessons. One uses the original narrow search. The other can additionally scan 1,000 larger templates per eligible step. At the target boundary exchange just the arrays of stored rules. The recipient keeps its current rule, recent observations, prediction history and other internal state. Turn off the additional scan in every condition. Ordinary learning continues.

| Initial archive on the target | Narrow recipient | Wider-search recipient |
|---|---:|---:|
| From narrow search | 51.06% | 50.96% |
| From wider search | 94.51% | 94.50% |
| Only wider archive rules with more than two inputs | 94.82% | 94.80% |
| Only its rules with at most two inputs | 50.35% | 50.25% |
| Relabel inputs on its larger rules only | 50.44% | 50.38% |
| Relabel inputs on all its rules | 50.30% | 50.26% |

The narrow recipient gained 43.44 points from the wider archive (paired standard error 0.63). Giving the wider-search recipient the narrow archive cost 43.54 points. Keeping only the larger rules left a single rule in 190 of 192 cases and two in the others. The small improvement over retaining the entire archive is exploratory. The learner changes its weighting when the archive size changes.

### A control with the same number of rules

Cyclically shifting the input indices within each 16-channel group preserves the numbers of rules and inputs per rule. Applying that change only to the larger rules erased the gain in every seed average for both recipient types. The useful information is in the particular computations and their input assignments. Merely providing more stored entries cannot explain this result.

### What the budget table measures

With both $X$ and $Y$ present, every target decision matched the zero-budget result at all ten positive limits. At 30,000 the reported 347,812.5 extra tests split into 279,687.5 before the target and 68,125 on it. A few earlier decisions changed at large limits. A constant average alone would have been insufficient to establish this agreement.

*Evidence.* The recorded prediction traces reproduce 4,224 original condition rows. The two new experiments contain 7,680 schedule rows and 4,608 archive rows. All interventions use a known task boundary. No learner discovered that boundary in this test.

<!-- page -->

<!-- part REANALYSIS   /   SECTIONS 24–25 -->

## 3. Which league abilities declined?

The reviewer found large declines on returning games against frozen starting players. The same match archive includes a second opponent test on the four earlier games. Compare each final policy with the starting policy within each test, using the same game weighting.

| Opponents and games | Start | Decision credit | Squared error |
|---|---:|---:|---:|
| Starting peers, returning three | 49.47% | 34.55% | 36.03% |
| Script and archive, returning three | 71.83% | 77.35% | 80.40% |
| Starting peers, Winter | 48.69% | 18.36% | 19.86% |
| Script and archive, Winter | 82.88% | 61.80% | 64.13% |

The returning games are Forts, Raids and Siege. The peer test switches between two frozen players from the starting league. The second test switches between the scripted Quartermaster and an archived opponent. The peer panel has 6,144 matches per game per policy, the second 3,072. Comparisons within a row share deals and seats.

**The returning-game result depends on the opponent.** Both policies lost ground against their starting peers and gained ground against the other opponent mixture. Winter shows a broader loss across both tests. These outcomes establish a decline in performance against particular opponents. They do not reveal which internal computation, if any, was erased.

### Direct play between the two branches

Each cell below is the decision branch's score against the squared-error branch. For the right column, each branch keeps its own training history and refits only outputs present at the start of the continuation.

| Games | Both full | Both restricted to older outputs |
|---|---:|---:|
| All eleven | 50.57% | 51.61% |
| Returning three | 47.68% | 48.78% |
| Five new training games | 55.36% | 56.08% |
| Four new training games excluding Lakes | 46.67% | 47.54% |
| Lakes | 90.14% | 90.26% |
| Foundry and Tour | 46.38% | 48.32% |
| Winter, Foundry and Tour | 45.46% | 46.97% |
| All ten excluding Lakes | 46.61% | 47.74% |

*Evidence.* L8 match records. Rows overlap. The original plan separates Winter from the two new evaluation games. The three-game aggregate and exclusions are additional diagnostics. These policies share one training lineage.

<!-- page -->

<!-- part REANALYSIS   /   SECTION 25.1 -->

## 4. Credit for orders and tactics

The review correctly points out that §25.1 tabulates only orders. The complete calculation below reports board points per changed decision. The initial estimate uses the scoring group. The two replay columns use actions under the deployed coefficients and outcomes over at most six settlements.

| Training rule | Decision | Outputs | Initial | Individual | Joint |
|---|---|---:|---:|---:|---:|
| Decision credit | Order | 6,580 | +0.1105 | +0.0230 | +0.0650 |
| Squared error | Order | 7,726 | +0.0225 | +0.0693 | +0.1880 |
| Decision credit | Tactic | 2,567 | −0.0232 | +0.0325 | +0.1021 |
| Squared error | Tactic | 2,717 | +0.0118 | +0.1009 | +0.3645 |

Individual replay counts a changed decision once if removing at least one output by itself would reverse the choice. Joint replay removes all new direct votes of the relevant type together. The two sets of changed decisions can differ. Even the sign of the provisional tactic estimate failed to carry through to replay for decision credit.

### What the two refits establish

The score fell 1.04 points when moving from the duel between refits to the duel between complete policies. Both contestants changed. That difference cannot isolate the contribution of one branch's new outputs. Against its own refit, decision credit scored 50.67% and squared error 52.07%. Earlier changes to the data, the underlying policy or the fitted weights can survive a final refit.

### How early can we date the divergence?

In the first recorded batch, the entries labeled update 865 already differ in admission for 33 of 128 players. These decisions are logged in batches of eight updates. They give no direct measurement of Lakes performance. At the first monitoring point, update 872, both branches already scored over 99% on Lakes against starting peers. The series never measured the direct duel at those early checkpoints.

The existing data therefore leave the onset of the 90.14% head-to-head advantage unresolved. Direct play between contemporaneous checkpoints, with both seats on the same deals, would measure it. Several independent continuations of the same checkpoint would estimate sensitivity to later randomness conditional on that parent. Independent training histories are needed to estimate variation across parents.

*Evidence.* L8 projection, intervention and monitoring logs. The four monitoring panels reuse deals. The final duel is a different comparison with its own deal stream.

<!-- page -->

<!-- part MATHEMATICAL NOTE   /   THEOREM T6 -->

## 5. A general finite-order characterization

The independent review correctly observes that T6 only needs finite strict partial orders. A relation of strict improvement can be specified separately for each starting point. Fix one start $x$ below. Write $\prec$ for its detailed order on $X$ and $\triangleleft$ for the abstract order on $Y$ at $\pi(x)$, where $\pi:X\to Y$ is onto.

Define $L(v)=\{w:w\triangleleft v\}$ and $B(z)=\{\pi(t):t\prec z\}$. A lift of $v$ is any $z$ with $\pi(z)=v$.

**Theorem.** For every nonempty $G\subseteq Y$,

$$
\pi\big(\min_{\prec}\pi^{-1}(G)\big)=\min_{\triangleleft}G
$$

if and only if both conditions hold for every $v$.

**Coverage.** Every lift $z$ of $v$ satisfies $L(v)\subseteq B(z)$.

**Attainment.** At least one lift $z$ of $v$ satisfies $B(z)=L(v)$.

### Proof

If coverage fails, choose a missing $w\in L(v)$ for some lift $z$. Take a minimal element $z'$ of the lifts of $v$ weakly below $z$. Finiteness guarantees existence. No lift of $v$ is strictly below $z'$ by minimality and transitivity. No lift of $w$ lies below it either, since that would put $w$ in $B(z)$. Thus $z'$ survives the detailed goal for $\{v,w\}$, although abstractly $v$ is dominated.

For attainment, offer $G=Y\setminus L(v)$. The abstract destination $v$ survives. Exactness supplies a minimal lift with $B(z)\cap G=\varnothing$, so $B(z)\subseteq L(v)$. Coverage gives the other inclusion.

Conversely, consider any $v\in G$. If $G$ meets $L(v)$, coverage eliminates all its lifts. Otherwise the attaining lift has no strict predecessor in the detailed goal. This proves equality for every goal. Apply the argument at each start.

### Where coordinates matter

T5 gives a way of satisfying the criterion using equality of completion rows, restoration of compatible interiors and a one-bit row label. T6 itself requires none of those constructions. The five-state example and the lamp distinguish a loss of starting information from a change in the order imposed on destinations.

*Evidence.* Generalization suggested by the independent review. The proof is pointwise in the starting state and makes no claim of priority.

<!-- page -->

<!-- part MATHEMATICAL NOTE   /   CONSEQUENCE OF T6 -->

## 6. How large a goal can expose failure?

A two-destination test always detects a violation of coverage. Attainment is subtler. Each rival destination may leave a different lift of $v$ available, while together those rivals rule out every lift.

**Corollary.** Fix a start and let $m$ be the maximum, over destinations $v$, of the number of minimal elements within the fiber $\pi^{-1}(v)$ under the detailed order. For nonempty finite spaces, testing goals of size at most $m+1$ suffices. This bound is sharp for general finite strict partial orders.

**Proof.** Failure of coverage takes two destinations and $m\ge1$. Suppose coverage holds but attainment fails at $v$. For each minimal lift $z$ in its fiber, pick $w_z\in B(z)\setminus L(v)$. Such an element exists by coverage and failed attainment. It differs from $v$, since a minimal lift has no strictly better lift of its own destination.

Offer $v$ together with the chosen $w_z$. The abstract goal has no predecessor of $v$, so $v$ survives. Each minimal lift is eliminated by its selected competitor. Nonminimal lifts are already dominated inside the fiber. This goal witnesses failure and has size at most $m+1$.

### An example requiring the full bound

Take a start $s$ and destinations $a_1,\ldots,a_m,v$. In the abstract order put $s$ below every other point, with all those other points incomparable. In the detailed space give $s$ and each $a_i$ one lift each, retaining their names. Give $v$ the $m$ lifts $z_1,\ldots,z_m$. Put $s$ below everything else and add just the comparisons $a_i\prec z_i$.

Any goal containing $s$ has only $s$ minimal in both descriptions. Without $s$, each offered $a_i$ survives. If $v$ is offered and any $a_i$ is missing, the corresponding $z_i$ survives. The only discrepancy occurs when $v$ and all $m$ rivals are offered without $s$. For other starts one can use the order placing the start below all other points and no other comparisons on each space.

> For $m=2$, every pairwise comparison agrees, yet the three-way goal fails. A test restricted to pairs can miss a genuine obstruction to abstraction.

*Evidence.* The accompanying check enumerates 161,502 labeled order and map triples at a fixed start and verifies the sharp examples through eight lifts. The proof establishes the bound for every finite size.
