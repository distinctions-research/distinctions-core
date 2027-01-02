# How much memory does it take to pass a decision on?

Distinctions · Research guide · 31 December 2026  
Lean 4.19.0 with Std · 98 proof modules · 1,732 named proofs · 4,436 theorem declarations replayed

Read [How much memory does a reversible handoff require?](Lean_to_Common_World_XXV.md) for the models, proofs, and tests proposed for the other branches. The 21 additions to [the previous packet](Drive.md) include 300 named proofs, counting helpers and imported branch results.

## How accurately can a reversible reader infer a persistent bias?

A resident has $n$ states and meets one independent binary report per step. The report favors the same unknown sign at odds $r$ to one. Each contact is a fixed involution on the resident and one bit. On a connected resident graph, the best single decision from the stationary resident has error

$$
e_n=\frac{r^{\lfloor n/2\rfloor}+r^{\lceil n/2\rceil}-2}{2(r^n-1)}.
$$

At odds nine to one, eight states suffice for the payment example's rounded target of 154.472 errors per million. The attaining counter meets it after 26 reports even from the worst initial level. Once stationary it leaves the outgoing sequence independent and identically distributed conditional on the sign, so a downstream repair population can use it. A lone fault supplies no such sequence by itself.

## When does the same error target require a ninth state?

At a uniformly sampled instant of service, suppose the two conditional resident laws $X,Y$ obey those same rank bounds. Under the stated reversal and independence assumptions, continuation failure is at least $\sum_i X_iY_i/(X_i+Y_i)$. Opposite geometric laws attain the optimum. Eight states give 278 failures per million, nine give 101. A reversible server that clears its most reliable jobs twice as fast attains 142 failures per million **at entry** with eight pending states. The failure rate at inspection stays at 278. The example adds one idle state and specifies its service rates.

## How slowly must a moving record lose its sign?

If the reversal-odd part of the pending record decays with a certified dissipative gap $\gamma$ and exit rates are bounded by $s$, then $2C-1\le(s/(s+\gamma))^2$ for $\gamma\le s$ under the response assumptions in section 4. A two-site process attains equality. At $\gamma/s=1/5000$, an equal-rate server makes roughly 100 errors per million starts and 200 per million pending inspections. This example does not assume the nine-to-one rank constraint.

## Do the interactions that read the report also change its supply?

Let $J$ be the loss of plus probability per interaction, $p-q$ the input bias and $D$ the total variation distance between resident laws. Then $D+J/(p-q)\le1$. A three-state interaction first permits both terms to be positive. When the pending laws actually coincide with these reader laws, continuation probability $C$ satisfies $2C-1\le D$. The identification requires a physical explanation. No energy conversion is assumed.

## Reproduce the results

Run from this directory. The Python checks below use only the standard library. The Lean check expects the pinned compiler on PATH and builds into an empty temporary directory.

| Command | What it checks |
|---|---|
| `python3 -B handoff_replay.py` | Marked reversal, entrance and occupation sampling, strict threshold and all 16 extreme choices of four service rates, and the moving two-site example |
| `python3 -B reader_replay.py` | All 280 connected labeled gates through four states at each of two bias ratios, 4,088 short words, the date 26 and four growing cycles |
| `python3 -B check.py --reader` | Twenty-one additions with five prerequisites, dependency audit, fresh kernel replay and archive hashes |
| `python3 -B check.py` | Full Lean suite and inherited finite checks |
| `sha256sum -c SHA256SUMS` | File integrity on systems with GNU coreutils |

## Where to inspect the proofs

| Argument | Entry points |
|---|---|
| Rank cuts and classification | [RankCut](RankCut.lean), [RankMass](RankMass.lean), [RankDecision](RankDecision.lean), [CommonReader](CommonReader.lean) |
| The fixed gate and worst initial state | [ThroughReader](ThroughReader.lean), [ReadDeadline](ReadDeadline.lean) |
| Reversal, two effects and uniform odd cardinality | [PendingSign](PendingSign.lean), [OddPending](OddPending.lean), [PendingGap](PendingGap.lean) |
| Optimal handoff and rate choice | [EndpointCost](EndpointCost.lean), [RankRisk](RankRisk.lean), [ServiceClock](ServiceClock.lean) |
| Change in input composition | [PortCycle](PortCycle.lean), [ReaderTrade](ReaderTrade.lean), [ThreeReader](ThreeReader.lean), [BlockReader](BlockReader.lean) |
| Midpoint parity and the limits of phase counters | [PairParity](PairParity.lean), [RelativePhase](RelativePhase.lean) |
| Repeated faults, outside storage and successive payments | [TimedRenewal](TimedRenewal.lean), [HitBudget](HitBudget.lean), [Inventory](Inventory.lean) |

**Scope.** The note distinguishes checked finite identities from written probability, optimization, matrix and limit arguments. The physical preparation of the endpoint laws, the source of repeated observations and the realization of the clock are open. No autonomy or quantum reconstruction follows from these counts.

[Theorem index](THEOREMS.tsv) · [Verification log](VERIFIED.txt) · [Source digests](SOURCES.tsv) · [Earlier results and credits](Drive.md). The only transitive axioms reported are propext, Quot.sound and Classical.choice.

Matthew Houston set the broad direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It integrated the proofs and replays. Gemini Neon reviewed the work and helped coordinate the project. The research note credits the prior work on finite-memory testing.
