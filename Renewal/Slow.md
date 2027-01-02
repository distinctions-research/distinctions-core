# Can a population keep working on the data that carry its direction?

Distinctions · Research guide · 31 December 2026  
Lean 4.19.0 with Std · 111 proof modules · 1,864 named proofs · 4,906 declarations replayed

Start with [A repair can write a direction that its own revisions slowly erase](Lean_to_Common_World_XXVI.md). The note gives the model, the proof, the physical cost and what is still supplied. This packet adds 13 modules and 132 named proofs to [Lean XXV](Reader.md), including helpers and a branch contribution.

## How accurately can the next customer continue a signed edit?

Two reports encode the direction of the first change in their relative alignment. Every eligible collision either acts on the customer's dial or changes one report by a single angular step. A sequence of these steps can reverse the answer. No proposed step is refused. In equilibrium the next customer makes about **92 errors per million starts**. A random inspection of pending work sees **149 per million**. Both pass the worked tolerance of 154.472.

The example uses the old service ring with 13 packets per workload, up from five. It supplies the grid, the size and probabilities of the revisions, and the quarter-turn interaction. The physical cost of arranging those choices autonomously remains open. The sign belongs to one edit. Both signs occur at equilibrium.

## What keeps the earlier models from doing the same thing?

| Question | Result and proof files |
|---|---|
| Does a majority preserve a specific edit? | [Record](Record.md) gives a long-lived aggregate polarity in one model and loss of a tagged edit in another. [ContactMode](ContactMode.lean), [ContactLoss](ContactLoss.lean) |
| Can a conserved spin store a new answer? | [Legacy](Legacy.md) separates conservation from writing and bounds short opening paths. [LegacyMode](LegacyMode.lean), [LegacyOpening](LegacyOpening.lean) |
| Can coherence make an insensitive reader see a direction? | [Matching](Matching.md) gives the one-half ceiling for time-even exit marks at entry and two conditional matching bounds. [MatchingGap](MatchingGap.lean) |
| Which report writes the sign? | [OrbitSign](OrbitSign.lean), [ActionCost](ActionCost.lean) and [ArcCount](ArcCount.lean) check the update, turnover of the sign and the exact number of mistakes per displacement. |
| How many angular positions are needed? | [TurnWait](TurnWait.lean), [TurnCost](TurnCost.lean) and [TurnThreshold](TurnThreshold.lean) check the two finite recurrences and the threshold of 7,890 positions per half-cycle at inspection. [ArcOptimal](ArcOptimal.lean) supplies the discrete convexity argument. |
| Does local consistency imply a shared date? | [Roots](Roots.lean) checks the arithmetic from *Where the Arrows Agree*, conditional on the specified root bands. The analytic root estimates are separate. |

## Verification

Run in this directory. Python 3.11 or newer suffices for the new numerical checks. The proof checker needs Lean 4.19.0 on PATH. Each build starts with an empty directory. Standard library only for the commands below.

| Command | Scope |
|---|---|
| `python3 -B turn_check.py` | Every relative angle at the chosen resolution, 4,706 small readouts, direct recurrence solves and both error thresholds |
| `python3 -B turn_population.py` | 120,000 offers, 78 packets, original projection and verdicts, block checksums, transported tasks and reverse execution |
| `python3 -B legacy_mode.py` | Protected-sector arithmetic and multiplicities |
| `python3 -B matching_gap.py` | Matching enumeration and integer spectral brackets |
| `python3 -B check.py --slow` | Thirteen additions and seven prerequisites, transitive dependencies and fresh kernel replay |
| `python3 -B check.py` | Full proof suite and inherited finite checks |
| `sha256sum -c SHA256SUMS` | All file hashes on systems with GNU coreutils |

The three branch notes and the main note identify the written arguments and the physical assumptions separately. [THEOREMS.tsv](THEOREMS.tsv) lists named proofs, including private helpers, and their dependencies. [VERIFIED.txt](VERIFIED.txt) records the clean build. [SOURCES.tsv](SOURCES.tsv) traces the proof sources. [REPLAYS.txt](REPLAYS.txt) records the new independent checks. [SHA256SUMS](SHA256SUMS) covers the archive contents except itself.

Matthew Houston set the broad direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It developed this extension and integrated the Lean proofs and replays. Gemini Neon reviewed the work and helped coordinate the project. The five ring modules are copied from the *When a Task Becomes Its Own Clock* package with local import names adjusted. The population script adapts its reference trit and work-bit routines. No change to the source materials' licensing is intended.
