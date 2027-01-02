# Reading and checking this edition

Start with [the problem](distinctions-research/THEORY.md), [recent results](README.md) and [how the results connect](Connections.md). Compare the [uniform coherent source](Paper/main.pdf), [disordered population](Formation/README.md) and protected source of [XXVIII §5](Renewal/Lean_to_Common_World_XXVIII.md). They use different preparations and rates. Use the source for the exact hypotheses. A proof of the arithmetic assumes no physical realization unless that realization is constructed in its statement.

## Start with the strongest claims

1. **Quantum shuffle.** [Gerhardt–Watrous](QuantumWalk/README.md) concerns the limiting time average. Compare `ShuffleWalk.gerhardt_watrous` with `ShuffleWalk.best_time`. The second result allows the observation time to depend on deck size.
2. **Two deletions.** [Bárány–Kalai 7.4](distinctions-research/Systems/Two_Deletions.pdf) has two parts. The [standalone Lean proof](https://github.com/distinctions-research/distinctions-core/tree/20fa6b1ed5657787cd3bd5cc7b5fe346c6d05ec6/BaranyKalai) gives the exact two-deletion number for every positive dimension. Arbitrary deletion counts in dimension three remain open here.
3. **Cubic cover.** Read [the local tests](Spacetime/CubicCover.md), then `Turns.cubic_cover`, `Turns.Q4.sharp` and `Turns.grid_ball`. The cutoff is strictly above 16 sites. The map is onto and locally bijective. The ball bound is one-sided. For the origin of the two-assignment cap, inspect `Turns.cover_of_bell` with `Turns.BellDelivery` and `Turns.A3`. The Bell representation and the demand for strict scores are inputs.

Filter [claims.tsv](Spacetime/claims.tsv) by declaration for a selection of the Spacetime results. Each row gives the exact source line, assumptions, scope, exclusions and related proofs. Use [proofs.tsv](proofs.tsv) for the full index. Counts include private helpers.

- For a **decoder**, [the two receipts](Spacetime/Recoil.md) in `G31.from_shells` cancel opposite Doppler factors after recoil correction. Relativistic mass shells are assumed.
- For a **sharp bound**, read `G35.Reserve.path_bound` with `G35.Reserve.sharp` and `G35.Reserve.fidelity`. Separate equality for a path from a physical implementation.
- For a **necessity result**, read `G35.Flow.matched` and `G35.Flow.changing_branch` together. The second moment is decisive.
- For **one junction**, read [D29](Spacetime/Encounters.md) and `Obligation.dichotomy` with the definitions of Rules and Fit. Classifying one junction alone does not supply D28’s square agreements.
- For **memory cost**, `Distinctions.C29.Gas.Amplitudes.capacity` counts program entries for an explicit schedule and exact compatibility test.

Check [the parity control](Formation/Fixed/shuffled.txt) before treating a successful readout as evidence for geometry. On 16 cells, all four parity checks pass with probability 98.49% averaged over 16 shuffled runs and 98.50% on the unshuffled ring. These are numerical results.

Quote the theorem's quantifiers and resource assumptions. Follow any required physical bridge to a separate proof before combining claims. A manuscript label such as G35 is a source locator. It confers no verification on the rest of that manuscript. These results do not establish Einstein dynamics or the dimensionality of spacetime.

## Finding an idea or a declaration

The latest work and the earlier edition have separate searchable collections. From this folder use

~~~sh
python3 -B search.py 'partner replacement after reversals' --limit 5
python3 -B search.py 'when does a repair clock repeat' --kind paper --json
python3 -B search.py MatchingBridge.handoff --kind proof
python3 -B search.py 'self organization' --core --kind paper --json
python3 -B distinctions-research/tools/find.py --show ThreeRepair.service --json
~~~

Paths from the first three commands start in this directory. With `--core` they start in `distinctions-research/`. For a question that spans both, run both searches. The [source guide](distinctions-research/AGENTS.md) explains the earlier graph and its editing rules. Open [the newer paper list](Papers/index.tsv) with a TSV reader. Some displayed equations retain TeX. Figures are omitted from these plain texts.

[proofs.tsv](proofs.tsv) covers ten indexed collections. Filter by project, file and declaration together. The line number is one-based and the paths start here. The dependencies column lists **transitive axioms**, not the imports or direct calls. A value of `none` means that the dependency audit found no axioms. The current proofs can use standard Lean axioms. The original [proof index](distinctions-research/maps/lean/theorems.tsv) also supplies statement previews. Confirm the enclosing variables before quoting any preview.

## Verification boundaries

- `python3 -B verify.py` checks the file inventory, paper paths, proof locations, exact replays and lookup regressions. It uses the Python standard library. It does not run Lean.
- [Spacetime](Spacetime/README.md) pins Lean and Mathlib 4.37.1. Run `python3 -B Spacetime/check.py` after fetching the dependencies in that directory. Use `--source` to check the index alone.
- [QuantumWalk](QuantumWalk/README.md) has its own pinned Mathlib project. Use `lake env python3 -B check.py` inside that directory after fetching the dependencies. Look up `ShuffleWalk.gerhardt_watrous` for the time average and `ShuffleWalk.best_time` for the infimum over times.
- `python3 -B Literature/check.py` compiles in a fresh directory and checks the named proofs against their transitive dependencies. See the [guide](Literature/README.md) for the hypotheses behind the walk, fixed-rate and witness results.
- `python3 -B Renewal/check.py --new` checks the last two sets of additions and their prerequisites. Omit the flag to audit the 182-module cumulative build. [Verification record](Renewal/VERIFIED.txt)
- `python3 -B Collision/check.py` checks twelve separate modules. The same short module name can have a different meaning in another build. Keep the build directories separate.
- Follow the [original instructions](distinctions-research/Guide/Verification.md) for the pinned earlier projects. [Replay_Batches.py](Replay_Batches.py) supports memory-limited verification from inside the earlier checkout.

The signed matching, chart and local test use the same recipient function. The D4 reflection-history group and the D4 root lattice have different meanings here. The result about the two signal speeds concerns the specified two fields. The work bound is analytical. Report prepared order, reference marks, clock access, stock and degree of control whenever comparing models.
