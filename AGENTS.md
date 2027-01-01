# Reading and checking this edition

Start with [the problem](distinctions-research/THEORY.md), [recent results](README.md) and [how the results connect](Connections.md). Compare the [uniform coherent source](Paper/main.pdf), [disordered population](Formation/README.md) and protected source of [XXVIII §5](Renewal/Lean_to_Common_World_XXVIII.md). They use different preparations and rates. Use the source for the exact hypotheses. A proof of the arithmetic assumes no physical realization unless that realization is constructed in its statement.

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

[proofs.tsv](proofs.tsv) covers nine indexed collections. Filter by project, file and declaration together. The line number is one-based and the paths start here. The dependencies column lists **transitive axioms**, not the imports or direct calls. A value of `none` means that the dependency audit found no axioms. The current proofs can use standard Lean axioms. The original [proof index](distinctions-research/maps/lean/theorems.tsv) also supplies statement previews. Confirm the enclosing variables before quoting any preview.

## Verification boundaries

- `python3 -B verify.py` checks the file inventory, paper paths, proof locations, exact replays and lookup regressions. It uses the Python standard library. It does not run Lean.
- [QuantumWalk](QuantumWalk/README.md) has its own pinned Mathlib project. Use `lake env python3 -B check.py` inside that directory after fetching the dependencies. Look up `ShuffleWalk.gerhardt_watrous` for the time average and `ShuffleWalk.best_time` for the infimum over times.
- `python3 -B Literature/check.py` compiles in a fresh directory and checks the named proofs against their transitive dependencies. See the [guide](Literature/README.md) for the hypotheses behind the walk, fixed-rate and witness results.
- `python3 -B Renewal/check.py --new` checks the last two sets of additions and their prerequisites. Omit the flag to audit the 182-module cumulative build. [Verification record](Renewal/VERIFIED.txt)
- `python3 -B Collision/check.py` checks twelve separate modules. The same short module name can have a different meaning in another build. Keep the build directories separate.
- Follow the [original instructions](distinctions-research/Guide/Verification.md) for the pinned earlier projects. [Replay_Batches.py](Replay_Batches.py) supports memory-limited verification from inside the earlier checkout.

The signed matching, chart and local test use the same recipient function. The D4 reflection-history group and the D4 root lattice have different meanings here. The result about the two signal speeds concerns the specified two fields. The work bound is analytical. Report prepared order, reference marks, clock access, stock and degree of control whenever comparing models.
