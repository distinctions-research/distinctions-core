# Distinctions · Lean proofs for Palomar

How can two people tell that everyone on a ring has changed seats? How far can a quantum shuffle be from uniform? This branch collects five independently checkable answers from [Distinctions](https://github.com/distinctions-research/distinctions-core/tree/main). The table links each statement to its proof and its [Palomar](https://submit.palomar-registry.org/) submission files.

| Result | Selected project | Comparator path | Files |
|---|---|---|---|
| Two reports certify complete turnover | `Renewal` | [Renewal/comparator.json](Renewal/comparator.json) | [Statement](Renewal/Challenge.lean) · [Proof](Renewal/Solution.lean) · [Metadata](Renewal/formalization.yaml) |
| Quantum shuffles, extending Gerhardt–Watrous | `QuantumWalk` | [QuantumWalk/comparator.json](QuantumWalk/comparator.json) | [Statement](QuantumWalk/Challenge.lean) · [Proof](QuantumWalk/Solution.lean) · [Metadata](QuantumWalk/formalization.yaml) |
| Ben-Av et al., Conjecture 3.3 | `distinctions-research/Planar/Lean` | [distinctions-research/Planar/Lean/comparator.json](distinctions-research/Planar/Lean/comparator.json) | [Statement](distinctions-research/Planar/Lean/Challenge.lean) · [Proof](distinctions-research/Planar/Lean/Solution.lean) · [Metadata](distinctions-research/Planar/Lean/formalization.yaml) |
| Jørgensen, Conjecture 4.15 | `Literature` | [Literature/comparator.json](Literature/comparator.json) | [Statement](Literature/Challenge.lean) · [Proof](Literature/Solution.lean) · [Metadata](Literature/formalization.yaml) |
| Bárány–Kalai, Problem 7.4 for two deletions | `BaranyKalai` | [BaranyKalai/comparator.json](BaranyKalai/comparator.json) | [Statement](BaranyKalai/BKChallenge.lean) · [Proof](BaranyKalai/BKSolution.lean) · [Metadata](BaranyKalai/formalization.yaml) |

## What the eleven theorems say

**Turnover.** A vacancy moves one step at a time around a ring of $n$ seats. It can reverse direction. For $n\ge3$ the arrangements form a cycle of length $n(n-1)$. When $4\mid n$ and $n\ge4$, the two people originally beside the vacancy each report one bit at each of two observations. If their bits agree on both occasions and the common bit changes, every person has changed seats. We also give whole bands of displacements on which the test succeeds. Silence is inconclusive.

**Quantum walks.** [Gerhardt and Watrous (2003)](https://arxiv.org/pdf/quant-ph/0305182#page=8) already showed that the transposition walk underweights full cycles. Their [§4](https://arxiv.org/pdf/quant-ph/0305182#page=13) asks how far the limiting time average stays from uniform. The extension here allows any real class weights on $S_n$. From the identity, the time average converges and its total variation distance from both full uniform and even uniform tends to one as $n$ grows. Against full uniform, the distance also tends to one at the best measurement time from any point launch, and for every positive averaging horizon from the identity. Lean uses [signed characters of subset stabilizers](QuantumWalk/Indicator.lean) to detect long cycles. The separate fixed-site calculation and Young-diagram proof are outside this comparison.

**Planar frames.** For $2q+1$ unit vectors in the plane with $q\ge1$, consider the first exponent $p_q$ at which repeating two orthogonal directions in groups of $q$ and $q+1$ reaches the end of its initial interval of optimality. The threshold increases strictly to two, as in [Conjecture 3.3](https://arxiv.org/pdf/2212.04444#page=12). The additional limit is $(2q+1)(2-p_q)\to1/\ln 2$. Ties are allowed.

**Greedy codes.** For a power of two $k\ge2$, scan the $(k-1)$-subsets of $2k$ labels in lexicographic order. Keep a set unless it differs by one exchange from an earlier survivor. The rule determines a unique family. Its size is half the $k$th Catalan number and each pair of survivors intersects, as in [Conjecture 4.15](https://arxiv.org/pdf/2502.15019v1#page=10).

**Convex hulls after two losses.** A point stays in the convex hull of a finite set in real $d$-space even when any two points disappear. How small a subset can still guarantee that? For every $d\ge1$, put $a=\lceil 2(d+2)/3\rceil$. The least universal bound is

$$
f(d,2)=\max\left\{3(d+1),\ a+(d+2-a)\binom{a}{2}\right\}.
$$

This answers the first part of [Bárány–Kalai Problem 7.4](https://arxiv.org/pdf/2108.08804#page=32). The second part asks for $f(3,k)$ for arbitrary $k$ and remains outside this proof. [Translation and radial rescaling](BaranyKalai/BKDistinct.lean) handle arbitrary targets and distinct points. [The hypergraph step](BaranyKalai/BKBridge.lean) imports XunDi Bai’s [pinned Lean theorem](https://github.com/Gtorens/tuza-set-pair-lean/blob/a18b8cc2a4fca632410e3b5d38baa046d12ca637/TuzaSetPair/Statements.lean) under Apache 2.0. The statement itself imports only Mathlib.

## Check a commit

Use Lean 4.37.1 through Elan, Linux with Bubblewrap and unprivileged user namespaces, Python 3 with PyYAML, Bash and Git. From this branch's root run the source checks and any of the five comparisons.

```sh
python3 -B tools/check.py
bash tools/compare.sh Renewal
bash tools/compare.sh QuantumWalk
bash tools/compare.sh distinctions-research/Planar/Lean
bash tools/compare.sh Literature
bash tools/compare.sh BaranyKalai
```

The script fetches the relevant Mathlib cache where needed, builds the selected Lake project, then runs `lake comparator --config comparator.json --paranoid` with sandboxing. For Bárány–Kalai, standalone Comparator can see only the selected project. The script stages a temporary copy with the sibling Lean library under `.lake/core`. Only the two local path references change. Palomar checks the original paths in the full checkout.

Each Challenge contains one deliberate `sorry` per selected theorem. Each Solution supplies actual proofs independently of Challenge. The three permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

For registration, use `distinctions-research/distinctions-core` with the full 40-character output of `git rev-parse HEAD` from the checked commit. Make one submission per row with the selected project and the repository-relative Comparator path shown above. The Bárány–Kalai modules have a BK prefix to keep them distinct from the Challenge and Solution modules in Bai’s package. The default metadata file is `formalization.yaml` in that project. A local comparison does not confer registry approval.

## Scope of the port

This is a software-only snapshot of the [source edition](https://github.com/distinctions-research/distinctions-core/tree/9f68d6dd620fd125242f40ec7223e899de0ec4da). All 1,133 original Lean files retain their paths. Five statement and proof pairs plus two supporting modules bring the total to 1,145. The five selected builds cover their own proof dependencies. The remaining sources include the large `distinctions-research/distinctions-lean` library, whose full API migration and rebuild are still pending.

[The first-pass migration script](tools/port.py) converts imports and module headers on a working copy of the old sources. Run `python3 tools/port.py PATH` to preview or add `--write` to apply. It skips files already using modules. It cannot repair proof terms or replace a build. Use the [published edition](https://github.com/distinctions-research/distinctions-core/tree/main) for the books, papers and original build instructions. Keep this branch separate from the edition.

Matthew Houston directed the research. [Project credits](https://github.com/distinctions-research/distinctions-core/blob/9f68d6dd620fd125242f40ec7223e899de0ec4da/ATTRIBUTION.md) describe the work of Astra6.3, Gemini Neon, Codex and supporting agents. Each metadata file records the mathematical sources, proof lineage, automation and review status. This software is distributed under the [MIT license](LICENSE).
