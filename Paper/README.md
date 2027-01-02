# Geometry, Phase, and Operational Time from Local Reversible Service

**AI disclosure.** Matthew Houston, a software engineer who is not a mathematician, founded Distinctions, set its broad direction and takes responsibility for publication. ChatGPT Astra 6.3 challenged assumptions in his initial questions, formulated most technical questions and refined them as counterexamples emerged. It did nearly all the mathematics, Lean formalization and computational testing, and wrote most of this paper. Gemini Neon reviewed the arguments. Claude proposed the shuffled-contact control. Lean checks the finite statements listed in §8. The spectral estimates, limits and numerical tests require separate review.

This edition is dated 2 January 2027. It revises the contributor credit and spelling in the original paper dated 1 January 2027. The mathematical statements are unchanged.

[Read the paper](main.pdf) · [Open the source](main.tex) · [Check the numbers](notes.md) · [Rebuild the proofs](../VERIFICATION.md)

A network has fixed links and one movable connection for almost every participant. Can a message keep doing useful work while those connections change? Theorem 5 gives a construction with a prepared coherent excitation, a known witness parity and a decreasing rate of work relative to the moving vacancy. The other four theorems have their own hypotheses.

| Where to start | What you can check |
|---|---|
| [§2](continuation.tex) | What perfect continuation requires under the specified inspection law |
| [§3](formation.tex) | How an ordered ring acquires a local honeycomb chart |
| [§4](fields.tex) | Which wave speeds and readout limits follow on a fixed chart |
| [§5](witness.tex) | When two parts of a retiring system can report the same change |
| [§6](service.tex) | Why one coherent operation can continue through turnover |
| [§7](controls.tex) | Numerical controls, access costs, noise and limits on interpretation |
| [§8](verification.tex) | Exactly which steps have Lean proofs |

The [local formation supplement](Supplements/local.md) supplies the counting argument behind §3. See also [receiver size](Supplements/reader.md), [dephasing](Supplements/rapid.md), [reusable space](Supplements/Room.md), [equilibrium motion](Supplements/Order.md) and [work during formation](../Formation/README.md). References inside these notes to their original companion programs are historical. Use the commands in the [verification guide](../VERIFICATION.md) for this distribution.

The [companion guide](../Sources.md) maps the citations to the numbered extracts. [The follow-up note](../Formation/Fixed/README.md) treats fixed couplings and includes the shuffled control in §7 of the paper.

## Rebuild the PDF

Run the following in a separate copy of this directory with Tectonic installed. The first compilation may need to download TeX packages.

~~~sh
tectonic -X compile main.tex
~~~

Changes in the TeX bundle can affect line breaks and PDF metadata. The PDF is provided for reading. The numerical transcript is the reproducibility check for the finite examples.
