# Geometry, Phase, and Operational Time from Local Reversible Service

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

The paper uses a named author and a project contribution statement on page 21. Changes in the TeX bundle can affect line breaks and PDF metadata. The PDF is provided for reading. The numerical transcript is the reproducibility check for the finite examples.
