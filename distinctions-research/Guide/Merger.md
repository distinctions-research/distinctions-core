# Where can an isolated failure go?

Give three neighbors the public readings 00, 01 and 00. A repair makes all three read 00. Has it succeeded?

In one reversible device the middle site **must disagree again on the next visit, and on the visit after that**. It repeats this pattern forever if the inverse can recover the middle site from those three positions. Changing the traffic outside the three positions cannot help.

The device uses seven possible labels per site. With independent, uniformly random two-bit readings at launch, the middle site starts as the only failure in its neighborhood with probability $3/64$. Every one of those launches forces the same pattern of returns.

[Watch how a discrepancy travels in the simpler ring](Home.md) · [Read the isolated-site theorem](../distinctions-lean/Distinctions/Observer/WitnessMergePin.lean#L60) · [Check the probability](../distinctions-lean/Distinctions/Observer/WitnessMergeIslands.lean#L60)

## What the device does

A site has a public two-bit discrepancy $e$ and a label $h$. Zero discrepancy means agreement. Each label has a readout $\Delta(h)$. Four of the seven labels read zero. The other three read the three nonzero words. A **quiet** site has both readings zero.

Each visit computes a new label $z$ and a public reading

$$
e'=S e \oplus \Delta(z).
$$

Here $S$ exchanges the bits and $\oplus$ is XOR. The labels start blank. The step must be injective on the full state. It must be possible to reconstruct the previous public word and label of one center from its new neighborhood.

The [seven-letter code](../distinctions-lean/Distinctions/Observer/WitnessMergeSeven.lean#L224) uses this rule to run a reversible binary circuit. A pulse means a set bit in that circuit. The seven labels leave room for the current and previous pulse bits because both must vanish wherever the original discrepancy was zero. The code completes the inverse even for states outside the intended computation.

| Physical visit | Public disagreement at a site |
|---|---|
| $3n$ | The pulse at binary step $n$ |
| $3n+1$ | None |
| $3n+2$ | The pulse at binary step $n+1$ |
| $3n+3$ | The same pulse again |

The [visit identities](../distinctions-lean/Distinctions/Observer/WitnessMergePhases.lean#L51) allow the binary operations to depend on the orientation of the colors. If they ignore orientation, [one fixed circuit](../distinctions-lean/Distinctions/Observer/WitnessMergeSeven.lean#L386) runs repeatedly. The circuit and its inverse reach are supplied.

## The proof at a single site

Take a quiet neighborhood of any size $b$. Its dormant labels tell us how to fill a whole row with a quiet output. The inverse of this row is quiet everywhere. Because the inverse at the center sees only the given neighborhood, it must give the same quiet answer on every occurrence of that pattern.

Now start with a nonzero center and zeros at all other sites of that neighborhood. The code [preserves those zeros](../distinctions-lean/Distinctions/Observer/WitnessMergeCompiler.lean). Two successive public zeros at any site force the second label to read zero by the update equation.

If the center ever became quiet, its whole neighborhood would be quiet. Running the inverse one step would give a quiet center at the preceding date. Repeating the argument reaches launch, a contradiction. The center stays active even on the visits when its public discrepancy is zero.

Since every third visit already gives public agreement, the other two must show a discrepancy. This proves a probability floor of $3/4^b$ for a pulse at **every binary step** under uniform independent launch. The three possible nonzero center colors account for the numerator.

[Construct a quiet extension](../distinctions-lean/Distinctions/Observer/WitnessMergePin.lean#L17) · [Trace a successor on a line](../distinctions-lean/Distinctions/Observer/WitnessMergeBarrier.lean#L19)

## Can another seven-letter rule evade this argument?

A different label update might map a quiet neighborhood backwards to a nonquiet center. The counting argument below covers that possibility. It allows different inverse rules in different blocks.

Divide a finite array into $m$ disjoint blocks of $b$ sites each. Each block must contain the inverse view of its chosen center. There are $Q=4^b$ possible initial words per block, $M=28^b$ possible output words and exactly $Q$ quiet output words.

Pick a block and a launch uniformly. For **any** three consecutive dates $t,t+1,t+2$, count two events.

- $F$ occurs if the block shows a public discrepancy on at least one of those dates.
- $H$ occurs if the block started with just the designated center reading 01, and another site in that block has shown a public discrepancy by date $t+1$.

The [finite bound](../distinctions-lean/Distinctions/Observer/WitnessMergeFloor.lean#L104) is

$$
\Pr(F)+\Pr(H)\ \ge\ \frac{1}{6Q\ln(2M)}.
$$

The two events can overlap. The second detects a formerly agreeing site taking on a discrepancy. It makes no claim about the path the discrepancy followed. If every initial agreement is protected, $H$ is impossible. A [positive floor](../distinctions-lean/Distinctions/Observer/WitnessMergeFloor.lean#L118) then holds on every three-date window.

### Why the count works

Each block has to pay in one of two ways. If quiet neighborhoods reverse to quiet centers, the isolated launch forces $F$ or $H$. Otherwise a particular quiet output word forces $F$. Its preceding center was nonquiet. And every nonquiet output at $t+2$ already forces $F$.

There are exactly as many quiet words as initial words. Losing even one such word matters. Assign small weights to expensive output words and weigh the others so their total stays within the launch capacity. Multiply these weights across blocks. Injectivity bounds their sum over all launches, regardless of how correlated the outputs are.

The [two sets of weights](../distinctions-lean/Distinctions/Observer/WitnessMergeToll.lean#L26) handle blocks that charge different sides. A [logarithm inequality](../distinctions-lean/Distinctions/Observer/WitnessMergePrice.lean#L31) converts the product bound into an average error bound.

## Paying with a correlated launch

The [general theorem](../distinctions-lean/Distinctions/Observer/WitnessMergeFloor.lean#L63) allows **any** joint launch distribution. Let $d$ be its relative entropy from uniform in nats, divided by the number of blocks. The block is still picked uniformly. Then

$$
d + \ln(2M)\bigl(\Pr(F)+\Pr(H)\bigr)\ \ge\ \frac{1}{6Q}.
$$

Under protection, [counting every public failure](../distinctions-lean/Distinctions/Observer/WitnessMergeRates.lean#L60) gives a bound in terms of the expected fraction $\alpha_t$ of disagreeing sites.

$$
d + b\ln(2M)(\alpha_t+\alpha_{t+1}+\alpha_{t+2})\ \ge\ \frac{1}{6Q}.
$$

For the compiled device, each new mask appears twice. If $p_n$ is its expected fraction of pulses at binary step $n>0$, [the bound at that step](../distinctions-lean/Distinctions/Observer/WitnessMergePressure.lean#L44) is $d+2b\ln(2M)p_n\ge 1/(6Q)$. These constants are lower bounds. Their optimal values are unknown.

## What service still owes

Clearing a public reading and serving an inherited job are separate tests. Three earlier finite results make that distinction precise.

| Requirement | Checked consequence |
|---|---|
| Keep $n$ distinct jobs and discharge each within the next $n$ departures | [A fresh arrival must leave exactly $n$ transactions later](../distinctions-lean/Distinctions/Observer/WitnessMergeLine.lean#L340). |
| Route marked and unmarked payloads through adjacent exchanges | [A reversible sweep](../distinctions-lean/Distinctions/Observer/WitnessMergeLine.lean#L93) puts marked jobs first in reverse order and keeps unmarked jobs in their original order. |
| Merge two streams while allowing at most $g$ missed jobs at a cut | [A common service order exists](../distinctions-lean/Distinctions/Observer/WitnessMergeDebt.lean#L428) for equal totals and identical milestone order, recording each group of $2g+1$ jobs per stream. |

The finite bounds leave open whether one fixed local rule on an infinite line can make average disagreement vanish from independent disorder by recruiting initially aligned sites. Such a rule would still have to preserve the original jobs and account for the material carrying their records. [The larger renewal question](Frontier.md) asks how those encounters arise.
