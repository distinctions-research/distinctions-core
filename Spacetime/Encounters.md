# What an encounter must remember

Suppose a worker receives a message saying that all the exchanges happened. Can it complete the next job without knowing the order? The answer depends on which question survives. Three finite results show how little information can matter and how quickly the cost can grow.

## A single bit at a time can expose an entire order

Start a localized input at position $j$. In the specific Recursion C29 sequence of two-site gates, the amplitude at $j$ stays nonzero. The amplitude two positions farther along is nonzero exactly when bit $j$ in the schedule is present and true. This works for **every finite binary word**, even if two candidate words differ in just one position.

Consider a program that can be used for all those schedules. The formal decoder requires proportional output amplitudes on the two tested positions, weighted by the program overlap. At a differing bit one amplitude vanishes and its counterpart survives. The common nonzero reference amplitude then forces the overlap to vanish. Distinct words cannot share a program entry whose self-overlap is nonzero.

**Ten decisions therefore require at least 1,024 program entries.** In general the lower bound is $2^k$. This counts entries in a covering list under the specified overlap test. It says nothing by itself about how many physical qubits a noisy implementation needs.

[The gate and detector](Spacetime/C29Gas.lean#L505) · [Program count](Spacetime/C29Gas.lean#L510)

## A comparison may survive after all the names disappear

Write a letter on every slot, using the same letter across each block. Suppose every block has at least two slots. Require the letters to remain constant within blocks after any single exchange, including doing nothing. Then **the entire word is constant**. A mismatched exchange would put a different letter next to the unchanged one in its block. The converse holds for any alphabet.

This [exchange theorem](Spacetime/C28Strangers.lean#L139) says which words survive the test. The route from physical observables to this alphabet and the analysis of restricted families of hidden permutations are separate arguments. The contrast with the order detector comes from the choice of task.

## A local return rule can determine the shape of a junction

Now stand at one junction. Think of its arms as vertices of a graph. Two arms are linked if one can follow the other. At each inlet, legal plays exist, each uses all but two arms, and every neighbor occurs in some play. On a link that belongs to a triangle, a return has to identify the same arm by an injective map on the values that can actually occur there, including absence. Finally, adjacent arms have at most two common neighbors.

Under these assumptions the graph either has **at most four arms and no triangle**, or it has **six arms in three opposite pairs**. In the six-arm case each arm links to the four arms outside its own pair. The possible missing partner is determined by the rules. No pairing was specified at the outset.

[Exact rules](Spacetime/D29Obligation.lean#L31) · [Dichotomy](Spacetime/D29Obligation.lean#L248) · [Realization](Spacetime/D29Obligation.lean)

This conclusion concerns one junction. The [D29 manuscript](Manuscripts/D29/Transfer.md#3-grid-theorem) states extra conditions for joining them. Under [D28’s different rules](CubicCover.md), agreement around squares is forced and every finite connected example above 16 sites is covered by the cubic grid. A rule that builds the network and guarantees cubic growth over a specified range remains open.

## Where time enters

A list of delay widths can identify a missing position. [ReturnHome XXXIV](Spacetime/RH34Insertion.lean#L29) proves that a point inside one half-open interval determines its exact slot, including at the left endpoint. This assumes the widths and the measured offset are available.

The finite [record-age model](Spacetime/AgeBudget.lean#L70) instead restricts what a reader can learn about an unknown age. In a grid of $T>0$ ages, a common envelope of cost $d$ caps each normalized lag mass at $d/T$ when both rows and columns of the shift table are permutations. A repeated column breaks the cap. To turn this into the continuum clock law one still needs the signal inequality and the analytic estimates.

[Two crossing clocks](Spacetime/I08Crossing.lean#L552) give a third kind of evidence. The two contact equations force a polynomial identity. The identity alone does not count physical roots or prove decay.

These examples use different information. A known offset, a message about time and a clock carried by the dynamics are different hypotheses. For the consequences of carrying a clock through a recoil, read [the two-receipt experiment](Recoil.md).
