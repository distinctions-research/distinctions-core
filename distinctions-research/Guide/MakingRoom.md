# Can two records do another job without a reset?

Write 01 on one slip and 11 on another. Compare them bit by bit, writing 1 wherever they differ. The result is 10. If the slips were independent fair draws, seeing either slip alone would leave all four answers equally likely.

Now send the slips in opposite directions. When they meet again, a machine needs the old answer to finish two exchanges. Can the very same slips give the next machine a fresh answer?

## What the old job requires

Call the answer $(W,Z)$. The first visit to each of two pairs of loads uses a count. The two counts are $W+Z$ and $W+1-Z$. For 10 they are 1 and 2. Each exchange needs its two visits to total two, so the returning machine must supply 1 and 0 respectively. The [two counts identify both bits](../distinctions-lean/Distinctions/Observer/ReturnRoomMailbox.lean#L26).

## From 48 possible rules to two

Write $x,y$ for the two words and $\oplus$ for bitwise XOR. Require the next answer to be uniform given any one of $x$, $y$ or $x\oplus y$. In a four-by-four table of answers, each symbol must appear once in every row, every column and every set of cells with the same XOR.

[Follow one symbol](../distinctions-lean/Distinctions/Observer/ReturnRoomClassify.lean#L28) across the rows. After shifting its first occurrence to column zero, its other three column positions must cycle through the nonzero words. There are two directions around that cycle. Symbols taking opposite directions would [occupy the same cell](../distinctions-lean/Distinctions/Observer/ReturnRoomMask.lean#L59).

All four symbols therefore take one direction. The first row can be any permutation, giving [exactly $2\times24=48$ tables](../distinctions-lean/Distinctions/Observer/ReturnRoomClassify.lean#L115). Require flipping either bit of $x$ to flip that same output bit and [eight remain](../distinctions-lean/Distinctions/Observer/ReturnRoomConvention.lean#L74). Require zero inputs to give zero and [two remain](../distinctions-lean/Distinctions/Observer/ReturnRoomConvention.lean#L78). Exchanging the bit names interchanges them.

Try $N(u,v)=(v,u\oplus v)$. [Replace the first word](../distinctions-lean/Distinctions/Observer/ReturnRoomMailbox.lean#L47) by $x\oplus y\oplus Ny$ and keep the second. Our slips now read 00 and 11, giving the fresh answer 11. Repeating the operation restores the original slips.

## How much information circulates?

On a diagonal of successive reunions, [two consecutive answers](../distinctions-lean/Distinctions/Observer/ReturnRoomMailbox.lean#L68) determine both original words. With the same rule throughout, the third answer repeats the first.

Give each diagonal an independent pair of fair words and fix the rule at every encounter in advance. In an $m$ by $m$ square with $m\ge2$, the two shortest diagonals contribute two bits each. Each of the other $2m-3$ contributes four. The [joint histories](../distinctions-lean/Distinctions/Observer/ReturnRoomDiagonals.lean#L83) therefore carry [exactly $8m-8$ bits](../distinctions-lean/Distinctions/Observer/ReturnRoomDiagonals.lean#L97). A ten-by-ten square issues 200 bits of readings from 72 bits of independent variation.

## Which loss matters?

Withhold one word at closure in each of $k$ independent blocks. Keep both arms of the quantum payload accessible and allow joint decoding. On a four-dimensional code of symmetric and antisymmetric states, the [missing-word error mixture](../distinctions-lean/Distinctions/Observer/ReturnRoomMixture.lean#L47) gives a [sharp squared reference overlap of $2^{-k}$](../distinctions-lean/Distinctions/Observer/ReturnRoomDecoder.lean#L46). A separately saved copy of the word would change the experiment.

A different test interrupts one exchange by diverting it through two occupied loan registers. The only choice is whether to cross their wires temporarily. Exact delivery [forces a crossing precisely when the port labels differ](../distinctions-lean/Distinctions/Observer/ReturnRoomLoans.lean#L76). Skipping that crossing gives [Bell fidelity $9/16$](../distinctions-lean/Distinctions/Observer/ReturnRoomLoans.lean#L110) on the qubit test.

The slips can work again because the next comparison uses their relation. Absorbing fresh damage while keeping all earlier obligations remains a [separate problem](../maps/PROBLEMS.md#self-maintenance).
