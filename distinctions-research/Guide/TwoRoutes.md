# Why three questions? Why half an exchange?

Two memories keep their individual answers. How much could a list of those answers and all their pairings miss? A second puzzle concerns moving memories. If the original carriers leave, what lets a stranger find an answer?

## Count the questions that survive

Give each owner $d\ge2$ binary questions. An axis names a question. Its matrix is self-adjoint and squares to the identity. Different axes of one owner anticommute. Questions belonging to different owners commute.

In [WitnessAccess.lean](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L298) an additive, positive map preserves the identity and obeys the stated positivity rules. Suppose it fixes every individual question. Then it [fixes products](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L365) of commuting sharp questions too.

The list contains $L=1+2d+d^2$ entries including the constant. Let $h$ be an [upper bound](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L724) on the number of mutually orthogonal fixed sharp tests, using $\mathrm{tr}(AB)=0$ for orthogonality. When $d\ne3$, [extra_count](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L733) finds at least $(d-1)^2$ more. That gives two ways to count.

| Include the constant? | List size relative to the bound if $d\ne3$ |
|---|---|
| [Yes](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L757) | $L/h\le9/10$ |
| [No](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L764) | $(L-1)/(h-1)\le8/9$ |

**Exceeding either fraction forces three axes. Equality allows two.** Take the real matrices $X,Z$ on each side. Nine products of $I,X,Z$ leave exactly one of ten real symmetric directions uncovered, $W=ZX\otimes ZX$. In [Can eight readings miss a whole bit?](../Reader/bit.html), switch the input between $-1$ and $+1$. Only the joint test $W$ changes.

## A separate test needs no count

Use common axis labels. After one contact, look for an output whose response to reversing the first input depends on the sign of the second. The mathematical test is $\mathrm{tr}(A(G_i)G_aL_b)\ne0$, where $A$ pulls the output question back to the input.

[parity_from_jordan](../distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L877) assumes at least two axes, additivity, the stated sign and adjoint laws, and $A(HX+XH)=HA(X)+A(X)H$ for every same-axis parity $H=G_tL_t$ and self-adjoint $X$. Conjugating by $H$ flips the output for every label except $i$. The product flips only at $a,b$ if these differ. The trace can survive only when the patterns match. So $i,a,b$ are distinct and exhaust the labels.

These results count memory axes. Interpreting them as complex qubits takes more structure. [Four questions that force a fifth](FourQuestions.md) explains how full preparation access and exclusion of a hidden perfect bit enter a separate proof of shared complex orientation. Identifying axes with spatial directions would require a physical argument.

## Two ways to select the same pulse

Let $F$ exchange two signals. Each argument below selects $U=(I\pm iF)/\sqrt2$, so $U^2=\pm iF$. Neither sets a two-visit deadline.

**Follow the evidence.** Choose a branch fairly at every fork. If the same unequal split recurs at every fork, almost all the signal concentrates on routes that a fair sample almost never takes. [SustainOrigins.lean](../distinctions-lean/Distinctions/Observer/SustainOrigins.lean#L421) proves this separation. Forbidding such concentration forces equal shares. For a partial swap $I\cos\theta + iF\sin\theta$, the shares are $\cos^2\theta$ and $\sin^2\theta$. Equality gives the stated pulse up to overall phase. The argument in *What Outlives Its Carriers?* that persistent correlations in a mixing gas first force a partial swap remains a written proof.

**Follow a place.** Give each particle two oriented slots on a line. For orthonormal marks on $n$ ranks, a normalized fixed readout with [squared correlation above $1/n$](../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L86) forces a completed exchange somewhere. Require one pair to split the signal and minimize the positive pulse counts. [SustainSlotGap.lean](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L66) checks the minimum of three uses of a common pulse. One pair gets one use. The other gets two and completes exchange, forcing the relative phase $z$ to satisfy $z^2=-1$. Dropping minimality loses the angle. [When does a place keep a sign?](Slots.md) distinguishes this finite argument from the written convergence claim for random motion.

In [Carriers Lab](../Labs/Carriers_Lab.html), try **Three to one** and **Equal shares** in panel 4. Then **Replace both owners** in panel 1. At the gap, each passage acts by $FU$ because the owners trade places. Given those two persistent slots, one independent fully mixed input and a fair choice of side, [RallyCarriers.fair_side](../distinctions-lean/Distinctions/Observer/RallyCarriers.lean#L92) gives **3/4 success on one terminal read** after any finite passage schedule.

[Replay both examples](../tools/flagships.py) with `python3 -B tools/flagships.py access` and `python3 -B tools/flagships.py carriers`.
