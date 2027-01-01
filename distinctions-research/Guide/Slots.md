# When does a place keep a sign?

At launch, mark one side of a particle with a fair sign. The particles move along a line and pass one another. Each carries two slots, one facing left and one facing right. A passage makes the two inward slots interact and the two outward slots interact. Both particles turn their slots around.

Could someone arriving later read the sign, without knowing the sequence of crossings?

The finite calculation distinguishes two possibilities. If neither pair completes exchange at any crossing, every readout unchanged by all crossings sees **the average of one slot per rank**. If the same type of pair completes exchange everywhere, a reader sampling just two slots at one gap retains half the original correlation.

[Inspect the model](../distinctions-lean/Distinctions/Observer/SustainSlotMean.lean#L21) · [Check the finite bound](../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L78) · [Find the two-slot reader](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L31)

## What changes at one crossing?

Number positions from the left. A *cut* lies between two adjacent ranks. Passage moves the owners through the cut. In these coordinates a complete exchange between the owners leaves the signal at its old position.

At one cut let $F,G$ be the two interchanges. They commute and each squares to the identity. Suppose the passage in rank coordinates has the form

$$
W = \frac{(1+x)I+(1-x)F}{2}\,
    \frac{(1+y)I+(1-y)G}{2}.
$$

The two nonzero relative phases can vary by cut. A phase of one means this factor is idle in rank coordinates. For the physical interpretation, the passage includes the reversal of rank at the crossing. This reversal is why phase one corresponds to completed exchange between owners.

For a readout $H$ that commutes with $W$, what else must commute with $H$? The two eigenvalue lists of $W$ are $\{1,xy\}$ and $\{x,y\}$, grouped by the sign of $FG$. Either list can contain a repeated entry. One calculation handles both.

$$
W+xyW^{-1}
=\frac{(1+x)(1+y)}{2}I+\frac{(1-x)(1-y)}{2}FG.
$$

A readout commuting with $W$ also commutes with its inverse. If $x,y$ both differ from one, the coefficient of $FG$ is nonzero. So the readout must respect **both interchanges performed together**. Lean [clears the denominators](../distinctions-lean/Distinctions/Observer/SustainSlot.lean#L59) and proves [the implication](../distinctions-lean/Distinctions/Observer/SustainSlot.lean#L98) directly in an algebra over a field of characteristic zero.

The condition is [sharp for distinct slot marks](../distinctions-lean/Distinctions/Observer/SustainSlotSharp.lean#L120). If a factor is idle, a mark on that pair commutes with the crossing but moves under the simultaneous interchange.

## One slot per rank

A simultaneous interchange sends the left slot at rank 0 to the right slot at rank 1. From there the next cut reaches the left slot at rank 2. The side alternates with each change of rank. Reversing our names for left and right at every odd rank turns that alternating pattern into a constant.

The [orbit theorem](../distinctions-lean/Distinctions/Observer/SustainSlotOrbit.lean#L127) proves both directions. The constant is invariant under all simultaneous interchanges, and every slot with the same constant can be reached. Each orbit has [exactly $n$ members](../distinctions-lean/Distinctions/Observer/SustainSlotOrbit.lean#L146) in a line of $n$ ranks.

Let $g_v$ denote the sign at slot $v$. Assume each interchange carries each mark to the corresponding new slot. Call a readout fixed when it commutes with every passage. For a cyclic trace pairing $\tau$, a fixed readout $H$ has the same correlation with every mark in the orbit. Each interchange preserves the sum of those marks. Consequently their mean $P$ is itself fixed and

$$
\tau(PH)=\tau(g_v H).
$$

This [identity](../distinctions-lean/Distinctions/Observer/SustainSlotMean.lean#L120) allows $H$ to involve every slot jointly. A faithful positive pairing makes $P$ the [unique self-adjoint fixed representative](../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L66) for self-adjoint marks.

Assume the marks are orthonormal in that pairing. Then $\tau(P^2)=1/n$. For every fixed self-adjoint readout with $\tau(H^2)\le 1$, positivity bounds the squared correlation by $1/n$. A [larger correlation](../distinctions-lean/Distinctions/Observer/SustainSlotBias.lean#L86) certifies a completed exchange at some cut.

## What two slots can tell us

Suppose the exterior pair has phase one at every cut. A different cut then leaves the two facing marks at our chosen gap alone. At the gap itself their sum is invariant. Sampling one of the two sides fairly measures half that sum. With orthonormal marks, its [correlation with either starting mark](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L38) is $1/2$. For binary signs this means agreement with probability $3/4$.

Suppose the two pairs receive $j$ and $l$ uses of one pulse of relative phase $z$ before rank reversal. Completion means $z^j=-1$ or $z^l=-1$. Require at least one powered phase to differ from both $1$ and $-1$. With positive counts and total at most three, [the only counts](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L66) are one and two, in either order. Then $z^2=-1$. [Both roots work](../distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L83). The cost restriction matters.

## Where the proof stops

The line, two oriented slots, passage law and action on marks are inputs. To identify the fixed representative with the late posterior of a random motion, one must separately prove convergence to the projection onto the common fixed space. The finite proof does not establish that limit.

A separate [branching calculation](../distinctions-lean/Distinctions/Observer/SustainOrigins.lean#L147) bounds decay under a specified recurrence. With unequal splitting weights, the [route estimate](../distinctions-lean/Distinctions/Observer/SustainOrigins.lean#L421) makes the fair fraction of high-weight routes and the signal weight on the remaining routes simultaneously small. A [tree version](../distinctions-lean/Distinctions/Observer/SustainOrigins.lean#L595) allows different leaf depths once every path is sufficiently deep. These estimates supply no spatial order or slot geometry.
