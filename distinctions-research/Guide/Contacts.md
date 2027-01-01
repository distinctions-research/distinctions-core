# Which past does the switch read?

Give two readers a choice between yesterday’s bit and the bit from the day before. Each reader sets a switch to choose a date. There are two storage slots. If the readers agree, they can sometimes share one slot and free the other for an outside job.

Here is a way to change the pressure to agree. Leave the readers alone. Give the **outside job** one more position on its latch.

## Count the positions

Each history slot holds a date mark and a bit indicating whether the payload is wrong. That gives four letters. A latch can always rest. It has $n$ extra positions when its letter exactly matches the request. The outside job has $k$ extra positions on a match.

Count each microscopic setting once. In this model the apparatus has three kinds of setting.

| Setting | Count | Reason |
|---|---:|---|
| Private slots | $(n+4)^2$ | Each reader has four resting choices and $n$ extra matches. |
| Shared slot, at most one history latch engaged | $(k+4)(2n+4)$ | Either latch may engage. The outside job now has its own slot. |
| Both history latches engaged | $(k+4)n^2$ if the dates agree, zero otherwise | One letter must satisfy both readers. |

Call the sum of the first two rows $B$, and the extra count for agreement $G$. The [counting proof](../distinctions-lean/Distinctions/Observer/MemorySwitch.lean) constructs the finite types of settings and counts their elements.

With eight positions on a successful history latch, $n=7$ because the resting position counts. Raising the outside latch from four positions to five moves $G/B$ from $343/247$ to $392/265$. Those numbers lie on [opposite sides of $\sqrt2$](../distinctions-lean/Distinctions/Observer/MemorySwitch.lean#L89). The finite calculation stops there. Inferring a phase transition requires a choice of growing networks and a theorem about their limit.

## Read a distant switch

Place a switch at each vertex of a finite graph and a copy of the apparatus on each edge. An edge opens when both history latches engage. All the switches in one open component must agree. With free boundaries each component has two choices.

Write $\sigma_u$ for the sign of the switch at vertex $u$. If $u$ and $i$ are connected, their signs multiply to one. Otherwise flip every switch in the component of $u$. The microscopic count remains the same and the product changes sign. Disconnected cases cancel in pairs. This is the [connection identity](../distinctions-lean/Distinctions/Observer/MemorySwitchCluster.lean#L142).

We can probe an edge with endpoints $i,j$ even if we cannot see their switches. Let $D_i,D_j$ be the signs of the delivered date marks. We can also score a wrong payload as zero. Either convention gives the same [calibrated response](../distinctions-lean/Distinctions/Observer/MemorySwitchSignal.lean#L60) after averaging.

$$
\mathbb E\left[\sigma_u\frac{D_i+D_j}{2}\right]
=\gamma\frac{\Pr(u\leftrightarrow i)+\Pr(u\leftrightarrow j)}{2},
\qquad
\gamma=\frac{(k+4)((n+1)^2-1)+n(n+4)}{B+G}.
$$

Lean proves the identity in integer counts before normalization. The graph can have repeated edges. A correlation measured this way tells us how often a path opens to the probe. It does not tell us how long a choice of date persists. The [flip count](../distinctions-lean/Distinctions/Observer/MemorySwitchRelease.lean#L43) and [tape reversal](../distinctions-lean/Distinctions/Observer/MemorySwitchTape.lean#L69) address individual updates. Reversal assumes that the local gate obeys its reflection law.

## When the order of exchanges matters

There is a different experiment in which reversing two steps tests a quantum state. A position moves by a permutation. At each position it also permutes some spin labels. Assume each local spin exchange undoes itself. Two adjacent exchanges can still give different results in opposite orders.

Measure the squared change in the wave after one step, $G_1$. Call the two-step costs $D_+$ and $D_-$ for the usual and reversed spin orders, keeping the position endpoint fixed. Transposing the position indices [interchanges the two costs](../distinctions-lean/Distinctions/Observer/PersistenceGradient.lean#L103) and preserves the one-step cost.

The usual two-step cost is at most four times the one-step cost. For any state that stays positive under this partial transpose (PPT), the [same bound](../distinctions-lean/Distinctions/Observer/PersistenceGradient.lean#L111) holds in expectation for the reversed order. Suppose the observed excess $\langle D_- - 4G_1\rangle$ is $0.2$. The state must be at least $0.01$ in [trace distance](../distinctions-lean/Distinctions/Observer/PersistenceGradientWitness.lean#L56) from every PPT state. The factor of twenty comes from the width of the witness interval, from $-16$ to $4$.

In the [two-survivor experiment](Occupied.md#what-can-two-survivors-prove), the same transpose restricts a measurement. Here it restricts a state. The two tests ask different experimental questions.
