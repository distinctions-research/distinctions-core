# Who gets the qubit?

Put one excitation on any of three carriers. After they interact, can a **different** carrier be certain to report a one? Try seven distinct timings. At each timing you may choose a different source and destination.

In the exchange model below, a yes at every timing pins down the entire gate. Carriers 1 and 2 exchange their quantum states. Carrier 3 gets its own state back. The conclusion holds even if all three inputs are unknown and entangled. Each test requires certainty. Seven lucky observations would tell us much less.

## What moves between trials?

Carriers 1 and 2 interact directly. During one interval, carrier 3 also couples to each of them. Slide this interval along the direct contact while keeping its generator fixed. Each term in the generator exchanges a pair of qubits. Its integrated strength is an angle in radians.

Use nonnegative strengths and a total direct angle strictly between zero and $\pi/2$. The [seven-timing theorem](../distinctions-lean/Distinctions/Observer/ReturnCarrierSeven.lean#L39) forces the direct angle to be $\pi/6$. Both helper angles must equal $2\pi/3 + 2\pi n$ for the same nonnegative integer $n$. For every placement the gate is the swap multiplied by the common phase $i$.

## Why seven?

Three sources and two possible destinations give six ordered pairs. Some pair succeeds twice. Every exchange preserves the number of excitations, so a [certain one](../distinctions-lean/Distinctions/Observer/ReturnCarrierReadout.lean#L53) fixes a whole column of the gate up to phase.

Moving the interval by an angle $d$ mixes the original input with the input obtained by exchanging 1 and 2. The second input carries a coefficient proportional to $\sin d$. The short contact keeps that coefficient nonzero. Subtract the two transfer equations and [the second transfer follows](../distinctions-lean/Distinctions/Observer/ReturnCarrierSlides.lean#L66). Exchange symmetries [determine the remaining columns](../distinctions-lean/Distinctions/Observer/ReturnCarrierBasis.lean#L63).

Carrier 3 really participates. For $n=0$, place the helper interval symmetrically. [Halfway through the angles](../distinctions-lean/Distinctions/Observer/ReturnCarrierPorts.lean#L65), an excitation starting on 1 has probabilities $5/18$, $5/18$ and $4/9$ on the three carriers. Omit both helper couplings and the final transfer probability falls to $1/4$.

## If the encounter has already gone wrong

A [separate six-interval construction](../distinctions-lean/Distinctions/Observer/ReturnCarrierProfile.lean#L105) keeps the first three intervals of an interrupted exchange. The next three finish the swap in either direction of traversal. Their durations depend on the original spacing. All six satisfy the same [incident strength bound](../distinctions-lean/Distinctions/Observer/ReturnCarrierProfile.lean#L35) and together use $5\pi/2$ radians of exchange action. The proof supplies that timing information and access to all three carriers. It leaves open how a population could keep supplying both through repeated interruptions.
