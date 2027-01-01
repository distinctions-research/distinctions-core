# What changes when the partners change?

A device gets a fresh pair on the first pass. Later it gets a pair assembled from earlier encounters. Can one operation recognize both cases and carry out the required transfer?

[Compare the other models](SecondEncounter.md) · [Inspect the example](../distinctions-lean/Distinctions/Observer/EncounterPartnerCartesian.lean) · [Trace a job](../distinctions-lean/Distinctions/Observer/EncounterTrafficLift.lean)

## The same operation on two kinds of input

Imagine trying to aim one detector at two directions. If it points exactly at the first, how often will it see the second? The answer depends on how much the directions overlap. Here the detector accepts nine independent directions at once.

A pair of spin triplets has nine Cartesian coordinates. Index them by ordered pairs of axes. Let $o$ be the unit vector with entries $1/\sqrt3$ on the three diagonal coordinates and zeros elsewhere. The fresh input is $Ax=x\otimes o$ for any unit vector $x$ in nine dimensions. The alternative is a single distributed state $b$, the normalized identity matrix in nine dimensions. Its entries are $b_{ij}=\delta_{ij}/3$.

In the resulting 81-dimensional space the [overlap](../distinctions-lean/Distinctions/Observer/EncounterPartnerCartesian.lean) is $\langle Ax,b\rangle=\langle x,o\rangle/3$. An operation whose nine successful directions take every fresh input perfectly has already used them all. It can capture only the squared length of the projection of $b$ into that space. That is [one ninth](../distinctions-lean/Distinctions/Observer/EncounterPartnerStation.lean).

Now allow some loss on fresh inputs. Keep the eight directions perpendicular to $Ao$ inside the fresh space. Replace $Ao$ with the unit vector along $Ao+b$. The squared overlap with either $Ao$ or $b$ becomes $(1+1/3)/2$. The worst fresh direction and the returned state now both pass with probability **two thirds**.

The [upper bound](../distinctions-lean/Distinctions/Observer/EncounterPartnerBound.lean) allows any linear contraction $F$ into nine dimensions. A positive guarantee makes $FA$ invertible, so some $x$ has $FAx=Fb$. Apply contractivity to $Ax+b$. Its two output terms agree exactly while its two input terms have only limited overlap. This proves the [bisector construction is optimal](../distinctions-lean/Distinctions/Observer/EncounterPartnerOptimum.lean).

This experiment tests the promises separately. A job score that gives half credit to every failed transition reaches $5/6$ in this scoring model. Implementing all that partial credit in a physical sector and preparing the next pair remain separate tasks.

## When is the other job actually new?

On an infinite line follow a job as it changes between two streams. Number a crossing by the two straight paths $i,j$ that meet there. Consider two periodic rules.

* **Color** makes the job turn when exactly one index is divisible by three.
* **Sum** makes it turn when the two residues modulo three add to at least two.

There are eighteen incoming possibilities after reducing both indices modulo three and keeping the direction. They form two nine-step cycles. On the actual line one cycle advances by $(6,3)$ while the other advances by $(3,6)$. That displacement lets us compare a job with its [entire past](../distinctions-lean/Distinctions/Observer/EncounterTrafficHistory.lean) using a finite table.

| Phases numbered 0 through 8 | First encounter with a core | First encounter with another job | First encounter with that job and a compulsory turn |
|---|---|---|---|
| Color | 4, 7, 8 | 3, 6, 7 | None |
| Sum | 1, 2, 5 | 1, 4, 5 | 5 |

The [phase test](../distinctions-lean/Distinctions/Observer/EncounterTrafficFresh.lean) applies to the translated representatives of both families. Under either rule any five consecutive contacts include a new core and a new opposing job, possibly at different times. [Four can fail](../distinctions-lean/Distinctions/Observer/EncounterTrafficGaps.lean). Only the sum rule forces a turn on a first meeting.

These tables prescribe the traffic. The result follows a job, leaving the reverse count at each fixed core and the physical origin of the routing pattern open in Lean. Compare the [moving-packet experiment](Renewal.md), where the routing and freshness conditions differ.
