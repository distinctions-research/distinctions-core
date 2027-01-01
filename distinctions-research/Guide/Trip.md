# How often does a job make the trip?

At a span of four sites the trip restores every job that takes it. Only **one launch in 32,768** sends a specified job that way. Double the span and the success rate on the route stays perfect. The chance of taking it falls to one in a billion.

Pick a rightward job before the first encounter. Start each site with an independent uniform comparison and private label, each a pair of bits. Randomness enters only at the start. For any positive span $d$ the [finite launch theorem](../distinctions-lean/Distinctions/Observer/SustainTripReturn.lean#L115) gives

$$
\Pr(\text{trip})=2^{-r_d},
\qquad r_d=4d+1-\lceil d/3\rceil.
$$

| Span | Independent bits fixed by the route | One trip per | Restored among trips |
|---|---|---|---|
| 1 | 4 | 16 launches | Half |
| 2 | 8 | 256 launches | All |
| 3 | 12 | 4,096 launches | Half |
| 4 | 15 | 32,768 launches | All |
| 8 | 30 | 1,073,741,824 launches | All |
| 16 | 59 | $2^{59}$ launches | All |

## What the job encounters

A single disagreement turns the job. It goes left for $d$ flights, waits for $2d$ round trips of two time steps each, then goes right for $d$ flights. The test asks for exactly the first three turns and straight passages between them. It stops before inspecting the last encounter.

[Following the job](../distinctions-lean/Distinctions/Observer/SustainTripRoad.lean#L153) gives one path of $4d$ flights. At depth $6d$ the job turns left again. At spans $2,4,8,\ldots$ the four operations restore its state up to a sign, even with a reference attached. At every other positive span exactly half pass the [Bell pair test](../distinctions-lean/Distinctions/Observer/SustainTripReturn.lean#L100). [Skip any one operation](../distinctions-lean/Distinctions/Observer/SustainTripRoad.lean#L188) while keeping the itinerary and the overlap with the initial Bell pair is zero. The [fourth turn argument](FourthTurn.md) explains why doubling matters.

## Where every third constraint went

Number the columns $0$ through $d$ from the waiting site. In column $j$ write $a_j(t)$ for the turn bit at age $t$, measured backwards in visits. The near and far legs meet ages $0$ and $2d+j$. The waiting site needs a turn at either end and zeros between.

Write $a$ and $b$ for neighboring columns. The encounter rule gives an equation with addition modulo two.

$$
b(t+2)=a(t)+a(t+1)+b(t)+b(t+1).
$$

Once $a$ is known, choose the near bit $b(0)$. Changing only the other seed $b(1)$ adds the repeating sequence $0,1,1$ to the entire new column. So we can [set the far bit freely](../distinctions-lean/Distinctions/Observer/SustainTrip.lean#L117) unless its age is divisible by three.

Suppose the far age is $3m$. Then $m\ge j$. Add $m-j$ columns on the left to make a trip of span $m$. The added columns need only match at their two ends. To construct one, read the equation backwards as a rule for successive differences of $a$. The waiting pattern is symmetric about its middle. Integrating from the middle with value zero gives a [shorter symmetric column](../distinctions-lean/Distinctions/Observer/SustainTrip.lean#L31). Repeat as needed.

Now all earlier columns have matching ends. The fourth turn argument on the enlarged trip [forces this pair to match too](../distinctions-lean/Distinctions/Observer/SustainTrip.lean#L68). The extra columns serve only in the proof.

Count $2d+1$ wait bits, $d$ near bits and $d-\lceil d/3\rceil$ freely adjustable far bits. For example, at span four the far ages are 9, 10, 11 and 12. Only 10 and 11 need a free choice. The count includes the final near turn in place of the first far turn. The [equivalence proof](../distinctions-lean/Distinctions/Observer/SustainTripCount.lean#L57) shows that this counts exactly the trips selected before the last encounter.

## Why the count applies at launch

The [color construction](../distinctions-lean/Distinctions/Observer/SustainTripLift.lean#L57) lifts the binary decisions to actual comparisons and labels. A patch still allows free inputs at its left edge. Can real neighbors supply them?

They can. [Each earlier column](../distinctions-lean/Distinctions/Observer/SustainTripCut.lean#L115) supplies one more prescribed date. Undoing the visits recovers a simultaneous launch with [all the requested public comparisons](../distinctions-lean/Distinctions/Observer/SustainTripCut.lean#L142). A boundary label can change in this step. The [forward execution](../distinctions-lean/Distinctions/Observer/SustainTripLaunch.lean#L20) agrees throughout the observed region.

There are $16^{6d+1}$ assignments in the launch cone. Every list of free decisions occurs. Adding a fixed assignment by bitwise XOR translates one decision list into another and is its own inverse. So [all lists have the same number of launches](../distinctions-lean/Distinctions/Observer/SustainTripLaunch.lean#L111).

This gives the probability for a specified job. Overlapping launch cones can share inputs. A rate of independent repeated trials or a law for the spatial frequency on an infinite line needs a further argument.
