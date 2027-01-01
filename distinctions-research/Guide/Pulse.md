# How many tours buy one decision?

Sixteen residents give a visiting job 17 possible return periods, from 17 through 33. Suppose the next exchange should happen only at period 33. The [checked column construction](../distinctions-lean/Distinctions/Observer/SustainRouteSixteen.lean) needs **354 tours**. Saving just one tour makes the desired answer impossible within this family.

## Why four rows suffice

A controller applies two kinds of pulses, X and Z. A logical job returns every $d$ tours. Both kinds of pulse must visit each job an even number of times. The order still matters because exchanging X and Z changes the sign. One counts the parity of Z pulses strictly before an X on the same job.

Take a binary generator of degree 344. Lean checks its packed coefficients, their reflection symmetry and one factorization by $1+x^d$ for each candidate period. With 353 slots the generator fits at offsets 0 through 8 on either schedule.

The [pair calculation](../distinctions-lean/Distinctions/Observer/SustainRouteColumns.lean) numbers X coefficients backwards and Z coefficients forwards. For a fixed gap, swapping the two indices gives another contribution of equal weight. Only equal indices survive XOR. This leaves a short sum over positive multiples of the period.

Every pair of allowed offsets has even parity on rows 17, 22, 23 and 33 taken together. So does a constant final exchange. XOR preserves this constraint. The desired answer has a single one on those rows.

At 354 slots use the unshifted generator on X. On Z add copies shifted by three and nine. The two resulting columns cancel on periods 17 through 32 and differ on 33.

## What the proof covers

A [second certificate](../distinctions-lean/Distinctions/Observer/SustainRouteDual.lean) repeats one mask per period. Their XOR on the first 344 dates isolates the last date. It rules out every nonzero cancelling word that short. The elimination theorem expands a cancelling schedule when supplied with cancelling translates whose final coefficient is one. The packed factor witnesses and this abstract expansion remain separate from the translated-pair count in Lean. The lower bound for arbitrary physical controllers would require additional hypotheses.

The [direct construction](../distinctions-lean/Distinctions/Observer/SustainRoutePulse.lean) covers every population size and target period. The [lifetime bound](../distinctions-lean/Distinctions/Observer/SustainLifetime.lean) addresses another cost. For an injective evolution, $D$ distinct simultaneous entries that stay in service for $H$ dates require at least $HD$ service states. A reversible counter attains the bound. Neither count supplies the timing equipment or prepares it.
