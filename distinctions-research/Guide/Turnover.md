# Has every occupant been replaced?

A switch can replace a reader and leave the recorded sign exactly as it was. Count the changes of occupant directly. Mark every original reader with a flag and clear the flag the first time its site accepts a newcomer. The flags are bookkeeping for the observer. The readers never consult them.

For $N\ge32$ sites, any initial signs and $T$ attempts, the mixed population below satisfies

$$
\Pr(\text{at least one launch occupant remains})
\le N\left(1-\frac{1}{6N}\right)^T.
$$

For failure probability at most $\delta$, it suffices to take $T\ge 6N\log(N/\delta)$. Count all attempted exchanges, including misses. At $N=32$ the bound gives at least 99 percent coverage by 1,550 attempts.

[Check the concrete process](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L476) · [Read the deadline theorem](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L494)

## The draw

Pick three distinct positions uniformly in order. The first is the target $x$. The other two, $y,z$, are readers. Draw a fair candidate bit and independently supply a charged token with probability $63/64$. A charged attempt replaces the target exactly when both readers show the candidate bit. A spent attempt instead requires both readers to match the outgoing sign. Either success installs the fresh sign.

The [finite weights](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L418) give zero to repeated positions. With an admissible triple and a particular candidate sign, the charged and spent alternatives have relative weights 63 and 1. Summing over all tuples gives one.

## The least favorable population

Fix the target. Its $m=N-1$ peers have signs $s_y\in\{-1,1\}$. Let $C$ count ordered pairs of distinct peers with equal signs. Expanding the square of the sum gives

$$
2C=m(m-2)+\left(\sum_y s_y\right)^2.
$$

Even a perfectly balanced set of peers has [agreement probability](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L79) at least $(N-3)/(2(N-2))$. Multiply by the probability $1/N$ of choosing this target, the charge probability $63/64$ and the chance $1/2$ of matching an agreeing pair. The result is [at least $1/(6N)$](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L179) for every current population. Spent successes can only help.

## Why changing signs do not invalidate the count

The [general theorem](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L118) permits arbitrary finite outcomes and states that include past history. At each state it requires the specified joint probability for each charged ordered triple and fresh sign. It also requires successful charged matches to clear the corresponding flag and cleared flags to stay clear.

Apply the same bound again after every transition, whatever the current signs. Lean proves a [geometric bound on the expected number of flags](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L296). If any flag remains, the count is at least one. This gives the [coverage bound](../distinctions-lean/Distinctions/Observer/SustainCoverage.lean#L320) without treating the flags as independent.

The [joint proof](Recruitment.md) tracks turnover, orientation and operating costs on the same draws. It assumes a steady inflow of material and bounds how much charge a closed stock could supply.
