# Can disagreement pay for its own repair?

Two travelers disagree. Each carries a job that still needs its original instructions. At the next reunion, can their successors independently give the same public answer and still finish both jobs?

Yes, if a spare label arrives in a known state. The price shows up later. A machine with enough space for two quiet visits per failed start can follow this schedule.

| Return number | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Public mismatch | 0 | 0 | 1 | 1 | 0 | 0 | 1 | 1 |
| Mismatches so far | 0 | 0 | 1 | 2 | 2 | 2 | 3 | 4 |

Stop uniformly at one of the eight visits. On average, the observer has seen $14/8$ mismatches. In the stationary model below, **no strategy with that space allowance can lower this average**. The same cycle wins for every choice of horizon. The result concerns a uniform stopping visit. Choosing a particular deadline changes the objective.

## How to keep both promises

Use two-bit words. Write $+$ for XOR and $S$ for exchanging the coordinates. At an encounter the two first records $a,b$ give discrepancy $e=a+b$. The pending records $x,y$ and the two original obligations specify the next commands

$$
p=x+S(y+a),\qquad q=x+S(y+b)=p+Se.
$$

A label $h$ travels with the second obligation. The discrepancy and pending word select a reversible permutation sending $h$ to $z$. The next owners read $p$ and $q+\Delta(z)$, respectively. The second owner privately removes the mask $\Delta(z)$ to recover $q$. When $\Delta(z)=Se$, both public records say $p$.

The [gate and its inverse](../distinctions-lean/Distinctions/Observer/WitnessRepair.lean) work on every input. The [work identity](../distinctions-lean/Distinctions/Observer/WitnessRepair.lean#L233) allows any job alphabet and invertible operations indexed by the words. It follows the due and pending loads through their exchange. A quantum implementation with physical timing constraints would require more.

At fixed $y$, the update of $(e,h)$ alone is reversible. If every discrepancy at any of $L$ initial labels must give zero next time, the outgoing labels must distinguish all $4L$ inputs. [Lean checks the count](../distinctions-lean/Distinctions/Observer/WitnessRepairTrack.lean#L24). Four labels suffice for immediate capture from one idle state.

## Why failures come in pairs

Assume a clean idle packet remains clean idle and its mask vanishes. Assume every mismatch with an idle label becomes quiet at the next return. Set aside the permanently clean idle sector. Mark every visit with an idle label in the remaining histories. Call it a launch, even when a packet has been here before.

A marked visit has a mismatch. Its predecessor also had one. Otherwise the zero mask on the arriving idle label would have left it in agreement. Its predecessor cannot be marked, since a mark guarantees a quiet next visit. Each marked visit therefore accounts for **two distinct bad visits**. Other failures may also occur.

[Derive the pair from the local gate](../distinctions-lean/Distinctions/Observer/WitnessRepairTrack.lean) · [Compare the original transport rule](Home.md)

## The exact finite price

Use a finite sample of histories with nonnegative weights. Before conditioning on a marked start, take the same statistics at shifted times within the window. [The precise condition](../distinctions-lean/Distinctions/Observer/WitnessRepairPrice.lean#L49) compares a starting mark, the intervening count of mismatches and a final quiet indicator. Successive controls may be correlated.

Suppose the weight of quiet states is $k$ times that of marked states, where $k$ is a positive integer. Condition on a marked start of positive total weight. Write $B_j$ for the number of mismatches at visits 1 through $j$. For any horizon $n$, set $r=\lfloor(n+1)/(k+2)\rfloor$. The [minimum](../distinctions-lean/Distinctions/Observer/WitnessRepairCycle.lean#L169) is

$$
\min\;\mathbb E\left[\sum_{j=1}^{n}B_j\right]
=2rn-r(2r-1)-kr(r+1).
$$

Divide by $n$ for the mean count at a uniformly selected stopping visit. A launch with three possible nonzero discrepancies and $H=1+3k$ labels has this space ratio under uniform reference counting. There are three dirty starts and $H-1$ quiet states outside clean idle. [A separate bound](../distinctions-lean/Distinctions/Observer/WitnessRepairPrice.lean#L97) allows other label counts.

### Count the same quiet visit twice

1. [Look forward from a launch.](../distinctions-lean/Distinctions/Observer/WitnessRepairWindow.lean#L83) At each visit charge the positive part of $2r-B_j$. At bad visits these charges decrease through distinct positive values at most $2r-1$. They sum to at most $r(2r-1)$.
2. [Look backward from a quiet visit.](../distinctions-lean/Distinctions/Observer/WitnessRepairWindow.lean#L132) The most recent mark can charge at most $2r$. Each earlier mark has already seen two more bad visits. The total charge here is at most $2r+(2r-2)+\cdots+2=r(r+1)$.
3. Shift the observations to identify the two counts of quiet charges. This yields the displayed lower bound for **every** integer $r\ge0$. The stated choice gives equality for the cycle.

Use one idle label and $k$ positions for each nonzero discrepancy. Advance by one position per return. The [grid construction](../distinctions-lean/Distinctions/Observer/WitnessRepairAttainment.lean#L96) realizes the optimal sequence along any available diagonal from a dirty idle start. A uniform initial phase gives the stationary comparison ensemble. Actual preparation selects the marked phase.

## What can an observer infer?

For one history, subtracting adjacent prefix totals gives the cumulative count. Subtract again and only the last mismatch bit remains. If an ensemble attains the minimum for three consecutive horizons, the last bit has mean zero or one. [Every marked start with positive weight](../distinctions-lean/Distinctions/Observer/WitnessRepairRigidity.lean#L51) must therefore give the very same bit. Hidden routes can still differ.

The bound follows an intact packet. If neighbors can split its information, trade space and reassign future obligations, the paired marks may cease to exist. To test such a rule, identify what carries the old instructions and check how the required initial order is replenished. This is part of the [renewal problem](Frontier.md).
