# Who gets to see the next meeting?

Suppose a traveler could learn at a particular encounter whether its last delivery succeeded. How often would it get there?

For a second trip of span eight, the answer in the binary response model is **one in 268,435,456** of the jobs that qualified the first time. The reason splits into two counts. Only one in $2^{24}$ stays on the route as far as the return leg. Four more independent tests separate that group from the encounter that carries the verdict.

[The first trip](Trip.md) · [Counting who reaches the test](../distinctions-lean/Distinctions/Observer/SustainReunionAccess.lean#L49)

## The first 3d readings are fresh

Initialize a single line of $12d+1$ sites with independent uniform comparisons and labels. The last turn of the first trip starts the next one. Stop observing when the traveler first deviates from the prescribed route. The first $3d$ new encounters cover the outward flight and the entire wait through departure.

Lean constructs a change to the **original launch** that leaves the first window unchanged and adds [any requested list of colors](../distinctions-lean/Distinctions/Observer/SustainReunionFresh.lean#L146) to those new encounters. At each successive date a fresh control enters from the left. Holding the earlier states fixed, the intervening contacts pass its effect along by permutations. Choose it to set the next requested color. Then run the local inverse back to the launch.

XOR with the resulting cut pairs all first qualifications giving one early turn pattern with those giving another. Any fixed pattern therefore has [probability](../distinctions-lean/Distinctions/Observer/SustainReunionRate.lean#L127) $2^{-3d}$. A fixed mask of omissions can change which pattern is required. The count applies separately to each mask whenever passing requires one specified pattern.

Charge one unit for each first qualification and pay three only at a later verification. At every span $d\ge2$ even paying both verdicts yields [at most $3/64$](../distinctions-lean/Distinctions/Observer/SustainReunionRate.lean#L136) per attempt. This pricing leaves out parallel work, earlier contacts and diverted paths.

## Which return tests can make a traveler leave?

Subtract the target turn bits by XOR. An error is now a one. Assume the outward journey and wait have passed. Label each interior omission by its distance $m$ from the right endpoint. Let $f_m$ record that omission and $r_j$ the new error in return column $j$.

* A distance divisible by three cannot be the first failure. The [padding argument](../distinctions-lean/Distinctions/Observer/SustainReunionDecision.lean#L79) applies to every earlier stretch that has passed.
* Assign arbitrary bits to the other return positions. Reading each column backwards from the prescribed outward bit permits exactly these choices. Extend to the shared slope with all old comparison differences zero and [read off a mask](../distinctions-lean/Distinctions/Observer/SustainReunionOrder.lean#L112) from the adjacent labels.
* With the mask fixed, two solutions agree on the interior. At each successive date a difference would have to propagate unchanged across the columns. The prescribed encounter at that date [fixes it to zero](../distinctions-lean/Distinctions/Observer/SustainReunionOrder.lean#L136).

For any family satisfying these binary response equations for every mask, the [rank](../distinctions-lean/Distinctions/Observer/SustainReunionRank.lean#L119) is $k=d-\lceil d/3\rceil$. Uniform masks give all $2^k$ patterns equally often. The last independent test sits one column before the closing turn. Reaching it requires $k-1$ earlier passes. The two verdicts there have [equal audiences](../distinctions-lean/Distinctions/Observer/SustainReunionAccess.lean#L64).

## What the decision means

For a doubling span assume the coupled pulse calculation supplies the following test at every power of two $s\le d/2$, with addition modulo two.

$$
r_{d-s}+r_{d-2s}=\sum_{m=s}^{2s-1} f_m.
$$

At span eight the three blocks are $\{1\}$, $\{2,3\}$ and $\{4,5,6,7\}$. Adding the tests cancels the readings at distances two and four. The completed wait gives $r_0=0$. The [same cancellation at every doubling](../distinctions-lean/Distinctions/Observer/SustainReunionDecision.lean#L48) gives $r_{d-1}=\sum_m f_m$. If odd omission parity means failed delivery, this ordinary turn decision reads the failure.

The [verdict theorem](../distinctions-lean/Distinctions/Observer/SustainReunionAccess.lean#L72) takes the scale tests as hypotheses. Deriving them from the coupled work gates, supplying the response family for those gates and tracking the evidence on diverted paths remain separate problems.

## A different way to count meetings

In the [finite pair model](../distinctions-lean/Distinctions/Observer/SustainReunion.lean), two jobs return through exterior contacts. With fresh uniform exterior inputs an intact start gives more histories that survive and then perform active work. Compare only the survivors after two or more returns and the ordering [reverses](../distinctions-lean/Distinctions/Observer/SustainReunion.lean#L261). Which jobs disappear from the denominator matters.
