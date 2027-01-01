# Who has the other half?

Eight qubits arrive in two boxes. Each qubit in the first box shares a Bell pair with one in the second. Someone has rubbed out the labels on the second box. The source remembers how it packed the pairs, but you have only a list of ways the labels might have come off.

How large a space would you need to hold **every possible joint state**? Start with the three possibilities below. Each line joins two partners. Compare the middle and right panels to the left.

![All four partners change in both alternatives. Two swaps give overlap one quarter. One four-cycle gives one eighth.](../Reader/pairings.svg)

Both alternatives move four partners. Why is the rightmost state only half as close to the original, measured by amplitude overlap?

Imagine measuring all eight qubits in the same computational basis. For these Bell pairs, each string in the first box has exactly one matching string in the second. Each of the 16 allowed outcomes has amplitude $1/4$. To contribute to the overlap, the outcome must be allowed by both arrangements.

* After two swaps, the first two bits must agree, and the last two must agree. Four strings survive. The overlap is $4/16$.
* After a four-cycle, all four bits must agree. Only 0000 and 1111 survive. The overlap is $2/16$.

## From four pairs to a growing list

Give each site $d$ possible labels. For two matchings $\pi,\sigma$ of $n$ sites, follow one matching out and the other back. A label must be constant on each cycle of that round trip. If there are $c$ cycles, the [overlap](../distinctions-lean/Distinctions/Observer/Pairing.lean) is $d^{c-n}$. If the matchings disagree at $k$ sites, each changed cycle uses at least two of them. The squared overlap is at most $d^{-k}$.

Now let $F_n$ be the entire list of matchings at size $n$. Hold $d\ge 2$ fixed. The [equivalence theorem](../distinctions-lean/Distinctions/Observer/MatchingCriterion.lean) says the following four tests always agree.

| Test | What must hold as $n$ grows |
|---|---|
| Exact span | The real span of all the Bell amplitude arrays has dimension at most $\exp(o(n))$. |
| Entropy | Every probability law on the list gives a mixture of entropy $o(n)$, uniformly over the laws. |
| Purity | For every nonempty sublist, mix its states uniformly. The reciprocal of $\mathrm{Tr}(\rho^2)$ is at most $\exp(o(n))$, uniformly over sublists. |
| Cover | For each fixed $\delta>0$, choose at most $\exp(o(n))$ matchings from the list so that every member differs from one of them at at most $\lfloor\delta n\rfloor$ sites. |

Here a subexponential bound means that **every** positive rate $\varepsilon$ eventually works in the bound $e^{\varepsilon n}$. The starting size may depend on the rate. For the cover it can also depend on the chosen radius fraction.

### Why the tests agree

**Span to entropy.** A mixture lives in the span of its vectors. The entropy of its eigenvalues cannot exceed the logarithm of that dimension. The [matrix proof](../distinctions-lean/Distinctions/Observer/PairingEntropy.lean) constructs the density matrix from the amplitudes and weights. The eigenvalues also give $\exp(-S(\rho))\le\mathrm{Tr}(\rho^2)$. Setting unwanted weights to zero gives the purity test for any sublist.

**Purity to cover.** Pick matchings greedily, keeping each new one more than $r$ sites from the previous choices. A maximal selection covers the list. If it contains $M$ matchings, the diagonal terms of its uniform purity contribute $1/M$. The other terms together contribute at most $d^{-(r+1)}$. With $r=\lfloor\delta n\rfloor$, that second term is exponentially small. A large enough separated set would violate the purity test. This is why the test has to reach the selected sublist.

**Cover to span.** Fix a center. The equality test on one pair is one vector in the $d^2$-dimensional space of local arrays. Complete it to a basis. A matching that changes only $r$ sites uses the equality vector everywhere else. Expanding on those sites gives the [dimension bound](../distinctions-lean/Distinctions/Observer/MatchingSpan.lean)

$$
\dim V \le \lvert C\rvert \sum_{j=0}^{\min(r,n)} {n\choose j}(d^2-1)^j,
$$

where $C$ is the set of centers. For $0<t\le 1$, multiply the sum by $t^r$ and bound it by $(1+(d^2-1)t)^n$. First choose $t$ small, then choose $r/n$ small enough to pay for $t^{-r}$. The [rate proof](../distinctions-lean/Distinctions/Observer/MatchingRate.lean) makes both choices explicit.

### What the theorem buys

Suppose only the first $k$ pairs can be scrambled. There are $k!$ addresses. Yet the remaining pairs are identical in every state, so the dimension is at most $d^{2k}$. For $k=\lfloor n/\log n\rfloor$ this is subexponential, although writing out a permutation can take order $n$ bits. Counting addresses would give the wrong scale.

## What the gate can already do

Suppose the machine has found its start signal. A new $d$-level system arrives. We want two readers to get equally good versions of its state, one now and one later. The [sharing map](../distinctions-lean/Distinctions/Observer/ServiceGateSharing.lean) gives each reader the same marginal. For an input density matrix $\rho$ it is

$$
\frac{d+2}{2(d+1)}\rho+\frac{1}{2(d+1)}I.
$$

For a qubit in state zero, each reader sees zero with probability $5/6$. The proof calculates individual matrix entries, even between different states of the old memory. That matters when the source is in a coherent superposition of possible pairings.

The gate must also work **before** the start signal. Ordinary inputs shift through a queue. Take a trigger with different letters at two positions that exchange under reversal. The [queue proof](../distinctions-lean/Distinctions/Observer/ServiceGateQueue.lean) shows that the trigger and its reversed image are orthogonal. Given room for the service inputs and stored outputs in the required subspaces, [one reversible unitary](../distinctions-lean/Distinctions/Observer/ServiceGateTrigger.lean) realizes the service map. It agrees with the queue on ordinary inputs orthogonal to both trigger spaces.

How long would a search take? Look for a word of length $w$ whose first letter differs from all its remaining letters, which are equal. Two overlapping occurrences are impossible. For $N>0$ consecutive windows of a uniform string the [counting proof](../distinctions-lean/Distinctions/Observer/ServiceGateWindow.lean) bounds the chance of a hit by $N/d^w$ and the chance of a miss by $d^w/N$. The first estimate helps early in the search, the second late.

## How many places must the gate reserve?

Let $K$ be the dimension of a source space covering the whole list. [Passing from real to complex amplitudes](../distinctions-lean/Distinctions/Observer/ServiceGateBudget.lean) costs no extra basis vectors. Give the machine a buffer of $L$ places. It can start service on one of at most $b$ dates, after at least $m$ arrivals. A service age counts how many calls have passed since that start.

At each age, the [joint parent space](../distinctions-lean/Distinctions/Observer/ServiceGateRank.lean) needs at most $nbK d^{n+L-2m}$ dimensions for the stated arrangement of slots. The useful cancellation is easy to miss. Each visit discards one public system, which can multiply the dimension by $d$. But it also removes one future system from the list that still has to be traced out.

With $n$ ages and $d^2$ private children per parent, the bank fits in a reserve of dimension $d^{n+L}$ whenever

$$
n^2 b d^2 K \le d^{2m}.
$$

The [gate and decoder](../distinctions-lean/Distinctions/Observer/ServiceGateAges.lean) use a single allocation for all ages. Supply the identification of the parent and arrival coordinates and the required separation of the service sectors. The proof constructs a private embedding, a reversible unitary and a reader that recovers the stored output from that embedding.

If the subsystem tested by the reverse trigger is maximally mixed, a projection onto $r$ of its $q$ dimensions has squared norm $r/q$ on a purification. This gives a [norm error at most $2t\sqrt{r/q}$](../distinctions-lean/Distinctions/Observer/ServiceGateLeak.lean) over $t$ earlier steps, plus the discrepancy at entry. The marginal condition applies to the trajectory of the ordinary queue.

**What remains open in Lean.** The rank estimate bounds the space needed at each age. The physical queue must still route the occupied outputs into the next age's inputs. We also need to verify the uniform windows and the maximally mixed marginal after conditioning on the start signal, then control the mean loss for every pairing.

[Noise, repair and coherent returns](Repair.md) · [Checking a declaration](Formalization.md) · [Proof index](../maps/lean/README.md)
