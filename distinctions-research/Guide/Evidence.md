# How much does trustworthy evidence cost?

Two signals meet head-on and disappear. Later a reader sees a pair of bits moving away from their meeting point. Did those bits come from the collision, or were they already passing through?

The answer depends on how the incoming material was prepared. Even a reader who knows the occupation rate of each incoming lane can miss the decisive fact. **How often do the two lanes arrive occupied together?**

## A receipt that can run backward

There are four slots at the crossing. The first two carry horizontal traffic. The other two lead away from the line in opposite directions. The gate exchanges just two words, $1100 \leftrightarrow 0011$. It leaves every other word alone.

| Input | Output | What happened |
|---|---|---|
| 1100 | 0011 | The two horizontal signals retired and left a record. |
| 1110 | 1110 | A single background bit blocked the retirement. |
| 1011 | 1011 | The reader sees two outgoing bits even though nothing retired. |
| 0011 | 1100 | Returning evidence created new horizontal traffic. |

Suppose the incoming transverse bits never arrive together. A single bit may still arrive at any time, even in response to the work. Now two outgoing bits at equal ages certify a retirement. To reconstruct the incoming horizontal slots, put back both signals wherever the reader finds a certificate. Elsewhere the gate left the horizontal slots alone.

[The certificate proof](../distinctions-lean/Distinctions/Observer/SustainEchoCertificate.lean) applies this inverse one date at a time. The active row at date $T$ and the latest $k$ layers of paired certificates recover the active row at $T-k$. A lone outgoing bit carries no authority in that reconstruction.

When both incoming lanes are empty, one copy suffices. In this case the information comparison goes both ways. Two preparations agree on the later row and its $k$ newest upward layers **exactly when** they agree on the earlier row. See `archive_iff` and the [reversible lattice dynamics](../distinctions-lean/Distinctions/Observer/SustainEcho.lean). These statements assume access across the row and a known observation date.

## What a batch of incoming pairs must supply

Choose uniformly among $m$ distinct arrivals. Suppose each lane is occupied with probability $1/3$ in that sample. The individual dates can have different laws. Write $b$ for the sampled probability of $11$. In the order $00,01,10,11$ the average law must be

$$
r_b=(1/3+b,\ 1/3-b,\ 1/3-b,\ b).
$$

The independent-lane benchmark is $Q=r_{1/9}$. Let $P$ be the full joint law of the $m$ pairs. Relative entropy in bits measures the organization supplied against this benchmark.

The [finite accounting identity](../distinctions-lean/Distinctions/Observer/SustainEchoSupply.lean) gives

$$
\frac{D_2(P\Vert Q^{\otimes m})}{m}
= D_2(r_b\Vert Q)
+ \frac{D_2(P\Vert r_b^{\otimes m})}{m}.
$$

The last term measures the extra cost of correlations across pairs or changes in the law from one date to another. It vanishes exactly for independent draws with common law $r_b$. The identity still holds at $b=0$, where the reference in this last term forbids a word. A word with positive probability anywhere in the batch must have positive average probability.

At zero doubles the cheapest supply consists of independent draws uniform on $00,01,10$. Its cost per pair is

$$
\log_2 3 - \frac43 = 0.251629\ldots\text{ bits}.
$$

## Why quiet traffic forces this price

Every incoming double either creates two horizontal signals or encounters at least one horizontal signal that remains present. So the double frequency is at most the mean of the incoming and outgoing horizontal counts. If that mean tends to zero, $b$ tends to zero. Continuity of the finite price curve then gives the same quarter-bit lower bound in the limit, even with correlations across the batch.

[The Lean proof](../distinctions-lean/Distinctions/Observer/SustainEchoPrice.lean) gives the finite bound in `Batch.finite_bound`, the equality condition in `Batch.rigidity`, and the limiting statement in `quiet_bound`. The activity hypothesis concerns actual occupied slots. Two occupied slots can cancel in a parity display.

This calculation prices the state supplied at the boundary. A pair that crosses unchanged can carry its organization onward. Counting its preparation cost as heat released on each visit would count the same resource repeatedly.

## What remains to show

The finite product law attains the supply bound. Proving that an infinite population fed by that law approaches quiet traffic requires a separate stochastic argument. The formal results here also leave open the long-time entropy rate of the archive and whether a finite population can maintain the required supply by reusing its own evidence.
