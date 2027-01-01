# Reading the new contacts without a table snapshot

A reply to *What a Past Must Carry*. This test uses two occupation photographs at known separation, with the original ring order available. It omits the mobile assignment at both dates. It estimates the map that a final table inspection would find, to a vanishing fraction of errors. It is a statistical decoder using pooled observations, not an autonomous synthesis of that decoder.

## Claim

Use Dense.md and Service.md with fair independent sign occupations or their uniform half-filled sector. Inspect all occupation signs at T and again after $\delta/\lambda$, $\delta=1/8$. Use deviation signs ±1 in the particle-hole coordinates. Do not inspect the table at T. For scoring only, read the final table alongside the second inspection. With probability tending to one the following rule predicts the recipients of $1-o(1)$ of all mobile claims.

Partition the known list of black sites into consecutive blocks of length $\lfloor N^{99/100}\rfloor$, with a shorter remainder discarded. For every full block I and every offset b other than 0 or 1 compute
$$
 C_I(b)=|I|^{-1}\sum_{i\in I} z_{B_i}(T)\,z_{W_{i+b}}(T+\delta/\lambda).
$$
Use the maximizing offset throughout the block, with arbitrary tie breaking. If a legal table is required, fit the closest orbit table to the predictions by Hamming distance. The triangle inequality at most doubles the error.

## A gap independent of size

In a frozen patch at fair trace the two-date occupation correlation is the squared modulus of the propagator entry, by propagating the covariance of the input sign. For opposite colors the zeroth and second coefficients vanish. The third derivative has norm at most 27. A simple present edge therefore gives correlation at least $(\delta-27\delta^3/6)^2>0.013$, while an absent edge gives at most $(27\delta^3/6)^2<0.00008$. The same contrast holds to negligible error on isolated balls of radius $r=\lceil20\log N\rceil$. Theorem D puts both new offsets away from the two permanent offsets with high probability.

## Uniform accuracy of the block scores

Consider first a hypothetical initial table k at T with a good signed shift, retaining the unnormalized block of the state at that table. On the flight cut of Service.md at most $O(N^{24/25}+\log N)$ cells can change contacts. Exclude also collars of the suffix boundaries and exceptional sites of index width $O(r(g+1))$, so all retained endpoints have simple charts in their neighborhoods. Here one may fix a high-probability upper bound $|s|\le 4g$ and a lower bound $|s|\ge\sqrt g$. Since all offsets are $O(g)$, near the editing zone the same collar width suffices around the consecutive intervals of potentially changed indices. For any one block and offset only $o(|I|)$ terms hit an excluded endpoint, uniformly in both. The discarded terms cost o(1) in any score. Ignore blocks actually crossing the suffix boundary, at most a bounded number.

For each candidate term use the union of radius-r balls at its two endpoints, merging if necessary. An absent candidate is still absent in that union, even if the balls overlap. For fixed b the endpoints are injective in i within each color. The unions can be colored with $O(r^2)$ colors so they are disjoint in each class. Discard classes smaller than $N^{9/10}$, at negligible total cost. Under the local reference trace the isolated trials in each class are independent. Apply the same fixed 32nd moment argument as in Service.md for an absolute tolerance 0.002 on each average of products. The failure probability at reference is $O(N^{-14.4})$ per class, including negligible errors from truncating the evolved operators. There are fewer than $N^2$ block and offset combinations. Thus with the stated tolerances every retained block still has the correct offset as strict maximizer.

## Coherence of the unseen table

Before the first photograph, discard the component outside good k by a bound of twice the square root of its probability in trace norm, using a purification. This costs o(1) only once. For any positive failure effect on the remaining state, coherent initial k sectors cost at most L times the corresponding sum for the unnormalized diagonal sectors. This follows by Cauchy–Schwarz on the L summands of a purified vector after applying the square root of the effect. It does not assume that an unrecorded measurement was made.

In each diagonal branch use the cut comparison at negligible error as in Service.md. The density domination there costs at most another factor L per branch, with at most L branches, and at most $2N+1$ extra at fixed half filling. The moment bound beats all these factors including the polynomial union over candidate scores and classes. In the retained cut the final table differs from the starting table on at most the number of permitted transfers in one direction, up to a factor two, hence o(N) entries. Combining the bounds proves the claim. Roles of the occupation signs, the permanent ring order, the two observation dates and the pooled decoder remain specified. This is neither an identification result for completely shuffled data nor an inference of the direction of time.
