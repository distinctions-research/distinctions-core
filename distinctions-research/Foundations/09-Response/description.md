# Description length under recoding

This section asks how much of a dynamics table must be specified even if state names are free. It concerns worst-case systems, unlike the explicit XOR register, which has a tiny program.

## 1. The invariant and metric

Write N=2^n. A system is an ordered list of reversible actions on N states. The same relabeling must be used before and after every action. Define distance as the minimum, over a single common bijection of the two state sets, of the fraction of (state,action) pairs on which the successors disagree under that bijection. Use uniform states and named actions. This is a metric on simultaneous conjugacy classes since common recodings preserve Hamming distance. For one action the exact class is its cycle histogram.

Let K(ε) be log₂ of the minimum number of reference systems whose ε-balls cover this quotient space. This describes a worst-case codebook. It is not an individual description length. One can use arbitrary deterministic targets as centers in lower bounds by the triangle inequality. Approximation is single-step only. No bound on cumulative trajectory disagreement is intended.

## 2. One action

For 0≤ε≤a sufficiently small absolute constant define m=min(√N,1/ε) with 1/0 infinite. The result is

    K(ε) = Θ(m).

### Exact upper bound and a locally decodable table

Write the distinct cycle lengths in increasing order d_1<…<d_D with multiplicities b_i, and gaps g_i=d_i−d_(i−1), starting at d_0=0. We have D≤√(2N), sum d_i b_i=N, d_i≥i and sum (D−i+1)g_i=sum d_i≤N. Apply AM–GM to i b_i and to (D−i+1)g_i. Since D!≥(D/e)^D, both sums of binary logarithms of b_i and g_i are at most D log₂(eN/D²)=O(√N). Encode each gap and multiplicity by its binary expansion prefixed with one fewer zero than its bit length (Elias gamma). Total length is O(√N).

Assign consecutive labels to consecutive cycles grouped by length. A useful random-access implementation packs whole (gap, multiplicity) records greedily into blocks of 10(n+1) bits. Individual records have length at most 4n+2. All but the last block are at least half full. Each block adds O(n) bits for starting length, mass interval and record count. A state's label lies in exactly one block interval. The matching block determines the successor by parsing at most O(n) records, finding the group, and incrementing modulo its cycle length relative to the group start. This takes polynomially many binary gates in n given the correct block. A block address may be existentially specified and checked by interval membership, with a unique valid choice.

### Approximate upper bound

If N is small use the exact code. Otherwise take M the smallest power of two at least (4/ε)² and no larger than N, and t=N/M. For every length d≤√M retain t floor(b_d/t) cycles. Fewer than t√M short cycles remain. The number of long cycles is at most N/√M. The remaining total mass is divisible by t. If positive, cut each remaining cycle once, concatenate their paths and divide the result into t cycles of equal length. This changes at most 2N/√M+t edges. The resulting permutation is conjugate to Q times identity on t labels, for a permutation Q on M states. The exact code for Q costs O(√M)=O(1/ε) bits. If the target M would exceed N use the exact original code, also within the bound.

### Packing lower bound

Choose r=floor(c m) for a small fixed c<1/64. For each of r potential lengths 2,…,r+1, include either zero or R=floor(N/(2r²)) copies according to one bit of a codeword, filling the remaining states with fixed points. For r≥2 the total mass fits. By greedy removal of Hamming balls there are 2^Ω(r) such words at pairwise distance at least r/4. Their cycle histograms differ in ℓ₁ by at least Rr/4. Changing q outgoing edges of a permutation can destroy at most q old cycles and create at most q new cycles, even after optimal recoding. Thus the pairwise distance is at least Rr/(8N)≥1/(32r)>2ε. Each ε-ball covers at most one. Small bounded r can be handled by identity and a derangement.

## 3. Two actions

Already for pairs of full N-cycles, both individually conjugate to increment modulo N, the corresponding covering cost is

    K_pair(ε) = Θ_ε(N log₂ N),   for any fixed 0≤ε<1/2.

There are ((N−1)!)² labeled ordered pairs. A reference pair has at most N! common relabelings. For each relabeling, at most 2^(2N) N^(2εN) labeled pairs are within the error budget (choose which entries to change and arbitrary new values). Taking binary logs and using the elementary factorial estimate gives a lower bound of (1−2ε)N log₂N−O(N). Storing both tables achieves the matching order. At ε≥1/2 the family of pairs of full cycles can be covered by one center, by fitting the first cycle and ignoring the second. This endpoint depends on the average over actions.

The shared coordinate system creates the cost. If the two actions could use unrelated labels without a translation cost, the second statement would be false. This counts generic pairs, not familiar tasks with short generative descriptions.

## 4. Converting bits to hidden Boolean variables

Fix k≥3. An encoding on v bits using arbitrary clauses of width ≤k has at most O_k(v^k) possible clauses, hence at most 2^O_k(v^k) formulas. Allow unused hidden bits to pad a smaller encoding. For a fixed number of actions take one formula per action in the same visible labels, with new hidden values for each transition. A formula specifies a system only when every visible input has a unique output. The covering results imply

    (2n+h)^k = Ω_k(min(√N,1/ε))              for some single action,
    (2n+h)^k = Ω_(k,ε)(N log₂ N)            for some pair of full cycles, ε<1/2.

The first inequality can be weak when n itself is large relative to the approximation target. The following matching exact worst-case orders ignore clause count and incidence degree.

    Single reversible action, exact                 Θ_k(N^(1/(2k))) hidden bits
    Pair of reversible actions, fixed ε<1/2         Θ_(k,ε)((N log₂ N)^(1/k)) hidden bits

To see the upper bounds, a lookup table with T rows and W output bits can be enforced with O_k((TW)^(1/k)) hidden bits in the regimes here, where W=O(log T) and T is large. Pad the address space to a power of two by less than a factor of two. Put L=(TW)^(1/k). Split the address into k chunks, the first k−1 having about L possible values each and the last about L/W. Rounding bit counts changes constants depending on k. Build one-hot equality indicators for each chunk with binary prefix gates, at cost linear in its alphabet. For each possible last value, each returned bit j, and each b in {0,1}, build the indicator “last value matches AND returned bit j equals b”. For every address and payload bit, forbid the conjunction of its first k−1 indicators and its last indicator for the wrong value. Those clauses have width k. Padding is explicitly invalidated where a block is guessed. This fixes all returned bits and all helper gates uniquely.

For two arbitrary actions apply this directly to successor tables of N rows and n bits. For one action use the compressed block table above, T=O(√N/n), W=O(n). The polynomial-in-n gates checking and decoding the guessed block have negligible auxiliary cost asymptotically. Pad to a fixed worst-case table size if there are fewer records. Deterministic gates of fan-in two cost width at most three. For the approximate single-action upper bound compute only Q and copy the remaining bits, giving O_k(min(√N,1/ε)^(1/k)) hidden bits. These upper bounds admit unique completions. Between the two models one pays for lookup table contents through many clauses. This says nothing about efficient evaluation of arbitrary compressed descriptions.

## 5. What these bounds cannot do

The distribution on cycle histograms is different from the distribution on uniformly sampled labeled permutations. Exponential worst-case lower bounds over arbitrary tables, especially incompressible tables, are not lower bounds for explicitly given problems with short programs. Even the XOR example admits small local circuits. No step in this argument separates P and NP.
