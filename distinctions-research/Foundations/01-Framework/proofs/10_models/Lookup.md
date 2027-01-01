> Review edition. The parameters, training outputs and run-specific verifiers named in this original note belong to the source experiment. They are omitted here. Treat numerical premises as reported measurements and check the deductions conditional on them.

# The desk experiments

## Which object are we transferring?

Start with 16 employees, a directory P assigning one desk to each, and 16 desk bits x. Use zero-based indices. For a one-hot query about employee i the teacher computes

    a = softmax(e_i W)
    q = a P
    r = softmax(q W)
    output = 1[r x > 1/2].

Rows of P are one-hot vectors. We reuse the original 32 independently trained matrices from the preceding two-read experiment. In the original study there was a unique desk per employee, uniformly random permutations and fair target bits. Supervision was the final bit. The two reads share a 16 by 16 learned matrix. The training run is summarized here. Regenerating the matrices would require the original training setup.

For a fixed query and directory, a response profile is the Boolean function of the payload x. It coincides with reading bit t for every payload iff r_t > 1/2. For sufficiency that bit outweighs all others. For necessity try just that bit on. Agreement of profiles is stronger than equality of mean accuracy and weaker than equality of attention probabilities. All proofs here concern the mathematical function with the saved binary64 parameters, not roundoff at unbounded depth.

## Family certificates

In each of 17 direct matrices D, every diagonal entry is at least 8.6 above every off-diagonal entry in its row, and every row's range is at most 11.3. In each of 15 exclusion matrices E, every off-diagonal entry is between 59 and 62 above its diagonal, and each row's off-diagonal spread is at most 0.2. The verification script checks these comparisons as exact fractions.

A direct read starting from a one-hot query has target weight above 1/(1+15 exp(−8.6)) > 0.9972. Given any probability input with target mass at least 0.8, the direct logit gap to each rival is at least 0.8 × 8.6 − 0.2 × 11.3 = 4.62 > ln 60, so target mass stays above 0.8. Pooling through any deterministic table preserves this guarantee. This proves arbitrary-depth correctness for the direct rule.

For an exclusion first read, weight on the queried employee is less than exp(−59) and every other weight exceeds 1/(1+14 exp(0.2)+exp(−59)) > 0.055. On a permutation the gap in q is at the true desk t. If one other employee moves to t, the gap is at the vacated desk h. In either case, call the gap g. Then q_g < exp(−59) and q_k > 0.055 for each other k. For any E decoder the difference between logits g and k is at least 59 q_k − 62 q_g − 0.2 > 3.04. Thus its output mass on g exceeds 0.58. It reads the vacated desk after the targeted intervention and reads the correct desk before it.

## Splicing and translating

With raw messages, every within-family splice preserves the donor's chosen bit on both specified domains. Direct to exclusion fails, because each rival beats the direct peak at t by at least 59 × 0.8 − 62 × 0.2 − 0.2 = 34.6. For exclusion to direct, compare each rival k with the gap g. Direct off-diagonal spreads are at most 11.3 − 8.6 = 2.7. Thus the rival minus gap logit is at least 8.6 q_k − 11.3 q_g − 2.7(1 − q_k − q_g) > −2.08. The gap gets mass below 1/(1+15 exp(−2.08)) < 0.35, so the single lit gap already witnesses failure. These are failures to preserve the donor over all possible bits. Some individual payloads can still agree.

Now insert one additional application of softmax(q W_E) only for cross-family pairs. The demo uses seed 1. The family labels are supplied. No translator is learned on the test interventions.

- E donor into D receiver. The translator selects g with mass above 0.58. Each rival has mass below exp(−3.04) < 0.048. The D read then has logit advantage at g of at least 8.6 × 0.58 − 11.3 × 0.048 − 2.7 × (1 − 0.58 − 0.048) > ln 15. This follows from 11.3 p_g − 8.6 p_k − 2.7, increasing in p_g and decreasing in p_k. Hence g receives more than half the mass.
- D donor into E receiver. On either specified domain q_t > 0.9972 and each non-target q_k ≤ exp(−8.6), since a redirect only adds to t. In the E translator, t trails every rival by at least 59 q_t − 62 q_k − 0.2 > 58. Among the rivals, any logit exceeds k by at most 0.2 + 62 q_k < 0.212. Thus the translator output p has p_t < exp(−58) and p_k ≥ 1/(1+14 exp(0.212)+exp(−58)) > 0.054 for every other k. The final E read has gap at t greater than 59 × 0.054 − 62 exp(−58) − 0.2 > ln 15.

These proofs apply to every eligible one-to-one directory and target-sharing edit, all payloads, all queries and any trained E as the intermediate translator. Only the two specified types of table are claimed. For instance, on the table [0,0,0,3,4,...,15], query 0 and payload ones at {1,3,4,5,7,8,9,10}, donor 1 followed by receiver 1 yields about 0.499784. Receiver 3 yields 0.501427, on the other side of the threshold. Even within one family, the observer can be extended to separate these learners.

The ideal complement code C(q) = (1 − q)/15 also clarifies the obstruction. For probability row q and row-stochastic P, C(q)P − C(qP) = (1P − 1)/15, with 1 the all-ones row. Thus this recoding commutes with pooling exactly when column sums are one. The finite trained codes only approximate this idealization.

## How the 192 questions recover an unknown rule

Each task hides a different permutation s of the 16 address names. Rather than assume that a student can guess the identity mapping, recode the input rows of each teacher on both reads by replacing W with W[s,:]. This is an explicit test harness intervention. The learned matrices themselves are reused. On valid permutations the resulting answer is the bit at s(P(s(i))). We never give the student or the recovery algorithm s. We do assume the unknown operation is a composition of bijections, and know which input probes to construct.

More generally, suppose a teacher reads the bit at M_P(i) = v(P(u(i))) for unknown permutations u and v. For a fixed P and starting i, four payload vectors give the four binary digits of M_P(i). This takes 4 × 16 binary responses per table. Use three tables, the identity I, the cycle R = (0 1 ... 15) and the swap S = (0 1). Across 192 responses we obtain three permutations. In function composition notation,

    M_R M_I^{-1} = v R v^{-1}
    M_S M_I^{-1} = v S v^{-1}.

The second map swaps exactly v(0) and v(1). The directed cycle in the first map orders them, then identifies v(2) through v(15). Finally u = v^{-1} M_I. The basic protocol works even when u and v differ, as checked separately. In the learned tasks both equal s.

Three complete table views are minimal for identifying two arbitrary untied maps in this protocol. With only P0 and P1, the conjugated element is R = P1 P0^{-1}. A nonidentity permutation h commuting with R always exists, for example R itself when R is not identity. Replacing v by v h and u by P0^{-1} h^{-1} P0 u leaves both views unchanged. This is no assertion of global bit optimality for the tied task. The 192 responses are neither independent bits nor an information lower bound.

Both direct and exclusion teachers give identical binary transcripts on the entire original domain. If promised one of these two families, one extra targeted response is necessary and sufficient to distinguish the family. After recovery take j=s(0) and h=(j+1) mod 16, redirect employee h to j in an identity directory and illuminate only desk s(j). Direct says one and exclusion says zero. The program verifies this for all 32 teachers across all 32 dictionaries. The family and the recovered map suffice to construct a behavioral representative with W=10 I or W=−60 I, with rows permuted by s, on these two domains only. Neither probabilities nor the original numerical weights are recovered.

## Transfer into a smaller student

The student has 64 trainable scalars U in 16 rows of four. Rows of a fixed matrix C enumerate the 16 length-four sign vectors. Effective logits use W=U C^T, rank at most four. Scores for an address are linear in its sign code. Neither U nor C contains teacher weights. The attention mechanism and address vocabulary are supplied. Each trial uses matched initial U entries from N(0,0.3²). All arms use 600 full-batch Adam updates with step size 0.08, betas (0.9,0.999) and epsilon 1e−8. Observation counts and step counts do not imply equal computational cost.

- random_bits fits final bits from 12 fresh permutation-payload pairs, each queried from 16 starts. random_x4 and random_x16 use 48 and 192 pairs. These are fixed datasets within a trial.
- designed_bits fits the exact 192 structured binary responses using the same end-to-end binary loss. profile fits the implied 48 final address classes by negative log probability.
- role fits the recovered single-read map using 16 categorical targets. wrong_role rolls those targets by one position. We provide an analytic factorization prior to the role arm. The result isolates the value of the known model class and factorization. It does not show that a generic optimizer can discover arbitrary mechanisms. The discrete table is already a complete solver, so neural compilation is optional.

Tests use 192 new tables per condition with all 16 starts and iid fair bits. All reported accuracies use the intended direct behavior, including on sharing and further compositions. A compressed direct student trained on an exclusion transcript can disagree with the teacher outside the original domain. The two teachers are observationally indistinguishable on the training domain, so additional assumptions decide which extension to implement.

## Certifying every depth

For each input t and rival k, minimize the logit difference in favor of s(t) over probability queries q with q_t ≥ 0.8. It is linear, so the minimum is at a vertex 0.8 e_t + 0.2 e_i. Compute these comparisons using exact fractions of the learned binary64 parameters. If every difference is at least 3, each single-sign flip is behind by at least 3. The softmax over all 16 sign codes factorizes into four independent binary factors, hence the probability of the intended address is at least (1 + exp(−3))^−4 > 0.8. Any deterministic table accumulates that mass on the intended next address. Induction from a one-hot query gives correct binary predictions at every finite depth. This is a sufficient check. Failing it leaves the model uncertified.

The primary 32 trials vary both dictionary and initialization. A second test fixes the first dictionary and the exclusion teacher, trains 32 fresh starts under the same recovered single-read supervision, and checks all their weights. Attention probabilities differ. The certificate concerns only the selected bit and the specified allowed continuations. It still holds if a different certified student implements each successive read for the same dictionary.
