# Learning the rules from distinctions

*How to choose a small set of experiments when the dynamics are unknown*

[Horizon.md](Horizon.md) bounds a change of **initial object** in a known system. Now even the rules may be unknown. We select the experiments, fit a possible law of motion, and ask for agreement on *every* later adaptive test. This change of question costs an additional power of time.

## 1. The access assumption

There are $n$ named preparations. After each interaction the conditional continuation from any of them is equivalent, on every future experiment, to some mixture of the same named preparations. The mixture can depend on the preparation, action and observed outcome. The coefficients are unknown. This is a strong closure and reset assumption.

It implies a representation by nonnegative matrices $M_{a,o}$ with $\sum_o M_{a,o}\mathbf1=\mathbf1$. Row $i$ is the probability of that outcome multiplied by one possible mixture of continuations. Induct on word length to see that these matrices reproduce the entire response table. No uniqueness of these microscopic coefficients is needed.

A request specifies a **prearranged randomized experiment** with a final signed answer. The oracle returns the mean from each named preparation within absolute error $\eta$. In a laboratory that is $n$ separate estimates per request. The protocol may choose the next request after seeing the previous estimates. Its experiments use at most $r$ interactions each. Here error is in the mean of a sign, twice the error in a yes probability. A query can mix signed product tests of several lengths by drawing a plan independently before the run. No hidden transition is read out.

## 2. A finite learning theorem

Let $a=|A|$ be the number of actions and $o=|O|$ the number of output symbols. Suppose the predictive rank, including the constant, is at most $r$. There is a procedure making at most

$$
r\,a\,2^{o-1}
$$

vector requests of the kind just described. A linear feasibility problem then returns a stochastic model on the named preparations. For every starting name, every adaptive program through depth $H\ge1$ and every transcript event, the absolute error is at most

$$
\boxed{\displaystyle
\min\left(1,\ 128^r\binom{H+r-1}{r}\eta\right).} \tag{1}
$$

The same guarantee holds for every given mixture of names. The theorem prices requests for probability estimates. It does not give cheap sampling, low latency or an efficient solver in the rank or output alphabet. The rank dependence is deliberately conservative. The factor in $H$ is sharp at fixed $r$ under the stated short-experiment restriction.

With exact data the procedure recovers the entire interactive behavior. If the true rank is unknown one may instead run up to a selected cap $r$. An observed small final pivot certifies (1) even for a system of higher rank. If the procedure needs more than the cap, that certificate is absent.

## 3. Selecting the experiments

Use the sup norm on columns of length $n$. For a sign pattern $\sigma$ let $B=\sum_o\sigma_o M_{a,o}$. It is a contraction and means prefixing an action and multiplying the final answer by the sign of the first outcome. We use one representative per opposite pair of sign patterns, since negation supplies the other.

Set $L_i=8^{i-1}$ and $\tau=32^r\eta$. When $\tau\ge1$ the bound is trivial and any model suffices. Otherwise start with the constant true column $f_1=\mathbf1$ and identical measured column $\hat f_1=s_1u_1=\mathbf1$. At step $j$ we have measured directions $\hat f_i=s_i u_i$, $i\le j$, spanning $S_j$. We have also specified physical tests with means $f_i/L_i$, with

$$
\|\hat f_i-f_i\|_\infty\le L_i\eta.
$$

The true columns need never be known. The description of each physical test is maintained by the procedure.

1. For the newest test, ask for $B f_j/L_j$ for every action and representative sign pattern. Multiply each answer by $L_j$ to obtain $v_{B,j}$, so $\|v_{B,j}-Bf_j\|\le L_j\eta$. Keep all earlier answers.
2. Let $s_{j+1}=\max_{i\le j,B}\operatorname{dist}(v_{B,i},S_j)$. If $s_{j+1}\le\tau$, stop. If it exceeds $\tau$ at step $r$, report that the cap did not certify the approximation.
3. Otherwise choose an attaining pair and a nearest $y=\sum_{l\le j}c_l\hat f_l$ to $v_{B,i}$ in $S_j$. Set $\hat f_{j+1}=v_{B,i}-y=s_{j+1}u_{j+1}$. Specify the next physical mean by $f_{j+1}=B f_i-\sum_{l\le j}c_l f_l$. Implement the divided column $f_{j+1}/L_{j+1}$ by drawing among the previous experiments and their prefixed or sign-reversed forms. Use a fair sign for any unspent weight.

A nearest element is found by minimizing a scalar residual subject to two linear inequalities per preparation. All actions inside a physical experiment are fixed before its run. Adaptivity is used *between requests*. At step $j$ the maximum length of the prefixed experiments is $j$.

### Why step 3 is physically implementable

As in the main proof, $\|u_i\|=\operatorname{dist}(u_i,S_{i-1})=1$. The only complication is that the measured prefixes include noise. At a constructed step $i$,

$$
\|v_{B,i}\|\le s_i+2 L_i\eta.
$$

Already queried candidates can only get closer to an enlarged space. Hence $s_{i+1}\le s_i+2L_i\eta$. For $l\le i\le r$ it follows that $\|v_{B,i}\|\le s_l+2\sum_{k=l}^i L_k\eta\le 2s_l$, using $s_l>\tau$ for retained directions and $s_1=1$. When $\eta=0$ this holds directly. For $l>i$ we instead have $\operatorname{dist}(v_{B,i},S_{l-1})\le s_l$ by the earlier pivot choice.

Applying the descending coefficient bound (3) of [Horizon.md](Horizon.md) to $y$, whose distances to earlier spaces are at most twice those of $v_{B,i}$, gives $|c_l|\le2^{j-l+2}$. Therefore

$$
L_i+\sum_{l\le j}|c_l|L_l
\le 8^{j-1}+\sum_{l=1}^j2^{j-l+2}8^{l-1}\le8^j.
$$

The normalized absolute weights fit in one probability distribution. The same inequality controls accumulated measurement error by $8^j\eta$. This proves the induction.

If a pivot larger than $\tau$ would be accepted at step $r$, apply the same construction once on paper. The $r+1$ true $f_l$ belong to a space of dimension at most $r$, while each measured $u_l$ is within $8^r\eta/\min_{i\le r+1}s_i$ of that space. A dependence with coefficient mass one on the approximants has norm at least $1/(2^{r+1}-1)$ on the $u_l$ by the descending coefficient bound. Thus $\min_i s_i\le (2^{r+1}-1)8^r\eta\le\tau$, a contradiction. In the noiseless case it contradicts linear independence directly.

## 4. Fitting any compatible evolution

Suppose the procedure stops at step $b\le r$. Solve for nonnegative matrices $\widetilde M_{a,o}$ with the required row sums and

$$
\left\|\sum_o \sigma_o\widetilde M_{a,o}\hat f_i-v_{B,i}\right\|_\infty\le2L_i\eta
\qquad (1\le i\le b).
$$

All entries except those of $\widetilde M$ are measured or computed. This is a linear feasibility problem, even separable by starting name and action. The true matrices satisfy the inequalities by the two error bounds and contraction. The fitted model may use any feasible solution. In particular it need not have rank $r$.

**Why can we make predictions from any solution?** Stack the true and fitted systems as two disjoint copies. Duplicate each measured direction, using precisely the same entries on each copy. The norm and distances within their span are unchanged. For $i\le j\le b$ the distance of the stacked $B u_i$ to this common $S_j$ is bounded by

$$
\frac{s_{j+1}+2L_i\eta}{s_i}\le\frac{2s_{j+1}}{s_i}\quad(j<b),\qquad
\frac{2\tau}{s_i}\quad(j=b).
$$

Here the prefix estimates are also duplicated. The last case uses the stopping condition. If $\tau=0$ the duplicated space is invariant, proving exact agreement.

For $\tau>0$ put $\tilde s_i=s_i$ through $b$ and $\tilde s_{b+1}=\tau$. Let $D_j^*(t)$ be the largest sup distance of any stacked signed decision at depth at most $t$ from $S_j$. The proof of (4) in [Horizon.md](Horizon.md) applies with $E_j=D_j^*/(2^j\tilde s_{j+1})$, now giving

$$
E_j(t+1)\le E_j(t)+2\sum_{l<j}E_l(t),\quad E_0=1.
$$

Dividing $E_j$ by $2^j$ reduces to the old upper recurrence. Thus

$$
D_b^*(H)\le4^b \tau\binom{H+b-1}b.
$$

Every column in $S_b$ agrees on the two copies of every starting name. The gap in signed means is at most twice this bound, so the probability gap is at most the bound itself. This gives (1). ∎

## 5. A missing transition really can cost a power of time

Let $r\ge2$ and $k=r-1$. Use the $k$-success chain of [Horizon.md](Horizon.md), with probability $p\le1/4$ of advancing at each stage, and a marker only on the final advance. Compare it with a second machine differing at the first stage alone. There it advances with probability $p$, falls silently into the inert state with probability $p$ and stays with probability $1-2p$. The first machine simply stays with probability $1-p$ on a nonadvance.

Both machines have rank $r$, with all $r$ states individually preparable. The only action is to advance time. From every other starting name the laws match. From the first, couple the machines until the extra silent failure. For them to give different outputs within $r$ steps requires that failure **followed by all $k$ successes**. The failure must occur first and the successes fill all remaining slots. Hence the short TV is $p^r$ and all signed means differ by at most $2p^r$. Midpoint reports are feasible in both worlds when $\eta=p^r$, even for adaptive selection of arbitrarily many such requests.

At $H\ge r$, consider any $r$ specified positions for one failure and the $k$ subsequent advances, with no progress in between. Couple with independent categorical draws of success, failure and neither, treating the failure in the first machine as a stay. Restrict all unspecified draws to neither. These disjoint events give a difference in marker probability at least

$$
\binom Hr p^r(1-2p)^{H-r}.
$$

The second machine can never emit a marker that the first would lack in this coupling. Any common prediction under the indistinguishable short reports misses one of the answers by at least half this gap. Taking $p$ small at fixed $H$ proves the exponent $r$ in (1) cannot be lowered uniformly. For a bound at any tolerance choose $p=\min\{\eta^{1/r},1/(4H)\}$, giving order $\min(1,H^r\eta)$ at fixed rank for $H\ge r$. At rank one use a single state with independent Bernoulli output of rate zero versus rate $p$. Seeing any one by $H$ gives the linear lower bound.

This is the difference between knowing the update rule and having to infer it. A transition can change without affecting any simple readout directly. Its influence may need every remaining stage before it becomes visible.

## 6. What if the samples are actual runs?

For $Q=r a2^{o-1}$ requests, use fresh independent signs in $[-1,1]$ from each reset position. At least $\lceil 2\log(2nQ/\beta)/\eta^2\rceil$ repetitions per position per request suffice by Hoeffding's inequality and a union bound, for total failure probability at most $\beta$. Condition on the complete past before each request, so the chosen experiment is fixed for its new samples. The requirement is demanding when $\eta$ must be small. Nothing here claims sample optimality.

The observer must be allowed to reset to the named preparations and reuse their names consistently. The theorem cannot infer the response of an unreachable state. [Discovery.md](Discovery.md) quantifies precisely how the loss of reset positions can change the cost in a different, deterministic family.
