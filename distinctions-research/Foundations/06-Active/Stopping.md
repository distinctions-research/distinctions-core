# When should an observer keep looking?

*Feedback, time and the price of a rare distinction*

## 1. A clue with zero information about the answer

Compare two machines. Each tick has a 1% chance of a cue, independently of the past, in either machine. In one machine the second cue is replaced by a special marker. In the other every cue is ordinary. After the marker the first machine goes on giving ordinary cues.

At the first tick, the output is statistically independent of which machine is present. Suppose we can afford a second look in only 1% of experiments.

| Rule for taking the second look | Chance of seeing the special marker in the first machine | Mean ticks |
|---|---:|---:|
| Decide independently at random | 0.000001 | 1.01 |
| Continue exactly when the first tick produces a cue | 0.0001 | 1.01 |

The second machine never emits a marker. Total variation between the two observed laws is exactly the marker probability, by coupling the underlying cue sequences. Both rules have **the same distribution of experiment lengths under both hypotheses**. Even knowing that distribution does not tell us which distinctions survive. The advantage grows like $1/p$ if the common cue probability is $p$.

The first cue does carry information about the state of the experiment. That is a different quantity from information about the answer. Assessing the clue only by its instantaneous separation of the two worlds gives it value zero.

## 2. The sharp law under an average budget

Use the causal response model in [Horizon.md](Horizon.md). All allowed starting rows and their possible conditional continuations span a space of dimension at most $r$, counting the constant. Let $r\ge2$, $k=r-1$. For a pair of starts $p,q$ assume the largest distance on a fixed program of $k$ interactions is at most $\delta\in[0,1]$. An observer may choose actions and stop according to the transcript, including stopping at zero. It may use independent randomization. Charge one unit per interaction. Require expected duration at most $m$ under **each** of the two starts. The observer sees the complete stopped record. All suprema below include the choice of system and starts under these restrictions.

**Theorem 2.** The largest attainable total variation is of order

$$
\boxed{\displaystyle \Theta_r\!\left(\min(1,m\,\delta^{1/(r-1)})\right).}
$$

Constants may depend on $r$ only. More precisely, for any particular stopped experiment of expected duration at most $m$ and hard cap $H\ge1$,

$$
\operatorname{TV}_{\rm stopped}\le C_r\,m\,\delta\, H^{r-2}. \tag{1}
$$

Simply truncating and using the deterministic horizon estimate would lose a power. We will track the total probability still being investigated at each time. The proof uses a forward argument on signed differences of rows. The main horizon proof works backward on tests.

### Immediate interpretations

At rank two the average duration is enough to give a linear bound in $\delta$. At rank three the worst-case exponent under an average budget is one half. At rank five it is one quarter. These exponents concern **uniform guarantees over systems**. A particular well-conditioned system may have a much better bound.

Optimizing an independent deadline distribution subject only to a mean bound can also attain this worst-case order, by running a long test occasionally. This does not contradict Section 1, where the full distribution of durations is fixed. See also the moment criterion in [Extensions.md](Extensions.md) for a particular independent deadline distribution held fixed as $\delta$ varies.

## 3. Proof of the upper bound

### The forward space and two scales

Write $V$ for the real span of the predictive rows. Let $M(z)=z(\varnothing)$ and $(T_{a,o}z)(w)=z(ao\,w)$. Give $V$ the norm with unit ball equal to the closed symmetric convex hull of all normalized rows in $\mathcal P$. This is a norm since the rows span and are bounded in any choice of independent evaluation coordinates. Each normalized row has norm one, $\|M\|_*=1$, and

$$
\sum_o\|T_{a,o}z\|\le\|z\|.
$$

Indeed each branch of a normalized row is its probability times another such row, with zero for an impossible branch. Extend by the triangle inequality and closure. The same contraction holds for each $A=\sum_o\sigma_o T_{a,o}$ with arbitrary signs. Add one mathematical operation, resetting to $p$ by $z\mapsto M(z)p$ with deterministic output. This will pad completed paths. A fixed signed word containing a reset tests a prefix followed by a scalar of magnitude at most one independent of the start. Hence adjoining it does not increase the short signed-product gap beyond $2\delta$.

Define

$$
\omega=\sup_{u,v\in\mathcal P}\max_a\operatorname{TV}(u(a,\cdot),v(a,\cdot)).
$$

This measures the strongest single-step distinction anywhere in the system. It can greatly exceed the short gap of the two specified starts. The reset contributes zero.

For now take a deterministic rule stopped by $H$. Write $m_p=\mathbb E_p T$ for its actual mean under $p$. The following proof uses only $m_p$ for the cap bound. Couple the rule started at any other row to the rule started at $p$. While the records agree, the next actions agree. Couple the two next observations to disagree with probability at most $\omega$. Stop the coupling on the first discrepancy. The probability of any discrepancy through stopping is at most $m_p\omega$, by summing over steps reached under $p$. Thus every row's stopped-record law and each of its truncated laws are within $m_p\omega$ of the reference law. This also bounds the difference of survival probabilities.

### A basis selected from the starting difference

Let $x=p-q\ne0$. Start at $u_1=x/s_1$ where $s_1=\|x\|$. Form $S_j=\operatorname{span}(u_1,\ldots,u_j)$ with $S_0=0$. Use the greedy construction from [Horizon.md](Horizon.md), now in $V$ with forward operators $A$. Specifically choose

$$
s_{j+1}=\max_{i\le j,A} s_i\operatorname{dist}(Au_i,S_j),
$$

take a nearest $y\in S_j$ for a maximizing $Au_i$, and put $u_{j+1}=s_i(Au_i-y)/s_{j+1}$ if the scale is positive. Stop at dimension $b\le r$ when invariant. This invariant space contains every branch of $x$, by differencing sign choices. The contraction proof in Section 3.1 of the main chapter gives three facts verbatim.

- The scales decrease weakly, and $\operatorname{dist}(u_i,S_{i-1})=\|u_i\|=1$.
- The $i$th coefficient of $z\in S_j$ is at most $2^{j-i}\operatorname{dist}(z,S_{i-1})$ in magnitude.
- Each $s_i u_i$ is a linear combination of signed words applied to $x$ with lengths at most $i-1$ and coefficient mass at most $5^{i-1}$.

Evaluating those words by $M$ yields

$$
M(u_1)=0,\qquad |M(u_i)|\le C_r\delta/s_i,\qquad
|M(Au_i)|\le C_r\delta/s_i\quad(i\le r-1). \tag{2}
$$

The middle estimate holds through $i=b$, the last needs one spare interaction.

### The amount still in play

Pad paths stopped before $H$ by applying the reset on the **next** step and at each remaining step. Keep the earlier transcript, so this changes no stopped-record distance. At each node $h$ of depth $t$ let $x_h$ be the unnormalized signed row propagated down that path. Put

$$
Z_j(t)=\sum_{|h|=t}\operatorname{dist}(x_h,S_j).
$$

In particular $Z_0(t)$ is the sum of branch norms. We claim for $t\ge1$

$$
Z_0(t)\le C s_1\big(\Pr_p(T\ge t)+m_p\omega\big). \tag{3}
$$

To see the factor $s_1$, write $x/s_1$ as half the difference of two mixtures of normalized rows, allowing limits. This follows from $M(x)=0$ and the symmetric convex hull defining the norm. Positive and negative masses agree and each is at most half, so fill any missing common mass equally. For paths that have taken $t$ real actions the sum of norms is bounded by the average of the two survival probabilities. Each is at most $\Pr_p(T\ge t)+m_p\omega$. On paths stopped strictly earlier the reset makes the norm exactly the absolute stopped probability difference, with the factor one half. The sum there is at most $2m_p\omega$ by the coupling estimate and the triangle inequality. These estimates pass to limits because the horizon is finite. This proves (3).

If $m_p=0$ the deterministic rule stops before any action for all starts. Otherwise $m_p\ge1$ and $Z_0(0)=s_1$. Summation and Markov's inequality give

$$
\sum_{t=0}^{H-1} Z_0(t)/s_1\le C m_p(1+\omega H),
\quad
Z_0(H)/s_1\le C m_p(1/H+\omega). \tag{4}
$$

### Propagation inside the flag of subspaces

For $j<b$ and $i\le j$,

$$
\sum_o\operatorname{dist}(T_{a,o}u_i,S_j)\le r\,s_{j+1}/s_i. \tag{5}
$$

In the quotient $V/S_j$ all signed sums of the indicated branches have norm at most $s_{j+1}/s_i$. In a $d$-dimensional normed space, if all signed sums of a finite list have norm at most $c$, the sum of their norms is at most $dc$. For a proof, choose a maximum-volume basis of the unit ball. Each coordinate on that ball has magnitude at most one by column replacement. Sum the absolute values in each coordinate by choosing signs for that coordinate, then sum over the $d$ coordinates. Here $d\le r$.

At a node approximate $x_h$ by a nearest vector in $S_j$. The propagated residuals cost at most the old distance by contraction. Coefficient $i$ of that nearest vector costs at most $2^{j-i+1}\operatorname{dist}(x_h,S_{i-1})$ by the second greedy fact. Applying (5) gives

$$
Z_j(t+1)\le Z_j(t)+C_r s_{j+1}\sum_{i=1}^j Z_{i-1}(t)/s_i.
$$

Since $Z_j(0)=0$ for $j\ge1$, (4) and induction now imply for $1\le j<b$ and $t\le H$

$$
Z_j(t)\le C_r s_{j+1}H^{j-1}m_p(1+\omega H). \tag{6}
$$

Indeed the first summation uses (4), and each additional summation costs at most a factor $H$.

### Why the last power disappears

The stopped distance is $\tfrac12\sum_{|h|=H}|M(x_h)|$. By (2) and the coefficient bounds, the contribution of direction $i\ge2$ is at most $C_r\delta Z_{i-1}(H)/s_i$. The first direction contributes zero. By (6), if $\omega H\le1$ or $b<r$, all contributions are bounded in sum by the right side of (1) with $m_p$. When $b=r$ and $\omega H>1$ the same argument covers all but the last direction.

In that remaining case the basis spans **all** of $V$. Then

$$
s_{r-1}\omega\le C_r\delta. \tag{7}
$$

Indeed $M$ and $M A$ are both bounded on the first $r-1$ basis vectors by $C_r\delta/s_{r-1}$. If this last quantity exceeds a suitable positive rank-dependent constant, (7) is immediate from $\omega\le1$. Otherwise $\|M\|_*=1$ and the bounded coordinate expansion force $|M(u_r)|$ bounded away from zero in terms of $r$. Subtract $[M(Au_r)/M(u_r)]M$ from $MA$. This multiple is bounded in terms of $r$, and the difference vanishes on $u_r$. On all earlier vectors it is bounded by $C_r\delta/s_{r-1}$. Therefore its dual norm has the same bound up to a rank-dependent constant. On a difference of normalized rows the subtracted term is zero. Maximizing over signs and actions gives (7).

Now use $|M(u_r)|\le1$ directly. The last contribution is at most $C_r Z_{r-1}(H)\le C_r Z_{r-2}(H)$. By (6), or (4) when $r=2$, this is at most $C_r s_{r-1}H^{r-3}m_p(1+\omega H)$. Use $\omega H>1$ and (7) to obtain (1).

Independent random choices are handled by conditioning on their seed and averaging the bound linear in $m_p$. If a seed is hidden, forgetting it only reduces variation. For an uncapped policy truncate at $H$. The tail of each preparation costs at most $m/H$ by Markov's inequality, and keeping a final flag for truncation distinguishes it from voluntary stopping. Set $H=\lceil\delta^{-1/(r-1)}\rceil$ for $\delta>0$. For zero take $H\to\infty$. This proves the upper bound. ∎

## 4. Matching examples

Put $p_0=\delta^{1/k}>0$. Use a chain that counts $k$ successes, then becomes inert. Successes arrive as independent Bernoulli trials of probability $p_0$. Every ordinary success emits a cue, even in the inert state. The transition into the inert state emits a special marker in place of the cue. Compare starting with $k$ successes still required against starting inert. This has $k+1=r$ states and rank at most $r$. The short gap is exactly $p_0^k=\delta$.

For a particularly simple match, choose $H_0=k\lceil1/p_0\rceil$. With probability $\min(1,m/H_0)$ run for $H_0$ steps, otherwise stop immediately. The probability of a success in each of $k$ equal blocks is at least $(1-e^{-1})^k$. This proves the required lower bound, since $H_0\le 2k/p_0$. It works even with an independent time allocation.

A genuinely responsive policy also attains this order. For $k\ge2$ take $L=\max(1,\lfloor m/2\rfloor)$ and wait at most $L$ steps for the first cue. On seeing it, continue for $(k-1)\lceil1/p_0\rceil$ more trials. Under either hypothesis the expected time is at most $L(1+2(k-1))$. Run this policy with probability $\min(1,m/[L(1+2(k-1))])$, stopping at zero otherwise. The first cue arrives with probability at least $1-e^{-Lp_0}$. Conditional on its arrival, $k-1$ independent blocks give the remaining successes with probability at least $(1-e^{-1})^{k-1}$. The resulting TV has the required order. In these examples the marker event gives the full TV by coupling all underlying trials. ∎
