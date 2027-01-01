# What does feedback buy an observer?

Imagine a machine that flashes a random cue and waits for a button press. If we press the indicated button, another cue appears. If we ever make a mistake, the machine silently stops listening. At the end it answers a question, provided we kept its attention.

An observer who can react to the cues can keep the conversation going. Someone who has to commit to a sequence of buttons in advance can get lucky. Given enough repetitions, even that observer can reconstruct what the responsive observer would see. The difference is how accurately they must measure a rare event.

This chapter makes that intuition exact, then turns it around. Given a desired answer and a set of available actions, what experiment should we run? How do we know whether anything could work better?

## 1. The information available

Take a finite action alphabet $A$, finite output alphabet $O$, and a horizon of $H\ge1$ rounds. We record every output. At each step we choose an action before observing its output. Our action can change the system. We can restart an experiment from the same initial distribution. A fixed experiment chooses the entire action sequence before starting. An adaptive experiment can choose the next action using earlier outputs.

For an initial preparation $i$ and word $w=(a_1,o_1)\cdots(a_h,o_h)$, write $p_i(w)$ for the probability of that output sequence when we impose those actions. Assume a causal probability law. For every history $w$ and next action $a$,

$$
p_i(\varnothing)=1,\qquad p_i(w)\ge0,\qquad
\sum_{o\in O}p_i(w(a,o))=p_i(w).
$$

These are joint probabilities, so the formulas also make sense on impossible histories. The same action at the same history has the same consequences whether we chose it beforehand or just now. A policy acts only through its recorded actions.

We use row vectors for initial distributions $\mu$ and columns $v_w=(p_i(w))_i$ for word probabilities. A population has predictive row $p_\mu(w)=\mu v_w$. A familiar realization uses nonnegative matrices $M_{a,o}$ with $\sum_o M_{a,o}\mathbf1=\mathbf1$. Entry $(i,j)$ is the chance of producing $o$ and moving to $j$ from $i$ under $a$. Then $v_w=M_{a_1,o_1}\cdots M_{a_h,o_h}\mathbf1$. This includes the disturbance caused by the measurement.

For two initial populations define

$$
F_H(\mu,\nu)=\max_{a_{1:H}}\operatorname{TV}(P_\mu^{a_{1:H}},P_\nu^{a_{1:H}}),
\qquad
D_H(\mu,\nu)=\max_{\pi}\operatorname{TV}(P_\mu^\pi,P_\nu^\pi).
$$

Here $P$ is the full transcript law and $\pi$ ranges over deterministic adaptive policies. Total variation is the largest probability gap over all events, equivalently half the sum of absolute probability differences. Randomizing policies with a shared law under the two hypotheses cannot beat the best deterministic policy, even when the observer keeps the random seed.

## 2. Same exact distinctions, very different precision

**Theorem.** With $b=\min(|A|,|O|)$,

$$
F_H\le D_H\le\min(1,b^{H-1}F_H).
$$

*Proof.* Fixed plans are available to adaptive observers. For the other direction, fix a deterministic policy and a transcript event. Group its accepted histories by the action word actually used. For each action word $s$, impose $s$ in advance and accept exactly the output strings in that group. Causality gives each such history its original probability. Summing the fixed experiments' event probabilities therefore gives the adaptive event probability.

Each group contributes at most $F_H$ to the absolute difference. The first action is fixed and the last output cannot affect any action, so there are at most $|A|^{H-1}$ action words and at most $|O|^{H-1}$ output prefixes that select them. This proves the claim. ∎

The proof gives a decoder. If each relevant fixed event probability is known to absolute error $\eta$, the sum incurs at most $b^{H-1}\eta$ error. For a binary event the constant estimate $1/2$ is also available.

**Sharpness.** Let $b\ge2$. The hidden bit is one with unknown probability $\theta$. During the first $H-1$ rounds output independent uniform cues from $b$ symbols. Ignore the first action. Each later action must match the preceding cue. Emit the hidden bit in the final round if all matches succeeded, and otherwise emit zero. Continue generating the same random cues after a mistake. We may encode the two possible final answers using two cue symbols.

For fixed actions, exactly one of the $B=b^{H-1}$ cue strings permits a genuine answer. On every other string the two initial distributions give identical laws. Following the cues succeeds surely. Consequently

$$
F_H(\theta,\theta')=\frac{|\theta-\theta'|}{B},
\qquad
D_H(\theta,\theta')=|\theta-\theta'|.
$$

The maximum downstream distance at fixed distance at most $t$ is exactly $\min(1,Bt)$ on this family. In particular the smallest possible worst-case error in recovering $\theta$ from *all* fixed event probabilities with coordinate errors bounded by $\eta$ is

$$
\min(1/2,B\eta).
$$

For the upper bound scale the probability of a final one by $B$ or answer $1/2$. For the lower bound choose two bit rates separated by $\min(1,2B\eta)$. Every fixed event probability differs by at most $2\eta$, so the midpoint of their tables is a valid answer under both. Feedback reduces the optimal error to $\min(1/2,\eta)$ under the same measurement convention.

The exact equivalence depends on access to the joint histories of every fixed plan. Even without actions, sequences of two fair bits that always agree or always disagree have identical one-step marginals and disjoint joint laws. Data from an uncontrolled policy can also omit whole histories. The theorem does not authorize causal conclusions from missing experiments.

## 3. The optimal experiment for one target

Suppose the initial population is an unknown mixture of $n$ specified preparations. Let $u$ be a known real column on those preparations. We want $\mu u$. An allowed measurement reports the probability of a binary event under an adaptive experiment of depth $H$, within deterministic absolute error $\eta$. There is no independence or cancellation assumption on the errors.

Write $E_H$ for the columns of all deterministic policy and event pairs. A column $f$ gives the acceptance probability for every initial preparation. Drawing a random such pair before an experiment realizes any $f\in\operatorname{conv}E_H$. The convex hull allows randomization in both actions and acceptance.

**Theorem.** The minimax absolute error, even allowing arbitrarily many such probability reports and nonlinear processing, is

$$
\begin{aligned}
R_H(u,\eta)
&=\min_{g\ge0,\,c\in\mathbb R,\, f\in\operatorname{conv}E_H}
   \big(\|u-c\mathbf1-g f\|_\infty+\eta g\big)\\
&=\frac12\max_{\mu,\nu\in\Delta_n,\ D_H(\mu,\nu)\le2\eta}
   |(\mu-\nu)u|.
\end{aligned}
$$

Thus one carefully randomized binary experiment's **acceptance rate** suffices, followed by a shift and rescaling. Estimating that rate can require many runs. The gain $g$ gives the exact noise penalty for that decoder.

*Proof.* Form the finite matrix $V$ of all columns in $E_H$. The scalar recovery linear program minimizes

$$
\|u-c\mathbf1-Va\|_\infty +\eta\|a\|_1 .
$$

Its dual maximizes $zu$ over signed rows $z$ with $\|z\|_1\le1$, $z\mathbf1=0$ and $\|zV\|_\infty\le\eta$. Indeed dualizing the sup norm imposes the first constraint, minimizing over the intercept the second, and minimizing over $a$ the third. Strong duality holds for these finite feasible programs. Every such row is $(\mu-\nu)/2$, by completing the positive and negative parts of $2z$ with the same missing probability mass. The last constraint then becomes $D_H\le2\eta$.

For each negative coefficient replace its event by its complement and move the constant into $c$. The total positive coefficient mass becomes $g=\|a\|_1$. Normalizing gives the required randomization when $g>0$. At $g=0$ use the constant decoder. The triangle inequality proves the upper bound. For the matching lower bound the midpoint of the witnessing populations' predictions gives consistent responses to every requested probability, including randomized ones. No subsequent choice of requests can disambiguate these answers. ∎

## 4. Constructing the decoder without enumerating policies

Use one weight $m_w$ per possible history, initially $m_\varnothing=g$. At a nonterminal history introduce nonnegative allocations $s_{w,a}$ satisfying

$$
\sum_a s_{w,a}=m_w,\qquad m_{w(a,o)}=s_{w,a}\quad\text{for every }o .
$$

At depth $H$ choose $0\le x_w\le m_w$. In the first optimization above replace $g f$ by $\sum_{|w|=H}x_w v_w$. The result is a linear program after bounding the residual by one additional variable.

The allocation splits over actions and is **copied** to every possible output. The physical probabilities of those outputs are already in $v_w$. Multiplying them into the weights again would count them twice. Recover action probabilities as $s_{w,a}/m_w$ and terminal acceptance probabilities as $x_w/m_w$ where denominators are positive. Choices at zero weights are immaterial. Conversely a randomized policy with private memory can be represented by drawing all its random choices in advance and summing the weights of its deterministic plans consistent with each history. This proves both directions. The program uses one tree of histories and can still be exponential in depth.

## 5. When do new exact distinctions run out?

In the matrix realization, define $W_h$ as the span of all $v_w$ for words of length at most $h$, and $r=\dim\bigcup_h W_h$. Then $W_0=\operatorname{span}\{\mathbf1\}$ and

$$
W_{h+1}=W_h+\sum_{a,o}M_{a,o}W_h.
$$

The first equality $W_{h+1}=W_h$ makes the space invariant forever. Hence equality of fixed transcript laws through depth $r-1$ implies equality for every adaptive experiment at every finite depth, by annihilating the word columns. The bound is sharp. With $r\ge2$ states in a deterministic chain, advance one position per step, emit a one only upon entering the last state, and emit zero forever thereafter. The first and last starting states first disagree at step $r-1$. The columns for the timing of that unique one, together with the constant column, have rank $r$.

Here the rank includes all internal states used as possible starts. If only an initial subset is named, one must include the continuation rows generated after histories when computing the predictive rank. Exact stabilization does not set a universal noise threshold. The cue example shows why precision deserves its own calculation.
