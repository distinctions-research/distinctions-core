# When an optimal abstraction cannot produce the next optimal abstraction

Imagine a row of drawers. Exactly one contains a useful answer. The others hold fair coin flips. A clue tells you which drawer to open and whether to reverse the answer. You must compress the clue before opening a drawer.

How much of the clue is worth keeping? Suppose you already kept exactly the right amount for a particular level of reliability. Can you build an equally efficient, slightly less reliable abstraction by compressing that summary again?

**Sometimes even an arbitrarily small step down in reliability is impossible at the optimum.** A much larger step can work perfectly. We can solve for the boundary, calculate the price of crossing it and take a limit over many successive compressions.

The restriction is efficiency. You can always forget information or inject noise. The difficulty is reaching the lowest possible information cost at both stages.

## 1. What survives a single handoff?

Take $N\ge2$ drawers. The clue is $X=(J,R)$ with $J$ uniform on the drawers and $R$ an independent fair bit. There are two possible worlds $b=0,1$. Drawer $J$ contains $b\oplus R$, where $\oplus$ means addition modulo two. Every other drawer contains an independent fair bit. These values can all be fixed when the specimen is prepared. Nothing needs to move when we look.

An encoder sees the clue, without knowing $b$, and sends a possibly randomized summary $Y$. The next observer receives only $Y$, chooses one drawer and sees its bit. There is no side channel carrying the original clue or encoder randomness. We allow arbitrary finite summary alphabets. We measure performance by the maximum total variation distance $d$ between the resulting transcripts in the two worlds. With equal prior odds, the best success probability is $(1+d)/2$.

For a given message $y$ and chosen drawer $j$, the difference in joint probabilities of seeing $y$ and a zero in that drawer is

$$
\Pr(Y=y,J=j,R=0)-\Pr(Y=y,J=j,R=1).
$$

The difference for a one has the opposite sign. Thus the best performance is

$$
d(Y)=\sum_y\max_j
\left|\Pr(Y=y,J=j,R=0)-\Pr(Y=y,J=j,R=1)\right|.
$$

Equivalently, decode $y$ into a proposed drawer and reversal bit $z=(\hat j,\hat r)$. Define a score $s(x,z)$ equal to $+1$ for the correct pair, $-1$ for the correct drawer with the wrong reversal, and zero for a different drawer. Then $d(Y)=\max_{z(\cdot)}\mathbb E\,s(X,z(Y))$. This follows by choosing the drawer that maximizes the absolute difference and choosing the sign that makes it positive.

The clue is itself independent of the world. Its entire value comes from the interaction it makes possible.

**A fixed memory budget.** With $B\ge1$ whole bits of memory, the best $d$ is $\min(1,2^{B-1}/N)$. For each message the chosen positive term is at most the probability of one particular clue, $1/(2N)$. Add over at most $2^B$ messages. To attain the bound encode both reversal values for each of up to $2^{B-1}$ selected drawers. Send any remaining clues to a code for a selected drawer, where they contribute zero. With no bits the two signs cancel exactly.

We next measure cost by mutual information $I(X;Y)$ in bits. This measures retained information about the original clue. It can differ from the storage size of $Y$, the information $I(Y_{\rm previous};Y)$ needed to describe the next step, and the physical work to realize the experiment.

## 2. The cheapest summary at a given reliability

For each $\lambda\ge0$ let

$$
M(\lambda)=\frac{N-1+\cosh\lambda}{N},
\qquad
K_\lambda(x,z)=\frac{\exp(\lambda s(x,z))}{2N M(\lambda)}.
$$

This symmetric matrix has row and column sums one. Its entries are the probabilities of a noisy clue channel. Larger $\lambda$ favors the correct pair more strongly.

**Single-stage theorem.** For $0\le d\le1$, the least $I(X;Y)$ with $d(Y)\ge d$ is

$$
R(d)=\frac1{\ln2}\sup_{\lambda\ge0}
\big\{\lambda d-\ln M(\lambda)\big\}.
$$

For $0<d<1$ choose the unique $\lambda$ satisfying

$$
d=\frac{\sinh\lambda}{N-1+\cosh\lambda}.
$$

*Proof.* Fix an optimal decoded pair $z(y)$ for each output. Relative entropy in natural units of the posterior $P_{X|y}$ against the column $K_\lambda(\cdot,z(y))$ is nonnegative. Expanding and averaging gives

$$
I(X;Y)\ln2\ \ge\ \lambda\,\mathbb E s(X,z(Y))-\ln M(\lambda).
$$

Equality holds for the channel $K_\lambda$ itself by symmetry and the uniform prior. Its own output is the best decoded pair. The mean score has the displayed form, increasing continuously from zero to one in the limit. At the endpoints an independent summary costs zero, and perfect distinction requires the entire pair at cost $\log_2(2N)$. ∎

### The two quantities that govern composition

Write $t=\tanh(\lambda/2)$ and introduce $c$ by

$$
d=\frac{2t}{N+(2-N)t^2},\qquad c=dt,\qquad
t(d)=\frac{Nd}{1+\sqrt{1+N(N-2)d^2}}.
$$

Let $K(c,d)$ be the following general symmetric channel whenever all its entries are nonnegative. In each row it assigns

| Output relative to input | Probability per output | Count |
|---|---:|---:|
| Same drawer, same reversal | $p_+=[1+(N-1)c+Nd]/(2N)$ | 1 |
| Same drawer, opposite reversal | $p_-=[1+(N-1)c-Nd]/(2N)$ | 1 |
| Different drawer | $p_o=(1-c)/(2N)$ | $2(N-1)$ |

The optimal $K_\lambda$ is exactly $K(c_G(d),d)$ with $c_G(d)=d\,t(d)$. A direct reading of the rows explains what $c$ records. The chance of guessing the correct drawer regardless of reversal is $[1+(N-1)c]/N$, while the signed advantage from guessing the pair is $d$.

The matrix acts as the identity on constant functions. It multiplies zero-sum functions of the drawer alone by $c$, and functions that change sign between the two reversals of each drawer by $d$. The three spaces together have dimensions $1,N-1,N$. Consequently

$$
K(c_1,d_1)K(c_2,d_2)=K(c_1c_2,d_1d_2).
$$

If $c,d>0$ this matrix is invertible. At a single-stage optimum with $0<d<1$, equality of the entropy bound forces the posterior for every message of positive probability to be the specified column of $K_\lambda$ at its decoded pair $Z$. Hence $X$ and $Y$ are conditionally independent given $Z$. Since the uniform prior equals $K_\lambda$ times the law of $Z$, invertibility forces $Z$ uniform. This proves that *every* optimum can be replaced by the same channel for any later task about $X$. Extra message symbols cannot conceal further useful information.

## 3. Exactly when can two optima be nested?

Require $X\to Y_h\to Y_l$ to be a Markov chain, with $0<d_l<d_h<1$ and each summary achieving the minimum cost for its respective reliability. Put $t_h=t(d_h)$ and $t_l=t(d_l)$.

**Nesting theorem.** Such a chain exists precisely when

$$
\boxed{\displaystyle
\frac{t_l}{t_h}\le\frac1{N-1-(N-2)t_h^2}.}
$$

*Proof.* By the sufficiency just proved, the two decoded pairs must be linked by a stochastic postprocessing matrix $G$. Indeed the high decoded pair suffices for $X$ even when we retain the original high message. Denote the two optimal matrices by $K_h,K_l$. The equation $K_hG=K_l$ has the unique solution

$$
G=K\left(\frac{c_G(d_l)}{c_G(d_h)},\,\frac{d_l}{d_h}\right).
$$

Its only potentially negative entry type is $p_-$. Write $u=t_l/t_h$ and $D_l=N+(2-N)t_l^2$. Substitution gives

$$
p_-=\frac{(1-u)\{1-[N-1-(N-2)t_h^2]u\}}{2D_l}.
$$

This gives the criterion since $u<1$. If the entries are nonnegative, the matrix itself implements the required postprocessing. ∎

For two drawers every pair of levels nests. For three or more, a nonperfect optimal high summary excludes a whole interval just below itself. Exact equality of the two levels is always possible by doing nothing.

**A concrete failure.** Take four drawers and $t_h=1/2$, giving $d_h=2/7$. Choose $t_l=2/5$, giving $d_l=5/23$. The sole candidate transition requires a probability of $-5/184$. A larger drop to $t_l\le1/5$, or $d_l\le5/49$, is possible.

## 4. What does the obstruction cost?

Keep a high summary equivalent to $K(c_h,d_h)$ with $0<d_h\le1$ and $c_G(d_h)\le c_h\le1$. For a downstream target $0<d\le d_h$, define

$$
c_*=\max\left\{c_G(d),\
c_h\frac{N d/d_h-1}{N-1}\right\}.
$$

Write $J(c,d)$ for the information of $K(c,d)$ under uniform input, in bits,

$$
J(c,d)=p_+\log_2(2N p_+)+p_-\log_2(2N p_-)
+2(N-1)p_o\log_2(2N p_o),
$$

with $0\log 0=0$.

**Cost theorem.** The least retained information about the original clue achievable by postprocessing that high summary while attaining reliability at least $d$ is exactly $J(c_*,d)$. The excess over the direct optimum is the relative entropy in bits between a row of $K(c_*,d)$ and the corresponding row of $K(c_G(d),d)$, for $d<1$.

*Proof.* Decode any candidate summary to its optimal pair. Data processing can only reduce information. At score above $d$, mix that decoder with an independent uniform guess to obtain score exactly $d$. Average the resulting transition over simultaneous permutations of the drawers and independent swaps of reversal labels within each drawer, applied consistently to input and output. This preserves the score and feasibility since the high channel commutes with every such permutation. Convexity of mutual information in the channel for fixed input ensures that averaging cannot increase cost.

The averaged channel has exactly three entry types, hence the form $K(c,d)$. For it to be achievable the required transition $K(c/c_h,d/d_h)$ must have nonnegative entries, equivalent to

$$
c_h\frac{Nd/d_h-1}{N-1}\le c\le c_h.
$$

At fixed $d$, $J(c,d)$ is strictly convex in $c$ and its unrestricted minimum occurs at $c_G(d)$ by Section 2. The upper endpoint is at least that large. Thus the constrained minimum is at $c_*$. It is attained by the displayed transition, with the output itself an optimal decoder. The excess formula follows by expanding relative entropy against the optimal Gibbs row, whose log probability is affine in the score. The two rows have the same expected score. ∎

The penalty can be small. In the four-drawer example the cost grows from approximately 0.134493 to 0.134814 bits. With sixteen drawers and $d_h=0.44$, $d=0.21$, the cost grows from 0.377385 to 0.384523 bits. The qualitative obstruction and the numerical size of its consequences should be assessed separately.

## 5. A continuum of successive abstractions

Start from the full clue $c_0=d_0=1$. Choose a decreasing sequence of strictly positive target reliabilities. At each stage minimize information about the original clue among all summaries available from the previous stage. This is a **stagewise** criterion. A planner allowed to sacrifice an early optimum for later benefit poses a different problem.

The cost theorem gives the recursion

$$
c_i=\max\left\{c_G(d_i),\
c_{i-1}\frac{N d_i/d_{i-1}-1}{N-1}\right\}.
$$

For clarity, this recursion applies even if there are multiple optimal encodings. At any positive target an optimum has exactly the requested reliability, since otherwise mixing with a uniform guess strictly reduces its positive information cost. Its decoded pair is sufficient by equality in data processing. Equality in the symmetry averaging step forces the posterior of $X$ at each decoded label of positive probability to equal the corresponding column of the averaged channel. To see this, introduce the independent random permutation used in averaging. The drop in mutual information equals the conditional mutual information between $X$ and that permutation given the output label. A zero drop makes their conditional laws independent. Take the identity permutation to recover the original posterior. Invertibility then forces the decoded output uniform, just as in Section 2. The next stage therefore starts with precisely the channel claimed by the recursion.

**Dense limit.** Fix the final reliability $0<d<1$ and let the largest decrement in $\log d_i$ tend to zero. The final parameter and information converge to

$$
\boxed{\displaystyle c_{\rm dense}=d^{N/(N-1)},\qquad
I_{\rm dense}=J(d^{N/(N-1)},d).}
$$

*Proof.* Write $p=N/(N-1)$. The stage multiplier $L(r)=1+p(r-1)$ is the tangent to $r^p$ at one, so $L(r)\le r^p$. Also $c_G(d)\le d^p$, since $c_G(1)=1$ and

$$
\frac{d\log c_G(d)}{d\log d}
=\frac{2N}{N+(N-2)t(d)^2}\ge p.
$$

Consequently $c_i\le d_i^p$ by induction. For a sufficiently fine partition all $L(d_i/d_{i-1})$ are positive. Their product is a lower bound on the final $c_i$. Writing $r_i=d_i/d_{i-1}$, the expansion $\log L(r_i)=p\log r_i+O((\log r_i)^2)$ shows the product tends to $d^p$, since the sum of squared log increments is bounded by their largest magnitude times $|\log d|$. Continuity gives the cost limit. ∎

For $N>2$ the derivative inequality is strict in the interior. Even infinitely gentle successive steps retain more information at a fixed final reliability than one direct optimal abstraction. The extra information concerns which drawer is likely to be correct, beyond what was needed to preserve the signed ability to use it.

## Mathematical context and scope

The score defines an ordinary distortion $1-s$ taking values $0,1,2$. The general question of whether optimal levels admit a Markov chain is classical. Equitz and Cover, *Successive Refinement of Information* (1991) give the criterion and a different finite counterexample in Section IV. Their source is ternary with absolute-error distortion. Here the paired source comes from a particular active observer, with a direct derivation of its threshold, constrained information and stagewise limit. No priority claim is assumed.

The results concern a single final drawer choice and a summary without side information. A protocol retaining direct access to the original clue, allowing several drawer queries, or optimizing a different information budget needs a fresh analysis. The observer's accessible interactions enter the definition of the distortion itself.
