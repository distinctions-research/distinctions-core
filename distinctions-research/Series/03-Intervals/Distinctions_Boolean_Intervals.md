<!-- part RESEARCH NOTE   /   25 DECEMBER 2026 -->

# Minimal change and independence

**Boolean intervals, disjoint inputs and the limits of statistical tests**

Suppose a description of a system keeps two bits. A request specifies the value of the second bit and says nothing about the first. When can a minimal edit to the underlying system also change that first bit?

For example, let the two recorded bits be $(u,u\oplus w)$. At $uw=00$, either input flip makes the second output one. Flipping $u$ also changes the first output. Both one-bit edits are minimal. Someone editing the two recorded bits directly would keep only the outcome $01$.

With independent fair inputs those two recorded bits are exactly independent. Vary the input probabilities, however, and the shared input becomes detectable.

> On full Boolean cubes an onto map preserves every minimal-change update exactly if and only if its output bits are independent under every product input law. Both properties say that no input bit can affect two outputs.

### How far does the equivalence go?

There is no dimension-independent approximate version in total variation. A family of maps with just two outputs comes arbitrarily close to independence under **every** product law. Yet the single request above fails on nearly half of all uniformly chosen starts. In a second construction even the fraction of starts with any failure tends to zero, while any exact replacement gets one output wrong on almost half the inputs (§§7.2–7.3).

Legal-state constraints change the answer again. With all abstract bit strings legal, testing goals containing two destinations at every start suffices. With restricted abstract states, the first failure can require arbitrarily many destinations, even for a tree with at most three neighbors per vertex.

| Question | Result | Section |
|---|---|---:|
| What do pair tests certify? | Interval coverage and factorization | 1–3 |
| How small can the statistical signal be? | A sharp bound and two separations | 4–7.3 |
| How many destinations must be tested? | Hitting sets and sharp dimensions | 8–11 |
| What changes on trees? | Two different sharp bounds | 12–13 |
| How were the examples checked? | Exhaustive finite tests | 14 |

*Notes.* A mathematical continuation of Distinctions. All definitions and proofs used here are included. The variables, state spaces and goals are finite.

<!-- page -->

<!-- part I   /   BOOLEAN INTERVALS -->

## 1. What an update preserves

Let $X\subseteq\{0,1\}^D$ and $Y\subseteq\{0,1\}^d$ be nonempty legal state spaces. Fix a surjection $\pi:X\to Y$. All displayed coordinates count. For $x,z\in X$ write

$$
\Delta_x(z)=\{i:x_i\ne z_i\},\qquad
[x,z]_X=\{t\in X:\Delta_x(t)\subseteq\Delta_x(z)\}.
$$

The interval contains all legal states agreeing with the endpoints wherever they agree. We write $\min_x A$ for the elements of $A$ whose change sets are inclusion-minimal. A one-bit change and a disjoint three-bit change can both survive.

**Exactness** means that for every $x\in X$ and every nonempty goal $G\subseteq Y$,

$$
\pi\big(\min_x\pi^{-1}(G)\big)=\min_{\pi(x)}G. \tag{1}
$$

Fix $x$ and put $a=\pi(x)$. A *lift* of $v$ is any $z$ with $\pi(z)=v$. It is minimal in its fiber if $[x,z]_X$ contains no other lift of $v$. Set $I=[a,v]_Y$ and $C_z=\pi([x,z]_X)$.

### The two inclusions

**Coverage.** For every $v$ and every lift $z$ of $v$, require $I\subseteq C_z$. This follows from exactness for pairs. If $w\in I$ is missing, descend within $[x,z]_X$ to a minimal lift of $v$. It survives the goal $\{w,v\}$, whereas $w$ eliminates $v$ abstractly.

**Attainment.** For every $v$, require some minimal lift with $C_z=I$. Under coverage, exactness implies this by offering $G=Y\setminus(I\setminus\{v\})$. A surviving lift cannot have any image outside $I$ below it.

Conversely, if $G$ contains $v$ and some other point of $I$, coverage eliminates every lift of $v$. Otherwise, provided $v\in G$, the attaining lift survives. This proves (1) exactly when both conditions hold.

> Coverage prevents an abstractly dominated destination from reappearing. Attainment prevents an abstractly minimal destination from disappearing.

*Notes.* These are the interval forms of the two conditions in T6. The proof so far works at one start. From §2 onward the quantifier over starts matters.

<!-- page -->

<!-- part I   /   BOOLEAN INTERVALS -->

## 2. Why two destinations can suffice

A subset of $Y$ is *convex* if it contains the entire legal interval between each pair of its points. Suppose all two-element goals agree at **every** start.

**Lemma.** Every image $C_z=\pi([x,z]_X)$ is convex. If $z$ is minimal in its fiber, then $C_z$ avoids

$$
U_a(v)=\{c\in Y\setminus\{v\}:v\in[a,c]_Y\}.
$$

**Proof.** Take any $p,q\in[x,z]_X$. The coordinates fixed on the outer interval stay fixed on $[p,q]_X$. Coverage starting at $p$ therefore puts $[\pi(p),\pi(q)]_Y$ in $C_z$. For the second claim, if $c\in U_a(v)$ occurs at $t\in[x,z]_X$, then $t\ne z$. Coverage on $[x,t]_X$ gives a lift of $v$ strictly before $z$, a contradiction.

### The full abstract cube

**Theorem 1.** If $Y=\{0,1\}^d$, the following statements are equivalent for any legal $X$. At every start, one may equivalently require exactness for all goals, exactness for all two-element goals, or convexity of the image of every detailed interval. Each requirement is global.

**Proof.** Exactness implies pair agreement, which implies convexity by the lemma. Convexity implies coverage because both endpoints belong to the image. The second half of the lemma uses coverage alone.

Now take a minimal lift $z$ of $v$. If $b\in C_z\setminus I$, some bit $j$ satisfies $a_j=v_j\ne b_j$. Flip just bit $j$ of $v$ to obtain $c$. This point is legal in the full cube. It lies between $b$ and $v$, so convexity puts it in $C_z$. But $v$ lies between $a$ and $c$, contrary to the lemma. Thus **every** minimal lift attains $I$.

### Another route to coverage

Even when $X$ is restricted, testing the $2d$ requests that prescribe a single output bit suffices for a full abstract cube. To reach $w$ between $a$ and $v$, take a bit that must change and find a minimal edit for its requested value inside $[x,z]_X$. This edit is globally minimal for that request, since every subedit stays in the interval. By the test it changes only that output bit. Repeat from the new start toward the same $z$. The remaining intervals stay nested inside the first one. This constructs a lift of $w$ and proves coverage.

### Where the restriction enters

The argument only needs a legal $c\in[b,v]_Y\cap U_a(v)$ for each $b\notin I$. Missing corners can destroy this implication. Section 8 measures how many different obstructions can survive when those corners are absent.

*Notes.* A convex subset of a full cube is a face. Starting at one of its points, interval closure lets us combine any individually available bit changes, one at a time.

<!-- page -->

<!-- part I   /   BOOLEAN INTERVALS -->

## 3. Exact maps use disjoint inputs

An input is *essential* for a Boolean function if some flip of that input changes the result. Write $S_j$ for the essential inputs of output $f_j$ of $\pi$.

**Theorem 2.** For a surjection between full Boolean cubes, the following are equivalent.

| Condition | Requirement |
|---|---|
| Minimal change | Equation (1) holds at every start. |
| Functional dependence | The sets $S_j$ are pairwise disjoint. |
| Statistical independence | Every product input law makes the outputs mutually independent. |
| A finite test | Under the uniform law on every face, the outputs are pairwise independent. |

Disjointness gives independence of the functions of separate independent inputs. Uniform laws on faces are product laws. Disjointness also gives coverage. On $[x,z]_X$, each output can independently take its inputs from $x$ or $z$. This realizes every point between the images. Apply Theorem 1.

### The smallest face with a shared input

Suppose two outputs $f,g$ share an essential input. Restrict to a face of least dimension $h$ on which these two functions share any essential input $i$. When $h=1$ both bits flip on an edge. Its image is a diagonal, and the bits are dependent.

For $h>1$, index edges parallel to $i$ by the other $h-1$ bits. An edge changing $f$ and one changing $g$ must have complementary indices. If their indices agreed anywhere, fixing that coordinate would give a smaller face. Thus there is exactly one edge of each kind.

Now fix the shared input. The two slices of $f$ at $i=0,1$ differ at exactly one entry. One slice has an odd number of ones, so it depends on every remaining input. Ignoring any one would pair its ones. On that slice $g$ is constant by minimality of $h$. On the other slice $g$ differs from this constant at exactly one entry, so $f$ is constant there.

After complementing outputs if needed, $f$ and $g$ are indicators of two opposite vertices of this face. The image misses $11$. The two bits are dependent and their joint image is not a face. A projection of a face is a face, so Theorem 1 rules out exactness. This proves both remaining implications.

*Notes.* The assumption that both cubes are full is used for the functional characterization. A bijective exact map must permute the coordinates and may complement any of them.

<!-- page -->

<!-- part I   /   BOOLEAN INTERVALS -->

## 3.1. A sharp test using single-bit requests

A two-destination goal specifies a small set. A *literal* specifies one bit, leaving all others free. In a full $d$-cube this is a goal of size $2^{d-1}$. The distinction lets us trade goal size for the number of different requests.

**Theorem 2a.** For full cubes with $d\ge2$, pick any one output bit to leave untested. For every other bit $j$, test the two requests $y_j=0$ and $y_j=1$ at every start. These $2(d-1)$ requests certify exactness. When $D\ge d+1$, no smaller collection of literals can do so for all surjections.

### Sufficiency

If a pair of outputs shares an input, at least one member of that pair is fully tested. Take the smallest face from §3. In dimension one, asking for the other endpoint's tested value forces both outputs to change along a single edge.

In higher dimension, start at the exceptional vertex of the other output. Request the exceptional value of the tested bit. Within the face only the opposite vertex satisfies it. Changing to that vertex is minimal in the whole cube because every subset of the edit stays on the face. Both outputs change, whereas the abstract update changes just the requested bit.

### Necessity

With fewer than $2(d-1)$ literals there are two distinct bits each missing at least one polarity. Complement these outputs as needed so that the two untested values are both one. For the two bits use three inputs and set

$$
f=\mathbf 1_{\{u=00\}},\qquad g=\mathbf 1_{\{u=11\}}\lor b,
\qquad u\in\{0,1\}^2.
$$

Use separate inputs for the other outputs and ignore any unused inputs. The map is onto and inexact by §3. Yet requesting $f=0$ from $u=00$ minimally flips one bit of $u$, leaving $g$ fixed. Requesting $g=0$ requires clearing $b$ if set and changing one bit of $u$ if $u=11$. These edits preserve $f$. Requests already satisfied keep the start. Every tested literal therefore passes.

> For 32 output bits this gives 62 requests per start. The theorem still quantifies over every detailed start. A sample of starts gives a different guarantee.

*Notes.* This result optimizes the number of literal requests. It makes no optimality assertion for arbitrary families of subsets of the output cube.


<!-- page -->

<!-- part II   /   STATISTICAL DETECTION -->

## 4. The weakest detectable dependence

<!-- figure corners -->

*Figure 1.* On a smallest face with a shared input, the two exceptional vertices are opposite. Here $h=3$. Six inputs map to $00$, one to $10$ and one to $01$. The pair $11$ is absent even though each bit can be one.

For a map on $D$ bits, let $M$ be the largest absolute covariance between two distinct outputs under the uniform law on any face. Take $d\ge2$.

**Theorem 3.** Every inexact surjection between full cubes satisfies

$$
M\ \ge\ 4^{-(D-1)}.
$$

**Proof.** On the minimal face of §3, each exceptional event has probability $2^{-h}$ and the two are disjoint. The absolute covariance is $4^{-h}$, including the diagonal case $h=1$. Since the pair takes all four values somewhere by surjectivity, this face must be proper. Thus $h\le D-1$.

### The bound is attained even with arbitrary input biases

For $D\ge3$ put $h=D-1$. On $(u,b)\in\{0,1\}^h\times\{0,1\}$ take

$$
f=\mathbf 1_{\{u=0^h\}},\qquad
g=\mathbf 1_{\{u=1^h\}}\lor b.
$$

All four outputs occur. For independent bits with $\Pr(u_i=1)=p_i$ and $\Pr(b=1)=q$, direct multiplication gives

$$
|\operatorname{Cov}(f,g)|=(1-q)\prod_{i=1}^h p_i(1-p_i)\le 4^{-h}.
$$

Equality holds at $b=0$ with the other inputs fair. Every face of dimension below $h$ has zero covariance. For $D=2$, the example on the first page attains $1/4$ on an edge.

*Notes.* For two bits, total variation from the product of the marginals is twice the absolute covariance. Writing $c$ for the covariance, the four signed discrepancies are $c,-c,-c,c$.

<!-- page -->

<!-- part II   /   STATISTICAL DETECTION -->

## 5. Nearly independent under every product law

The previous example uses a rare output. Perhaps near independence would force a map close to an exact one if both outputs were balanced. The following construction gives a negative answer even when both marginals approach one half under fair inputs.

Split the input into $n$ blocks of $h\ge2$ bits. Use $\oplus$ for parity. Record the parity of the number of all-zero blocks and the parity of the number of all-one blocks.

$$
A_i=\mathbf 1_{\{X_i=0^h\}},\qquad B_i=\mathbf 1_{\{X_i=1^h\}},
\qquad F=\bigoplus_{i=1}^n A_i,\quad G=\bigoplus_{i=1}^n B_i.
$$

For $n\ge2$ the map is onto. Use mixed blocks everywhere, then put a zero block, a one block or both at distinct positions as required. Under fair inputs, writing $p=2^{-h}$, each output is one with probability $(1-(1-2p)^n)/2$.

### Uniform control over all choices of bias

Let $\mu$ be any product law on the individual bits. For block $i$ let $a_i,b_i$ be its probabilities of being all zero and all one. Independence within the block gives $a_i b_i\le4^{-h}$, since each bit contributes at most $1/4$.

Under this law the joint mass function of $(A_i,B_i)$ has entries $1-a_i-b_i,a_i,b_i,0$ in the order $00,10,01,11$. Its total variation distance from the product of its two marginals is $2a_i b_i$. Here total variation is half the sum of absolute probability differences.

Replace each block law in turn by the product of its marginals. The other independent blocks do not change that step's distance. Summing by the triangle inequality and then applying parity, which can only reduce total variation, gives

$$
\sup_{\mu\ \mathrm{product}}
d_{\mathrm{TV}}\!\left(\mathcal L_\mu(F,G),\,\mathcal L_\mu(F)\otimes\mathcal L_\mu(G)\right)
\le 2n\,4^{-h}. \tag{2}
$$

After replacement, the two lists of indicators are independent and each has its original law. This explains why the comparison in (2) uses the actual marginals.

> Set $n=h\,2^h$. The distance in (2) is at most $2h\,2^{-h}$, while the expected number of each kind of exceptional block under fair inputs is $h$.

<!-- page -->

<!-- part II   /   STATISTICAL DETECTION -->

## 6. Nearly half the updates fail

**Theorem 4.** Use the map $(F,G)$ of §5 with $n=h\,2^h$ and uniformly random starts. Any exact two-bit replacement makes an error of at least $(1-e^{-h})/2$ on at least one output. The original map violates (1) for the single goal $G=1$ with probability at least $1/2-e^{-h}$.

### What can be predicted from a subset of inputs?

Reveal a fixed set $S$ of input coordinates. Let $r$ blocks be incomplete, meaning that each has at least one unrevealed bit. For the first output put $q_i=\Pr(A_i=1\mid X_S)$. The conditional expected sign of the parity factors over blocks.

$$
\mathbb E[(-1)^F\mid X_S]=\prod_i(1-2q_i).
$$

A completely observed block contributes absolute value one. On every incomplete block $q_i\le1/2$, so the expected absolute factor is $1-2p$. The observations in different blocks are independent. Consequently the **best possible prediction error** for either parity using $S$ is exactly

$$
\frac{1-\mathbb E\big|\mathbb E[(-1)^F\mid X_S]\big|}{2}
=\frac{1-(1-2p)^r}{2}. \tag{3}
$$

Indeed the optimal binary decision takes the more probable value for each observation. The same calculation applies to $G$. By Theorem 2, the replacement's two sets of inputs are disjoint. At least one misses part of at least $n/2$ blocks. For that output $(1-2p)^r\le e^{-np}=e^{-h}$.

### One fixed request

Offer the two destinations $\{01,11\}$. If $G=0$ and some block is all zero, turn that block into all ones. This flips both outputs. Every proper subset of the flips leaves the block short of all ones, hence leaves $G=0$. The edit is inclusion-minimal. Its image is dominated by the abstract edit that flips $G$ alone.

Under fair inputs $\Pr(G=0)\ge1/2$ and the probability of no all-zero block is $(1-p)^n\le e^{-h}$. Subtraction proves the claim. If $G=1$ initially, the empty edit wins, so the failure probability converges to one half.

*Notes.* The competing edit that keeps $F$ need not use a subset of the same coordinates. This distinction is why support inclusion matters here.

<!-- page -->

<!-- part II   /   STATISTICAL DETECTION -->

## 7. Agreement on the whole output can vanish

There is a stronger separation when the number of recorded bits grows. Use $r$ independent copies of the preceding construction on disjoint groups of input bits, giving $2r$ outputs. Write $\Pi$ for their joint map. Each pair still uses $n=h\,2^h$ blocks.

**Corollary.** Its output law under any product input law has total variation distance at most $2rh\,2^{-h}$ from the product of all its marginals. Yet for any exact replacement $\Psi$ with the same full cubes, under uniform inputs,

$$
\Pr(\Psi(X)=\Pi(X))\le
\left(\frac{1+e^{-h/2}}{2}\right)^{r/3}. \tag{4}
$$

**Proof.** The statistical estimate follows by replacing the independent pair laws one by one as in §5. For agreement, divide the replacement outputs into two groups, the first member of every pair and the second member of every pair. Their essential input sets are disjoint. Choose the group using at most half of all inputs, and call its combined set $S$.

In at least $r/3$ copies, $S$ misses at least a quarter of the bits. Otherwise even missing every bit in the exceptional copies would leave fewer than half missing overall. Each such copy has at least $n/4$ incomplete blocks.

Condition on $X_S$. The chosen predictions are fixed. The corresponding true bits from different copies are conditionally independent. Their optimal conditional success probabilities depend on disjoint parts of $X_S$, so their expectations multiply. Equation (3) bounds each by $(1+e^{-h/2})/2$. Agreement on every output implies agreement on these, giving (4).

> Taking $r=3h$ makes the statistical distance tend to zero and the best exact map's probability of agreeing on the entire output tend to zero as well.

### Finite values for the original two outputs

| Block length | Input bits | TV at most | One bit's error at least | Goal failure at least |
|---:|---:|---:|---:|---:|
| 8 | 16,384 | 0.062500 | 0.499832 | 0.499664 |
| 12 | 589,824 | 0.005860 | 0.499996 | 0.499993 |
| 16 | 16,777,216 | 0.000489 | 0.499999 | 0.499999 |

*Notes.* These are analytic bounds, rounded outward. Total variation is controlled for every product input law. The two error columns use fair independent bits.

<!-- page -->

<!-- part II   /   SAMPLING STARTS -->

## 7.1. Almost every start can pass every goal

Can a high pass rate over uniformly sampled starts certify proximity to an exact map? There is a counterexample even if **every** goal is tested at each sampled start.

**Theorem 4a.** There are surjections onto two full bits for which a $1-o(1)$ fraction of starts pass all goals simultaneously, yet every exact replacement differs on at least $\sqrt 2-1-o(1)$ of uniformly distributed inputs.

Take $D=2t+1$ input bits, $t\ge2$. Write $w$ for their Hamming weight. Let $L$ be $10$ or $01$ according as the first $t$ bits have even or odd parity. Define the map by weight.

| Weight $w$ | $\le t-2$ | $t-1$ | $t$ | $t+1$ | $t+2$ | $\ge t+3$ |
|---|---:|---:|---:|---:|---:|---:|
| Output | $00$ | $L$ | $10$ | $01$ | $L$ | $11$ |

### Why the outside layers pass

Start in the low region. Any interval to the high region contains both intermediate labels, because a sequence of one-bit flips between its endpoints must visit weights $t$ and $t+1$. This gives coverage for $11$. Coverage for the adjacent labels is automatic.

Both intermediate labels have attaining lifts. Add enough ones to reach weight $t-1$. There are unused positions in both groups of bits. Swapping one chosen position between groups gives both parities. More explicitly, reserve one unused position in each group, fill all but the final required position from the rest, then choose either reserved position. Every proper subedit stays in the low region. A first lift of $11$ also attains since the entire output square lies between $00$ and $11$. Reverse the argument from the high region by removing ones to weight $t+2$.

Only four middle layers remain. Their combined uniform mass $\eta$ is $O(t^{-1/2})$ by the central binomial estimate.

### Why a small repair is impossible

Off those layers the map duplicates the fair majority bit. An exact map has independent outputs by §3. If it gives $00,11$ probabilities $u,v$, then $\sqrt u+\sqrt v\le1$ by Cauchy–Schwarz applied to the square roots of its marginals. Agreement with duplicated majority is at most $\min(u,1/2)+\min(v,1/2)$. Under the square-root constraint this is at most $1/2+(1-1/\sqrt2)^2=2-\sqrt2$, by maximizing the sum of squares with each root capped at $1/\sqrt2$. Subtracting $\eta$ proves the claim.


<!-- page -->

<!-- part II   /   A SIMULTANEOUS COUNTEREXAMPLE -->

## 7.2. Even the two tests together can fail

**Theorem 4b.** For any $\varepsilon>0$ there is an onto map from a full cube to two bits satisfying all three statements below.

| Measurement | Guarantee |
|---|---|
| Distance from independent outputs under every product input law | TV $\le\varepsilon$ |
| Uniform starts at which any goal fails | Fraction $\le\varepsilon$ |
| Error of any exact replacement on its worse output bit | At least $1/2-\varepsilon$ |

The last line uses uniform inputs. The second line counts a start as bad if even one goal fails there. These are strong tests in different ways. The construction makes them miss the same shared inputs.

### Separate the sources of the two errors

Take $h$ even, $s=h/2\ge2$, and $n=h\,2^{h+s}$. A block now contains a shared word $U$ of $h$ bits and two private words $V,W$ of $s$ bits each. Let $|V|$ denote Hamming weight. Define two indicators

$$
\begin{aligned}
A&=\mathbf 1\{|V|=1\ \text{or}\ (V=0^s,\ U=0^h)\},\\
B&=\mathbf 1\{|W|=1\ \text{or}\ (W=0^s,\ U=1^h)\}.
\end{aligned}
$$

As before, $F$ and $G$ are their respective parities across blocks. Private words of weights one and two realize every output at any fixed shared word. The weight-one cases give a way to change one output while keeping the other fixed.

**Independence test.** Under any product input law, $A$ and $B$ are conditionally independent given $U$. Their conditional means are constants plus the indicators of $U=0^h$ and $U=1^h$, multiplied respectively by $\Pr(V=0^s)$ and $\Pr(W=0^s)$. Hence

$$
|\operatorname{Cov}(A,B)|
=\Pr(V=0^s)\Pr(W=0^s)\Pr(U=0^h)\Pr(U=1^h)\le4^{-h}.
$$

Using the two-bit TV identity in §4 and replacing one block law at a time bounds the joint output discrepancy by $2n4^{-h}=2h\,2^{-s}$.

> The statistical error is small because opposite shared words cannot both be likely under one product law. The update error is small for a different reason. Both private words must vanish in the same block.

<!-- page -->

<!-- part II   /   A SIMULTANEOUS COUNTEREXAMPLE -->

## 7.3. Exactly which starts fail?

Call a block exceptional at a start if $V=W=0^s$ and $U$ is either $0^h$ or $1^h$. A start fails some goal **if and only if** it contains an exceptional block.

**Proof.** A minimal edit toggling $F$ changes only one block, since any one toggled block suffices. It leaves $W$ alone. Classify such edits by the initial $V$.

| Initial private word | Minimal ways to toggle $A$ that use $U$ |
|---|---|
| Weight at least two | None. Reaching weight one already suffices. |
| Weight one | Clear $V$ and leave $0^h$ by one shared flip if $U=0^h$. |
| Zero, $U=0^h$ | Leave $0^h$ by one shared flip. |
| Zero, $U\ne0^h$ | Change $U$ to $0^h$, keeping $V$ zero. |

In the last row a change of $V$ would already toggle $A$ at weight one. In the middle rows leaving $0^h$ by one flip cannot reach $1^h$. Hence only the last row can also change $B$, and only from $U=1^h,W=0^s$. The reverse case follows by symmetry. At either exceptional block the corresponding edit flips both outputs and violates a literal request.

At all other starts every interval to the opposite output contains both adjacent outputs. To see this, minimize the edit for each changed bit separately inside that interval. This proves coverage. A minimal lift to the opposite output automatically attains. For an adjacent output, change just its private word minimally. This gives attainment because the other bit stays fixed. Thus every goal passes.

Blocks are independent and each has exactly two exceptional configurations. The uniform bad fraction is therefore

$$
1-(1-2^{1-h-2s})^n\le n\,2^{1-h-2s}=2h\,2^{-s}.
$$

### Why an exact replacement still has large error

Give a predictor both private words in every block for free. In a block missing a shared bit, the sign of $A$ is known unless $V=0^s$. In that case §6 gives expected absolute conditional bias $1-2^{1-h}$. Averaging over $V$ gives $1-2^{1-h-s}$. The same holds for $B$. By disjointness one predictor misses shared bits in at least $n/2$ blocks. Multiplying as in (3) bounds its success by $(1+e^{-h})/2$, proving Theorem 4b.

### Many recorded bits

The amplification of §7 applies here too. Use $3h$ independent copies. The probability of a bad start is at most $6h^2\,2^{-s}$ by a union bound, since coverage and attainment combine coordinatewise on a product of intervals. The TV bound is the same. In (4) count only missing shared bits and reveal every private word. Whole-output agreement with any exact map is still at most $((1+e^{-h/2})/2)^h$.

*Notes.* The two-output construction uses $2h^2\,2^{3h/2}$ input bits. At $h=32$, both discrepancies are at most $1/1024$ and one prediction error is at least $(1-e^{-32})/2$. These are worst-case existence bounds.


<!-- page -->

<!-- part III   /   RESTRICTED STATE SPACES -->

## 8. The smallest failing goal

Return to legal subsets of cubes. Suppose coverage holds at $x$. For each minimal lift $z$ of $v$, define the set of additional destinations $E_z=C_z\setminus I$, with $I=[a,v]_Y$. Put $m_x(v)$ equal to the number of these lifts.

**Theorem 5.** The least size of a goal that loses an abstractly minimal $v$ at $x$ is

$$
1+\tau\big(\{E_z:z\text{ minimal over }v\}\big),
$$

where $\tau$ is the minimum number of points meeting every set, taken as infinity if any set is empty.

**Proof.** A goal in which $v$ is minimal contains $v$ and avoids $I\setminus\{v\}$. A minimal lift $z$ survives precisely when no other offered destination belongs to $E_z$. Every nonminimal lift is already eliminated within its own fiber. Thus eliminating all lifts requires and suffices to hit all the $E_z$.

A finite answer is at most $1+m_x(v)$ by choosing one point per lift. Equality holds precisely when the sets are nonempty and pairwise disjoint. A point shared by two sets saves at least one choice.

### A second bound from the abstract space alone

Assume coverage at all starts. Let $k(a,v)$ count the inclusion-minimal convex sets $J$ strictly containing $I$ that avoid $U_a(v)$ from §2. Two distinct such sets meet exactly in $I$, since their intersection is convex. Each $C_z$ for a minimal lift is convex and avoids $U_a(v)$. If it strictly contains $I$, it contains at least one such $J$.

Choose one representative from each $J\setminus I$. Offering $v$ and all these representatives detects any loss of $v$ at any start over $a$. In particular every finite loss has a witness of size at most

$$
1+\min\{m_x(v),k(a,v)\}.
$$

To compute $k$, close each $I\cup\{b\}$ for $b\notin I$ under legal intervals until it stops growing. Discard closures meeting $U_a(v)$, remove duplicates and keep the minimal ones. Every minimal extension appears this way by taking any one of its new points.

*Notes.* Failures of coverage already have a two-point witness. Under global coverage, $k=0$ forces attainment and $k=1$ permits testing it with a single rival.

<!-- page -->

<!-- part III   /   RESTRICTED STATE SPACES -->

## 9. Exact dimensions at a fixed start

Fix $x=0$ and identify bit strings with their supports. Let $m=\max_v m_x(v)\ge2$. Require every goal of size at most $m$ to pass here, and some goal of size $m+1$ to fail. The least detailed dimension depends on the abstract legal states.

### Full abstract cube — exactly $m+2$ bits

By §8 the failing destination has $m$ lifts with disjoint nonempty extra sets. For each extra point choose a bit outside the support of $v$. Coverage from zero at the state mapping to that point puts the corresponding singleton in the same extra set. These $m$ bits must be distinct. Since $v\ne0$ after translating the abstract start to zero, $d\ge m+1$. A nonsingleton fiber forces $2^D>2^d$, hence $D\ge m+2$.

For equality write inputs as $(S,b,c)$ with $S\subseteq[m]$ and $b,c$ bits. Use outputs on $[m]\cup\{q\}$. Map empty $S$ to $\varnothing$. Otherwise use

$$
\pi(S,0,c)=S,\qquad \pi(S,1,0)=\{q\},\qquad \pi(S,1,1)=S\cup\{q\}.
$$

For $v=\{q\}$ the lifts $(\{i\},1,0)$ have extra sets $\{\{i\}\}$. Every other output has a least lift whose interval projects exactly to its subsets. Coverage holds throughout from zero. At the start $(\{i\},0,0)$ the one-bit edit to $v$ already fails the pair $\{\varnothing,v\}$.

### Restricted abstract states — exactly one more than a middle layer needs

Let $s$ be least with $\binom{s}{\lfloor s/2\rfloor}\ge m$. The answer is $D=s+1$. Take $m$ distinct middle-layer sets $P_i$ on $s$ bits. Map $P_i$ to distinct unit vectors and $Z_i=P_i\cup\{*\}$ to a further unit vector $v$. Map everything else to zero. From zero each $Z_i$ has its own single rival.

**Lower bound.** In any example, choose a lift support $Z_i$ and a strictly smaller support $P_i$ realizing an extra point, for each $i$. Disjointness of the extra sets forces $P_i\not\subseteq Z_j$ for $i\ne j$. Put $Q_i=[D]\setminus Z_i$. In a random permutation let $H_i$ mean that all elements of $P_i$ precede all elements of $Q_i$. For $i\ne j$ pick $r\in P_i\cap Q_j$ and $t\in P_j\cap Q_i$. The events $H_i,H_j$ force opposite orders of $r,t$. Therefore

$$
1\ge\sum_i\Pr(H_i)
=\sum_i\binom{|P_i|+|Q_i|}{|P_i|}^{-1}
\ge \frac{m}{\binom{D-1}{\lfloor(D-1)/2\rfloor}}.
$$

The final step uses $|P_i|+|Q_i|\le D-1$ and the maximality of the middle coefficient. This gives $D\ge s+1$.

*Notes.* The last argument is the permutation proof of the Bollobás set-pairs inequality [1]. For $m=1$ the first possible failure is a pair. The two-bit example on page 1 is minimal.

<!-- page -->

<!-- part III   /   RESTRICTED STATE SPACES -->

## 10. Sharpness simultaneously at all starts

**Theorem 6.** For every $m\ge1$, there are legal Boolean spaces with $\max_{x,v}m_x(v)=m$ on which every goal of size at most $m$ passes at every start and some goal of size $m+1$ fails.

Use two one-hot blocks on the symbols $*,0,\ldots,m-1$. Permit every pair except $(*,*)$. The abstract labels are distinct unit vectors $S,T,B_0,\ldots,B_{m-1}$. Define

$$
(i,*)\mapsto S,\qquad (*,j)\mapsto T,\qquad (i,j)\mapsto B_{i+j\bmod m}.
$$

<!-- figure grid -->

*Figure 2.* The case $m=3$. From the marked start, the interval to the marked lift of $T$ has a single intermediate state. Its label is $B_1$. The other two lifts have different intermediate labels.

Each fiber has $m$ states. Two states sharing a row or column have just the endpoints in their interval. Every interior cell reaches every label directly along a row or column. An $S$ start reaches every $B$ along its row, and a $T$ start does so along its column.

Only travel between $S$ and $T$ remains. The interval from $(i,*)$ to $(*,j)$ consists of these endpoints and $(i,j)$. At a fixed $S$ start the $m$ lifts of $T$ have $m$ different single rivals. The reverse direction is identical. Since intervals between different abstract labels contain only their endpoints, all $m$ rivals are required. This proves the theorem.

### The number of detailed bits can be logarithmic

Replace each one-hot alphabet by $m+1$ binary words of length $s$ with no third word between two others. For three distinct symbols with independent uniform words the middle word lies between the others with probability $(3/4)^s$. The union bound gives such a code whenever $(m+1)^3(3/4)^s<1$. It also excludes collisions for $m+1\ge3$. Use one-hot coding for $m=1$. This preserves every interval. Together with §9 this gives order $\log m$ for the minimum detailed dimension.

*Notes.* The exact minimum for the simultaneous restricted-space problem is left open. The full abstract cube gives a different answer by Theorem 1.

<!-- page -->

<!-- part III   /   RESTRICTED STATE SPACES -->

## 11. Two ways to strengthen the examples

### A quotient by equality of completion rows

Any example $\pi:X\to Y$ can be realized with the same test threshold by adding exterior coordinates. Take a distinct unit vector $e_a$ for each label $a$. For interior $x$ allow exactly the two exteriors $0,e_{\pi(x)}$. The completion row is this set of legal exteriors. Two interiors now have the same row exactly when their original labels agree. Retain the exterior and replace the interior by its row label, encoded as before.

Between endpoints $(x,e)$ and $(z,f)$ over different labels, the exterior interval contains zero. Its only possible nonzero legal tags are the endpoint tags. Thus the interval image at exterior zero is exactly $C_z$ with exterior zero appended. Any nonzero tag contributes only its own endpoint label. The abstract interval has the same description with $I$ replacing $C_z$. Minimal lifts of a different destination correspond to the original minimal lifts at the specified final exterior.

For the same label, keeping the starting interior gives an attaining lift and coverage is automatic. Hence the sets of extra rivals for different labels are unchanged except for appending zero. Original failures persist on the zero exterior. In particular §10 gives genuine row quotients beyond the two-row setting of T5.

### A full detailed cube and an abstract star

Let $Y$ consist of zero and $k+1$ unit vectors, $k\ge2$. Call its leaves $v,b_1,\ldots,b_k$. Choose the smallest $s$ with $2^s>k$. Give input coordinates column labels of $s$ bits. Use two copies of each nonzero column and $\max(3,k)$ zero columns.

Map even-weight states to the center. At odd weight take the bitwise XOR of the selected columns. Zero gives $v$, the integers $1,\ldots,k$ give their respective $b_i$, and larger values give $b_1$. Override singletons of zero columns so that their labels cover all $b_i$ and omit $v$.

Every nonzero even state has each leaf as a neighbor. Before overrides, flip a column realizing the desired XOR. Only a start of weight two risks an override. For nonzero XOR at weight two, at most one selected column equals that XOR. For zero XOR, three zero columns suffice. Thus some flip to $v$ remains. From any leaf one can go through a nonzero even neighbor to any other leaf, with both possible intermediate points even.

At the origin every $v$ lift has a singleton rival. For each $i$ take a zero column assigned $b_i$ and both copies of column $i$. That triple maps to $v$ and has only $b_i$ as a rival. Thus the first failing goal consists of all $k+1$ leaves.

*Notes.* Coverage holds because one detailed edge always maps to a center–leaf edge. Every interval contains a path between its endpoints.

<!-- page -->

<!-- part IV   /   TREE INTERVALS -->

## 12. When both spaces are trees

Root a finite tree and assign one bit per edge. A vertex is represented by the edges on its path from the root. The coordinates on which two vertices differ are exactly their connecting path. Thus a third vertex lies in their Boolean interval exactly when it lies on that path. Changing the root only complements some bits.

**Theorem 7.** An onto map between two such trees is exact if and only if it satisfies both of the following local conditions.

**Edges.** Each detailed edge maps to one vertex or to an abstract edge.

**Fibers.** For each label $a$, every connected component of the subgraph of vertices labeled $a$ has an edge to each neighboring label of $a$.

### Proof

Coverage forces the edge condition, since a detailed edge has no intermediate vertex. Conversely the condition takes any detailed path to a walk, possibly with repetitions, which contains the abstract path between its endpoints. This gives coverage.

Suppose a component lacks an exit to the neighboring label $b$. Start in that component and offer all neighbors of $a$. Each is abstractly minimal. Every path to $b$ first exits the component at a different neighbor, so no lift of $b$ survives.

Conversely, follow the abstract path from $a$ to $v$. Within each current component walk to an exit to the next label, then cross that edge. Stop at the first $v$. The unique simple detailed path to this endpoint lies in the walk. Its image contains only labels on the desired abstract path and reaches $v$ only at the end. This proves attainment.

### A sharp bound for a fixed abstract tree

Write $\Delta$ for its maximum degree. For $\Delta\ge2$, goals of size at most $\Delta$ suffice. A pair detects any edge violation. The neighbor goal above detects any remaining failure.

For equality choose a degree-$\Delta$ vertex $a$ and one neighbor $v$. Create a root over $a$. For each other neighbor $b_i$ attach a disjoint complete copy of the abstract tree by an edge from the root to its copy of $b_i$. Use the original labels throughout each copy.

Every start in a copy can use its own paths. From the root, destinations on the $b_i$ side can be reached directly through that copy. For destinations on the $v$ side each of the $\Delta-1$ routes introduces exactly its own $b_i$. The first failure requires all these rivals and one destination on the $v$ side.

*Notes.* Path vertex sets are closed under coordinatewise majority in this encoding, as is the whole tree. The median of three vertices is the common vertex of their three pair paths.

<!-- page -->

<!-- part IV   /   TREE INTERVALS -->

## 13. When only the abstract space is a tree

For a path $P$ from $a$ to $v\ne a$, count the edges leaving $P$ at vertices other than $v$. This count is $k(a,v)$ of §8. A minimal convex extension adds one neighboring vertex, and any extension at $v$ meets $U_a(v)$.

**Theorem 8.** Let $K=\max_{a\ne v}k(a,v)$ for a fixed abstract tree with at least three vertices. Over arbitrary legal Boolean detailed spaces, the sharp size bound is $K+1$. In particular, degree three permits unbounded goal size.

The upper bound follows from §8 and $K\ge1$. When $K=1$ use §12. Otherwise take a maximizing path with $v$ a leaf. Extending a nonleaf endpoint $v$ away from $a$ never decreases the count. Let $w$ precede $v$ and let $b_1,\ldots,b_K$ be the counted vertices just off $P$.

<!-- figure spine -->

*Figure 3.* This path has four side edges before $v$. Each creates one possible rival. The construction below makes all four necessary to eliminate $v$.

### Construction and verification

Use an auxiliary tree rooted at $x$ labeled $a$. Attach $K$ disjoint copies $C_i$ of $Y\setminus\{v\}$, each by an edge to its $a$. To the $b_i$ of $C_i$ attach another copy $B_i$ of the same tree by an edge to its $b_i$. Encode the tree by root paths. Write $c_i,d_i$ for the supports of $w$ in $C_i,B_i$. Add $K$ states labeled $v$, with supports

$$
Z_i=c_i\cup d_{i+1}\cup\{t_i\},\quad i\pmod K,
$$

using fresh private bits $t_i$. From $x$ to $Z_i$ the interval contains just the two root paths and the new endpoint. Its image adds exactly $b_{i+1}$ to $P$.

Within each copy, paths still work. To reach $v$ from $C_i$ use $Z_i$, and from $B_i$ use $Z_{i-1}$. The common first edge of the two endpoint supports excludes the other branch. Within the branch the interval is exactly the path to that copy's $w$, followed by the new endpoint. The same paths work in reverse from a new state.

Coverage also holds across branches. If an old state lies in a contributing branch, its interval to the new state contains the tree path to that branch's $w$ endpoint. Otherwise the interval contains $x$ and both root paths. Old pairs retain their tree paths and new pairs have the same label. Thus only $x$ can lose a destination, and only $v$, requiring all $K$ rivals.

<!-- page -->

<!-- part V   /   VERIFICATION -->

## 14. Finite checks and remaining questions

The companion programs use integer bit sets and exact finite counts. They compare projections of inclusion-minimal changes with direct abstract minimization. For larger examples the programs also minimize the hitting sets in §8. The proofs establish the unbounded statements.

| Test | Cases | Outcome |
|---|---|---|
| Legal subsets of three bits onto two full bits | 166,824 maps | 912 pass pairs, all 912 exact |
| Full three bits onto two full bits | 40,824 maps | 144 exact, all disjoint |
| Pairs of Boolean functions on three bits | 65,536 pairs | Face tests match disjointness |
| Tree maps from five vertices to three | 7,200 instances | 1,096 exact, all match §12 |
| Two parity stars on nine inputs | 23,552 start–goal pairs | One failure per star |
| Simultaneous example, five small cases | 75,840 start–goal pairs | Predicted bad starts only |
| Grid and completion rows | $m=1,\ldots,8$ | First failure at $m+1$ |
| Merged paths with side branches | $K=2,\ldots,7$ | Only the root loses $v$ |

The full three-bit count can be recovered without enumerating maps. Each nonconstant one-input Boolean function has two choices. A function depending essentially on both of two inputs has ten. Assigning separate individual inputs to both outputs gives $6\cdot4=24$ maps. Assigning one input to one output and the other two to the other gives $2\cdot3\cdot2\cdot10=120$ more.

### Two questions left by the results

**What replaces disjointness on restricted spaces?** The bound from minimal convex extensions is sharp for trees. For a general legal $Y$, can all the minimal extensions of one interval be realized simultaneously as independent obstructions while preserving every smaller test at every start?

**How costly is the simultaneous counterexample?** At fixed separation, say a quarter error on one bit, what is the least input dimension needed to make both discrepancies in Theorem 4b at most $\varepsilon$? The two exceptional vertices in §3 each fail a literal request. Thus $D\ge1+\log_2(1/\varepsilon)$. For an upper bound take $s=\max(2,\lceil\log_2(2/\varepsilon)\rceil)$, $h=2s$ and $n=2^{3s}$ in §§7.2–7.3. Both discrepancies are at most $2^{1-s}$ and one bit has error at least $(1-e^{-1})/2$. This uses $4s\,2^{3s}$ bits. Closing the gap remains open here.

### Reference

**[1]** B. Bollobás (1965). On generalized graphs. *Acta Mathematica Academiae Scientiarum Hungaricae* 16, 447–452. Section 9 gives the needed set-pairs argument in full.

*Notes.* The companion contains source, verification programs and their output. The results are presented with self-contained arguments. No claim of priority is made.
