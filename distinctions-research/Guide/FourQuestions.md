# Four questions that force a fifth

Two memories pass through the same machine again and again. Pick two yes-or-no questions on the first memory and two on the second. If two preparations ever become indistinguishable in the limit, they must have given the same initial expectations to these four questions. The machine can move those answers or change their encoding.

In the model below this modest request already commits the machine to keeping a joint bit. It may be a bit that **every individual question and every ordinary pairing misses**.

[Try the two-axis example](../Reader/bit.html) · [Four-question theorem](../distinctions-lean/Distinctions/Observer/WitnessFour.lean) · [Which differences survive](../distinctions-lean/Distinctions/Observer/WitnessComplete.lean)

## An example you can calculate

Use two real matrices for the questions on each side.

$$
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\qquad X=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Each has answers $+1$ and $-1$. On the joint system there are four individual tests and four pair tests. For example, the pair $Z\otimes X$ asks for the product of the two signs.

Take $J=ZX$. Since $J^2=-I$, the matrix $W=J\otimes J$ squares to the identity. It is symmetric even though $J$ itself is skew. Consider two preparations

$$
\rho_+=\tfrac14(I+W),\qquad \rho_-=\tfrac14(I-W).
$$

Every one of the eight expectations is zero for both preparations. Even the complete joint distribution of the two signs in each listed pairing is identical. The test $W$ answers plus with certainty on the first and minus with certainty on the second.

It is easy to design a memory test that misses this difference. The surprise is that keeping just the four individual questions alive can force the machine to keep this difference too.

## Precisely what is assumed?

1. Preparations live in a compact metric space. One autonomous operation $T$ acts repeatedly and never increases distance. A perfectly separated binary pair has distance at least one.
2. Every preparation supplies a real symmetric positive semidefinite matrix of trace one, all of the same finite size $n\ge1$. All such matrices are attainable. Expectations are continuous, and the expectation of each matrix after one step is a linear function of the input matrix. For any sharp test, the difference in expectations is at most twice the distance.
3. Each owner has a family of real symmetric matrices squaring to $I$. Distinct axes for one owner anticommute. Across owners all axes commute. These are the Clifford relations. The two families can have different index sets.
4. Pick two different axes $i,a$ on the left and $b,j$ on the right. For each of these four tests, preparations that approach each other under $T$ must have equal initial expectations.

The **report list** contains the identity, all single axes $G_t,L_u$ and all products $G_tL_u$. The survival requirement in item 4 covers four individual axes. The comparison below uses the **entire** list.

[Operational assumptions](../distinctions-lean/Distinctions/Observer/WitnessService.lean) · [Real preparations and the report list](../distinctions-lean/Distinctions/Observer/WitnessStates.lean)

## The choice forced by four answers

If no two preparations with identical initial reports stay at distance at least one forever, **each owner has exactly three axes, and the relative orientation has just one sign**. Equivalently, ruling out either conclusion commits the model to a permanently distinguishable pair that the list misses.

Under that same exclusion let $c,d$ be the complementary axes. The product of the volume operators obeys

$$
(G_iG_aG_c)(L_bL_jL_d)=I\quad\text{or}\quad -I.
$$

The two volume operators each square to $-I$. They provide the same multiplication by an imaginary unit up to a choice of sign. The sign can change when we reverse the names of two axes.

### 1. Read whatever lasts

Consider the intersection of the images $T^m X$ over all depths $m$. A point in this intersection has predecessors arbitrarily far back. By compactness and nonexpansion, some increasing sequence of powers converges uniformly. Subtract the dates of two far-apart powers that are close as functions. On the intersection these differences of dates bring every point close to itself.

A further subsequence yields a projection $P$ onto the intersection. Lean checks that $PT=TP$ and

$$
d(Px,Py)=\lim_{m\to\infty}d(T^m x,T^m y).
$$

In particular $x$ and $Px$ become indistinguishable. The four protected expectations therefore agree on them. The [compact argument](../distinctions-lean/Distinctions/Observer/WitnessCore.lean) needs no matrices.

Now use the finite-dimensional space of linear readings. Its image in the space of all functions on preparations is closed under pointwise limits. Pulling questions back along the returning powers gives a [positive unital linear map](../distinctions-lean/Distinctions/Observer/WitnessDual.lean) $Q$ on questions, dual to $P$. The four protected questions are fixed by $Q$.

### 2. Force the joint test

Let $A,B$ be commuting sharp questions fixed by $Q$. The two positive matrices $(I+A)(I+B)$ and $(I+A)(I-B)$ add to $2(I+A)$. Their images have the same sum. On the minus sector of $A$ the sum vanishes. Positivity forces each image to vanish there separately. Repeat for the other sign of $A$. Subtraction now gives $Q(AB)=AB$.

Apply the [product argument](../distinctions-lean/Distinctions/Observer/WitnessSharp.lean) first to $G_i,L_b$ and then to $G_a,L_j$. The resulting products commute because switching them introduces two minus signs. Their product

$$
W=(G_iL_b)(G_aL_j)
$$

is itself sharp and fixed. The two sign preparations stay at distance at least one at every visit. A single fixed test at every intervening visit would be a stronger claim. The projection arose from arbitrarily late powers, and an earlier loss of distinguishability could never have been undone.

### 3. Count the signs

Conjugate $W$ by every $G_t$. Its sign changes at exactly $i$ and $a$. A listed term changes either nowhere or everywhere except one index $c$. If two terms have different sign patterns, their trace pairing equals its own negative and vanishes.

Unless one listed term matches on both sides, the two normalized sign sectors of $W$ agree on the full list. Matching requires the left labels to be exactly $i,a,c$, and the right labels exactly $b,j,d$. This [count](../distinctions-lean/Distinctions/Observer/WitnessTrace.lean) makes no prior finiteness assumption on the axis sets.

### 4. Remove a possible bias

A complication remains. The two relative orientations might coexist with unequal populations. The only listed term that can see $W$ is $H=G_cL_d$. The relative volume $C=WH$ commutes with every local axis. Requiring $C$ itself to survive would add a premise.

Instead prepare equal weight in the two sectors of $C$, normalizing each by its own rank. Call the resulting density $S$. Its expectation of $C$ is zero. The two states $S(I+W)$ and $S(I-W)$ then agree even on $H$, because their difference on that test is $2\operatorname{tr}(SC)=0$. They have trace one because conjugation by $G_i$ fixes $S$ and reverses $W$, giving $\operatorname{tr}(SW)=0$. They give opposite certain answers to $W$. The full-preparation assumption makes this reweighting legal.

[Balancing the sectors](../distinctions-lean/Distinctions/Observer/WitnessBalance.lean) · [Putting the argument together](../distinctions-lean/Distinctions/Observer/WitnessFour.lean)

## Can we drop one of the four?

Return to the two-axis example. Release the second owner's $X$ question. Let $C$ be that owner's $Z$ question and apply

$
R\longmapsto \tfrac12(R+CRC).
$

This operation keeps the two diagonal blocks of $R$ and clears its two off-diagonal blocks. Both questions on the first memory survive. So does $C$. The second owner's $X$ has zero expectation after one step, whatever its initial value.

Each surviving block is a real symmetric two-by-two matrix. Its three entries can be recovered from its trace and the readings of $Z$ and $X$ inside the block. The full report list supplies their sums and differences across the two blocks. Hence any two preparations agreeing on the list become identical on the first visit. Three protected questions leave room for two axes per owner.

For the formal example, take distance to be eight times the largest absolute entry of the difference. Deleting entries never increases that distance. Each entry of a sharp test has magnitude at most one, so the sixteen summands in the trace give the required bound. This metric can exceed one. Matching reports still force distance zero after a single step.

[The four matrices](../distinctions-lean/Distinctions/Observer/WitnessExample.lean) · [The block calculation](../distinctions-lean/Distinctions/Observer/WitnessDephase.lean) · [Compact experiment](../distinctions-lean/Distinctions/Observer/WitnessCompact.lean) · [Survival and erasure](../distinctions-lean/Distinctions/Observer/WitnessBoundary.lean)

## When does the list describe everything that lasts?

Now strengthen the duty to protect **every** single axis. If two projected matrices differ by a nonzero amount, diagonalize their difference. Its positive and negative parts have equal trace. Normalize each to a state. The new difference is a multiple of the old one, so every previously matching report still matches. The sign of the difference gives a perfect test, and the projected difference remains fixed.

Thus forbidding a hidden perfect bit also rules out an arbitrarily small hidden residual. The list identifies the projected matrix. When the matrix assignment is injective, two preparations agree on the list exactly when their distance tends to zero.

[Spectral split](../distinctions-lean/Distinctions/Observer/WitnessSplit.lean) · [Completeness theorem](../distinctions-lean/Distinctions/Observer/WitnessComplete.lean)

The axis count concerns the given family of memory questions. A derivation of three spatial dimensions would need a physical identification of all spatial directions with those questions. A restricted supply of preparations could also prevent the sign-sector experiment. Both issues matter for [what a working population can actually learn](Synthesis.md).
