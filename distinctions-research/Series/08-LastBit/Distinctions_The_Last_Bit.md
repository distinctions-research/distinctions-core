<!-- part RESEARCH NOTE   /   DECEMBER 2026 -->

# The last bit of a shared computation

**How much can we save by computing independent answers together? And can we ever realize the full saving?**

Imagine 201 people, each holding one private bit. Each wants the parity of a specified list of bits. One sender knows everything and can post a single message for everyone. Now repeat the experiment $n$ times. People can combine their own bits across all repetitions.

For the explicit list in §16, the shortest message that always works is exactly $117n+1$ bits. The first instance takes 118 bits. A thousand take 117,001. That last bit can be shared across as many instances as we like. It can never be removed.

> If we send only the limiting budget of 117 bits per instance, every protocol fails on at least one quarter of all inputs. This holds for every batch size, even with nonlinear computation.

### Which lengths can attain a limiting rate?

<!-- figure lengths -->

*Figure A.* Filled circles mark batches that need no extra bit. Each row is realized by one fixed binary task. The last two agree for the first four lengths. The point of divergence can be postponed beyond any computable bound in the task size.

For one task the only general restriction on the set of optimal lengths is closure under addition. Even with a supplied rate, a single bit of possible overhead and at most four ones in each row and column, there is no algorithm to decide if an optimal positive length exists.

*Notes.* Research note with proofs and reproducible finite checks. The results have not been formally verified. No claim of publication priority is intended.

<!-- page -->

## Guide to the results

### How much can pooling save?   /   §§1–7

With disjoint private inputs and binary linear requests, pooling across instances can reduce the exact communication cost by at most a factor of two. Two different tasks can attain that factor. Repeating one fixed task with unchanged ownership always leaves a gap when communication is required. The proof compares the entropy of a successful input with the information visible to each reader.

### Does a larger group improve imperfect answers?   /   §§8–12

For four readers, pairing instances solves the exact problem at all even lengths. When errors are allowed, the relevant quantity becomes the distribution of their total number. We prove the pairing conjecture in two explicit neighborhoods for every even batch and throughout the interval for two structured classes of rules. The general middle interval remains open.

### How varied can optimal lengths be?   /   §§13–15

A finite list of identities between linear maps can be enforced by a binary communication problem. This realizes every nonempty pattern of positive lengths closed under addition. For different task types, we give a construction prescribing which mixtures work and a graph example with an exact cost for every mixture.

### What if the optimum is never reached?   /   §§16–19

The 201-reader construction completes the classification. A quantitative argument converts its single bit of overhead into a lower bound on local group size. Encoding a finite group presentation makes the existence of an optimal batch undecidable. Even complete knowledge of two individual price functions can leave their joint attainability undecidable.

### How to read this note

Start at §1.1 for an eight-bit example. For the existence and undecidability results, read §1, then §§13–13.2 and §§16–19. For information inequalities, go from §1 to Part II. Section 20 lists the open problems and §21 describes the checks and references.

*Notes.* This continues *Computation in blocks*. We include the earlier examples, counting argument and fixed-group coding formula so the main results can be read independently.

<!-- page -->

<!-- part I   /   THE COST OF COMPOSITION -->

## 1. A model with one shared message

A task is a binary matrix $A$ with $D$ input columns and $d$ output rows. The sender sees $x\in\mathbb F_2^D$. Reader $i$ is asked for $(Ax)_i$, a parity of some of the inputs. In addition to the common broadcast, reader $i$ sees the raw bits at positions in $S_i$. Unless specified otherwise the $S_i$ are disjoint. They are fixed before any data arrive. No public or private auxiliary randomness is needed. All logarithms are binary.

For a batch of $n$ tasks, we distinguish two kinds of computation. The sender can always use the entire batch. The difference is at the receiving end.

| Model | What a reader can use to answer instance $j$ |
|---|---|
| Separate reads | Message and private data from $j$ |
| Pooled reads | Message and all its private data |
| Groups of size at most $w$ | Message and its data within the group of $j$ |

The last row uses one publicly fixed partition of the instances for all readers. The exact price is the smallest fixed message length that always works. We write $B_n$ for the pooled price on identical copies with the same ownership. Unless a statement specifically restricts a code, it allows arbitrary nonlinear encoding and decoding.

### Why the sender alone cannot explain the saving

At a fixed message, all readers are simply running local functions. Under separate reads the set of inputs where every answer is right is a Cartesian product across instances. With pooling, the same set can enforce equations between instances. The first example makes the difference visible with just eight input bits.

For each $A$ let $\ell$ be the smallest binary rank of $A+L$ where row $i$ of $L$ uses only $S_i$. Sending a basis for the residual and adding the local correction costs $\ell$ bits. When each reader has at most one private bit this is also the exact one-copy price. Its local rule at a forced message is affine, so the successful inputs solve a system of rank at least $\ell$. Each message covers at most $2^{D-\ell}$ inputs.

<!-- page -->

## 1.1. The first saving

Take four readers with one input bit each. The diagonal is known locally. The requested answers and the identity behind the code are

$$
J=\begin{pmatrix}
1&1&1&1\\
1&1&1&0\\
1&0&1&1\\
1&1&0&1
\end{pmatrix},\qquad J^2=J+I.
$$

Of the 16 possible binary diagonal corrections, seven give rank three and nine give rank four. Thus separate reads cost $3n$ bits, even with a joint sender, by the product argument in §1.

On a pair $x,y$ send $M=Jx+y$. The readers recover both answers using

$$
Jx=M+y,\qquad Jy=JM+M+x+y.
$$

Only $M$ is public. Each reader can form its own entry of $JM$ from these public bits. All uses of the private inputs in the decoding formulas are coordinatewise.

<!-- figure batch -->

*Figure 1.* Exact costs in bits. The four readers can reach two bits per instance in an even batch. An odd batch costs one additional bit in total. The upper bound pairs instances and handles the last one separately.

### Why pooling more cannot remove the odd penalty

Every two-by-two cut between a pair of readers and the opposite pair is invertible. At a fixed message a successful input is determined by any two private words, hence there are at most $2^{2n}$ successes. If $2n$ bits suffice, some message attains this count. Section 11.1, applied with zero deficit, proves that equality forces a binary linear operator $H$ on $n$ bits with $H^2+H+I=0$. Its nonzero orbits all have size three, requiring $3\mid 2^n-1$. Thus $n$ must be even.

*Notes.* This example and its exact price appeared in the preceding note. Here it leads to the positive-error analysis of Part III and to the general question of which lengths can achieve a limiting rate in Part IV.

<!-- page -->

## 2. How large can the saving be?

**Theorem.** For disjoint private input sets the exact pooled price is always at least half the separate price. This includes arbitrary mixtures of binary linear tasks, different ownership in each instance and optimization over all such assignments. The factor is sharp. For one fixed nontrivial task with the same assignment at every repetition, there is a strictly positive gap above half, even in the limit.

The universal lower bound is proved in §5.2 and the strict inequality in §6. There are two different ways of reaching the boundary.

### Exact equality with different tasks

Two readers have bits $a,b$ in the first task and $c,d$ in the second. They want $(a+b,b)$ and $(c,c+d)$, respectively. With separate reads each task needs one bit. With pooled reads send $b+c$. The first reader knows $c$ and the second knows $b$. One bit suffices and zero cannot work. Neither of these tasks gains anything by repeating itself. The ownership here is fixed by index.

### Approaching equality with one task

For even $d$, conjugate a direct sum of $d/2$ copies of $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ by a uniform invertible binary matrix. Call the result $J$. The identity $J^2=J+I$ still gives a $d$-bit protocol for two instances with natural ownership. We show that for some such matrices the separate price is at least $n(d-o(d))$ even under free reassignment.

Suppose $k$ pairs $(x_i,y_i)$ are prescribed and all $2k$ vectors are independent. Then

$$
\Pr[Jx_i=y_i\text{ for all }i]
=\prod_{i=0}^{k-1}(2^d-2^{2i+1})^{-1}\le4\cdot 2^{-dk}.
$$

The span of the earlier pairs is invariant. In the quotient $J$ has no nonzero fixed or killed vector. The next image is therefore outside the enlarged span including its input, and conjugation symmetry makes it uniform there. Factoring out $2^d$ gives the bound since the remaining product is at least $(1-1/2)(1-1/8-1/32-\cdots)>1/4$.

<!-- page -->

## 2.1. Uniformity over assignments

Fix any wiring and one collection of local tables. Ignore readers with more than $T$ inputs, losing at most $d/T$ answers. Let $Z$ count inputs on which every retained answer is correct. Count ordered $k$-tuples of such inputs with independent input-image pairs as in §2. Before choosing $J$ there are at most $2^{dk}$ input tuples and, per tuple, at most $2^{dk/T}$ image tuples allowed by the tables. The expected count is at most $4\cdot 2^{dk/T}$.

If $Z\ge2^{2k}$, there are at least $(Z/2)^k$ such tuples. After $i<k$ choices the invariant span excludes only $2^{2i}$ possibilities. Any further input outside the span gives two new independent vectors by the quotient argument.

### One estimate for every protocol

There are at most $(d+1)^d2^{d2^T}$ wirings and retained tables to check. Markov's inequality and a union bound give, except with probability $2^{-d}$, simultaneously

$$
\log\max(1,Z)
\le 2k+1+d/T+
\frac{d\log(d+1)+d\,2^T+d+2}{k}=o(d)
$$

for $T=\lfloor(\log\log d)/2\rfloor$ and $k=\lceil\sqrt{d\log d}\rceil$. Each separate-read message succeeds on at most $2^{n\,o(d)}$ of the $2^{nd}$ possible inputs. Together with the paired protocol this proves sharpness along a sequence of tasks.

With expected error fraction $\rho\le1/2$, §5.4 therefore yields the following bound for any pooled protocol on these matrices, even with different ownership in each instance.

$$
b\ge \tfrac12 nd\big(1-h(\rho)-o(1)\big)
$$

Here $h$ is the binary entropy function, with $h(0)=0$. The comparison is with separate linear ranks, which are at least $d-o(d)$ per instance. This argument uses a single-instance count and an entropy inequality. It does not require a common cut of high rank across all assignments.

*Notes.* The random quadratic family and counting argument are included from the previous note to make the sharpness claim self-contained.

<!-- page -->

## 3. One message as a counting problem

Fix the tasks and all the ownership sets in a batch. A list $f$ of local rules is what the readers run at one forced message. Write $w_f(x)$ for the number of wrong answers. Use independent uniform input bits for the counts below and put $p_e=\max_f\Pr[w_f(X)\le e]$. With $M$ available messages the maximum probability of at most $e$ errors lies between

$$
1-(1-p_e)^M\quad\text{and}\quad\min\{1,Mp_e\}.
$$

The upper bound is a union bound. For the other, take an optimal list and translate its input by $a$. Each reader translates its private data and adds back its requested part of the linear image of $a$. This translates the successful set and preserves all rules about which inputs a reader can use. With $M$ independent uniform translations, every input is missed with probability $(1-p_e)^M$. The sender can select a covering list whenever there is one.

For a batch of $D_*$ total input bits even worst-case coverage follows when $M\ge (1+D_*\ln 2)/p_e$, because the expected number missed is then less than one.

### Passing from a block to a rate

For identical instances, let $p^{(n)}_0$ use unrestricted local pooling within a block of length $n$. Repeating a list gives supermultiplicativity. Concatenating exact protocols gives subadditivity. The preceding estimates imply

$$
\lim_{n\to\infty} B_n/n
=\inf_n B_n/n=\inf_n -\frac1n\log p^{(n)}_0 .
$$

Indeed, to see the limit of a subadditive sequence divided by $n$, divide into copies of any fixed length and a bounded remainder. The covering overhead in bits is $O(\log(2+nD))$. If all readers are restricted to one common partition into groups of size at most $w$, the same proof gives the minimum of $-j^{-1}\log p^{(j)}_0$ for $1\le j\le w$, since the successful sets at one message multiply across groups.

> A one-bit penalty at each finite length alone need not force any penalty in the rate under bounded local reads. To prove that stronger result we will control the size of every single-message set in §17.

<!-- page -->

## 4. What changes when errors are allowed?

Let $Z_j(z)=\max_f\mathbb E z^{w_f(X)}$ for a block of length $j$ with pooling inside it, $0\le z\le1$, using $0^0=1$. Write $\Delta$ for the allowed number of errors per instance on average across a long batch. For groups of exactly $j$ instances, the limiting number of bits per instance is

$$
R_j(\Delta)=\sup_{s\ge0}\left\{-s\Delta-\frac1j\log Z_j(2^{-s})\right\}.
$$

This formula holds both for expected errors on uniform inputs and for a hard bound on the total number of errors on every input. It allows one encoder across all the groups.

### Proof of the formula

A fixed message over $m$ groups succeeds within the budget with probability at most $2^{smj\Delta}Z_j(2^{-s})^m$ by exponential Markov. For expected error, given the actual message compare the input law to the distribution proportional to $2^{-s\sum w_f}$ for those tables. Nonnegative relative entropy bounds conditional input entropy by $mjD+m\log Z_j+smj\Delta$ after averaging over messages. Both converses follow.

At zero error use §3. Otherwise, when the maximizing $s$ is positive, the means of $w_f$ under the maximizing tilted laws bracket $j\Delta$. This follows by differentiating the active log sums on each side of the maximum. The objective tends to minus infinity, since some table succeeds at zero. At $s=0$ choose a minimum-mean table whose mean is at most $j\Delta$.

Use at most two such tables in proportions giving mean at most $j\Delta$, with equality at positive $s$. Round toward the smaller mean. Within each group of identical tables round the tilted frequencies down, assigning leftover counts to a least-error input. By the multinomial formula, the fraction of inputs of these types is $2^{-mjR_j(\Delta)+o(m)}$. Indeed for an active law $Q\propto 2^{-s w_f}$ its entropy is $jD+\log Z_j+s\mathbb E_Q w_f$. Apply the translation cover of §3.

<!-- page -->

## 4.1. Why the unresolved interval matters

The unrestricted distortion rate is the infimum of the $R_j(\Delta)$ over positive integers $j$. Any long unrestricted code is a candidate for repetition at its own length. Conversely any fixed block scheme can be repeated, handling a bounded remainder exactly.

For the four-reader example in §1.1, finite maximization gives

$$
Z_1(z)=\frac{2+2z+6z^2+6z^3}{16},\qquad
Z_2(z)=\frac{P(z)}{16},\qquad
P(z)=1+3z^3+7z^4+4z^5+z^7 .
$$

The first follows by checking unary rules. The previous note used integer enumeration for the second. Its certificate is included here. For each table collection count the total of $\binom ck$ over inputs, where $c$ is the number of correct bits. The paired rule simultaneously maximizes all nine totals. Expand $z^{8-c}$ as $\sum_k\binom ck z^{8-k}(1-z)^k$.

### One precise conjecture

For all even $n$ is $Z_n(z)=Z_2(z)^{n/2}$ on the entire unit interval? The lower bound holds by pairing. Equality would give $R_n=R_2$ for every even $n$ and would settle the unrestricted curve, since doubling any odd block lets it compete at an even length.

Part III proves equality near both endpoints for every fixed even $n$. It also settles entire classes of local tables for all $z$. The neighborhoods shrink with $n$. Fixing a small positive distortion and passing to unlimited block lengths is a different statement.

### A way to certify a strict improvement

One list with $\mathbb E z^{w_f}>Z_2(z)^{n/2}$ at $0<z<1$ would suffice. For its tilted input law $Q$ take $\Delta=\mathbb E_Q w_f/n$. The type argument in §4 bounds its rate by $D-H(Q)/n$, strictly below the paired lower bound at the same $s=-\log z$. Thus a single violation would translate into an operational saving.

<!-- page -->

<!-- part II   /   THE FACTOR OF TWO -->

## 5. A universal limit with repeated ownership

Take any binary matrix $A$ with $d$ output rows. Fix an assignment and repeat it for $n$ independent copies. Reader $i$ can process all its private data together. Write $\ell$ for the minimum binary rank of $A+L$ over matrices $L$ whose row $i$ uses only inputs owned by $i$.

**Theorem.** With $b$ broadcast bits and arbitrary nonlinear coding, the probability of exact success under uniform inputs is at most

$$
\min\{1,2^{b-n\lceil\ell/2\rceil}\}.
$$

Thus pooling saves at most a factor of two compared to separate reads under the same assignment. The bound also holds when optimizing over repeated assignments. Indeed a separate protocol can always send $n\ell$ bits by transmitting a basis of each residual map and adding the local corrections. The examples in §2 approach the factor two.

### Building a space of corrections

Let $e_i$ be output unit $i$. Let $V_i$ be the span of the columns owned by reader $i$. A space $R$ is sufficient if

$$
V_i\subseteq R+\langle e_i\rangle\qquad\text{for every }i.
$$

This condition means we can correct each owned column at its owner's position to put it in $R$. Hence the smallest dimension of a sufficient space is $\ell$. Include unassigned inputs as a separate group with unit vector replaced by zero, so those columns must already belong to $R$.

Start with $R=0$. While any group violates the condition, select it, put $P=R+\langle e_i\rangle$, and define

$$
r_i=\dim(P+V_i)-\dim P.
$$

Replace $R$ by $P+V_i$. The selected group never needs to be chosen again. Since $r_i\ge1$, the dimension increases by at most $r_i+1\le 2r_i$. Consequently the sum $q$ of the selected $r_i$ satisfies $2q\ge\ell$. Every selection order works. The next page proves the stronger success bound with $q$ in place of $\lceil\ell/2\rceil$.

<!-- page -->

## 5.1. Why nonlinear local decisions cannot erase the gains

Represent the batch input $X$ with one column per instance. At a fixed message let $f_i(X_i)$ be reader $i$'s word of $n$ guesses based on its private input rows $X_i$. Write $A_i$ for the corresponding columns of $A$. The error array is a sum of independent random arrays

$$
AX+\widehat Y=\sum_i G_i,\qquad G_i=A_i X_i+ e_i f_i(X_i).
$$

Here the message is forced, so private data remain independent across owners. The second summand is an outer product. An unassigned group makes no guesses.

Add the selected groups in the order of §5. Before each step every column of the partial sum $Z$ lies in the old $R$. Modulo $P$ the new contribution is just $A_i X_i$, because $P$ contains the local correction direction. Each column of this projection is uniform on a space of dimension $r_i$, independently over the $n$ instances.

For any desired array $y$, condition on $G_i$. The event $Z+G_i=y$ requires $G_i$ and $y$ to agree modulo $P$ in every column. This has probability at most $2^{-nr_i}$. By independence,

$$
\max_y\Pr[Z+G_i=y]\le 2^{-nr_i}\max_z\Pr[Z=z].
$$

The remaining independent contributions cannot increase the maximal probability of any one value. Thus every error array has probability at most $2^{-nq}$ at this forced message.

### Allowing some errors

For any allowed set $\mathcal E$ of error arrays, union over its elements and over the $2^b$ message values. The success probability is at most

$$
\min\{1,2^{b-nq}|\mathcal E|\}.
$$

In particular at most $e$ errors allow $\sum_{j=0}^e\binom{nd}{j}$ possibilities. One may also restrict to any subset of output rows, keeping all original owner groups but projecting their unit vectors along with the target. Recompute $q$ for that projection and count only distinct projected errors. The projected protocol has the same broadcast, so every such bound applies.

<!-- page -->

## 5.2. The factor of two holds for arbitrary ownership

The assignments may now differ across instances. Even the matrices may differ. Let instance $j$ have matrix $A^j$, input length $D_j$ and the same reader names as the others. Let $\ell_j$ be its minimum residual rank from §5 for its own assignment. Write $D_*=\sum_j D_j$.

**Theorem.** With pooled reads and $b$ broadcast bits, the probability of exact success under independent uniform inputs is at most

$$
\min\{1,2^{b-\frac12\sum_j\ell_j}\}.
$$

In particular, after optimizing all assignments and allowing nonlinear processing, the exact pooled price is at least half the exact separate price. Take the assignments from the pooled protocol. Separate readers can use those same assignments with $\sum_j\ell_j$ broadcast bits. The proof of §5 gave a stronger integer rounding in the repeated case.

### The entropy principle

We use the classical entropy form of the Brascamp–Lieb inequality for linear projections on finite groups. Here is a short proof of the version we need. For fixed binary linear maps $\pi_i$ on a common finite-dimensional vector space and a random vector $X$ on that space, put

$$
F(X)=2H(X)-\sum_i H(\pi_i X).
$$

The maximum of $F$ over all input laws is attained by a uniform law on a subspace.

Choose a maximizing law with largest entropy, possible by compactness. Let $Y$ be an independent copy and $Z=X+Y$. By the chain rule,

$$
2F(X)\le F(Z)+\sum_z\Pr[Z=z]F(X\mid Z=z).
$$

Indeed $(X,Y)$ and $(X,Z)$ determine each other, and $H(\pi_i X\mid\pi_i Z)\ge H(\pi_i X\mid Z)$. Each term on the right before averaging is bounded by the maximum. Thus $Z$ also maximizes $F$. The tie-break forces $H(Z)=H(X)=H(Z\mid Y)$, so $Z$ is independent of $Y$. All translates of the law of $X$ by support points are equal. Translating one support point to zero therefore gives a law invariant under its support, uniform on the subspace generated by that support. Translation preserves $F$.

<!-- page -->

## 5.3. The right projection includes both input and answer

In one instance, temporarily suppress its index. Define the linear transcript

$$
\pi_i x=(x_{S_i},(Ax)_i).
$$

For unassigned inputs add an auxiliary reader owning them with requested answer zero. All private sets now partition the input coordinates.

On a subspace $L$ of dimension $k$, write $h_i$ for the dimension of the projection onto $S_i$. Then $\dim\pi_i L=h_i+r_i$, where $r_i$ is zero or one. If $r_i=0$, the answer is a linear function of the private input on $L$. Extend that function to all private inputs by completing a basis. Correct every such row with its local linear function and leave the others unchanged.

The resulting map has rank at most $\sum_i r_i$ on $L$ and at most $D-k+\sum_i r_i$ everywhere. Also $\sum_i h_i\ge k$ since the private inputs together determine the input. Hence

$$
2k-\sum_i\dim\pi_i L\le k-\sum_i r_i\le D-\ell.
$$

A uniform law on $L$ gives these dimensions as entropies. By §5.2, every input law satisfies $F(X)\le D-\ell$.

### Combining instances before decoding

For an arbitrary joint law of the batch $X=(X^1,\ldots,X^n)$, collect each reader's transcripts as $\Pi_i X=(\pi_i^j X^j)_{j=1}^n$. Chain rule gives

$$
2H(X)-\sum_i H(\Pi_i X)
\le\sum_j\left(2H(X^j\mid X^{<j})
-\sum_i H(\pi_i^j X^j\mid X^{<j})\right)
\le D_*-\sum_j\ell_j.
$$

Conditioning on all earlier inputs reveals at least as much as conditioning only on the earlier transcripts at that reader. The second inequality applies the single-instance bound to each conditional law.

Take $X$ uniform on a nonempty set of inputs answered correctly at one forced message. Each reader's transcript is determined by its private data. Thus $\sum_i H(\Pi_i X)\le D_*$ and $H(X)\le D_*-\tfrac12\sum_j\ell_j$. A union over messages proves §5.2.

<!-- page -->

## 5.4. Wrong answers cost half as much in the exponent

Let $N$ be the total number of requested output bits, excluding auxiliary readers. Let $0\le\rho\le1/2$ and write $h$ for binary entropy. For independent uniform inputs and an arbitrary $b$-bit pooled protocol,

$$
\Pr[\text{at most }\rho N\text{ wrong answers}]
\le\min\left\{1,2^{b-\frac12(\sum_j\ell_j-Nh(\rho))}\right\}.
$$

If only the expected number of wrong answers is required to be at most $\rho N$, then

$$
b\ge\tfrac12\left(\sum_j\ell_j-Nh(\rho)\right).
$$

### How the error enters the transcript

For one forced message take $X$ uniform on the nonempty set meeting the error budget. Let $E_i$ be the word of errors at reader $i$. Its private data and $E_i$ determine the true answers, so

$$
\sum_i H(\Pi_i X)\le D_*+\sum_i H(E_i)
\le D_*+Nh(\rho).
$$

The last step uses subadditivity over the bits, concavity of binary entropy and the bound on the mean number of errors. Insert this estimate in §5.3. The coefficient two on $H(X)$ divides the error term by two along with the rank term. Count the inputs and take the union over messages.

For the expected-error statement use the original uniform input and condition on the actual message $M$. Average §5.3 over the conditional laws. The conditional transcript entropies sum to at most $D_*+Nh(\rho)$ by the same argument with $\sum_i H(E_i\mid M)\le\sum_i H(E_i)$. Finally $H(X\mid M)\ge D_*-b$.

For the matrices of §2, each $\ell_j\ge d-o(d)$ under every assignment, since linear codes are included in that lower bound. Thus the pooled expected-error bound of §2.1 holds even if all assignments are optimized separately, with a remainder $n\,o(d)$.

<!-- page -->

## 6. A fixed nontrivial task stays above half

**Theorem.** Repeat one binary task with a fixed disjoint assignment and one output bit per reader. If its scalar residual rank is $\ell>0$, then for every $n$, every forced message succeeds under uniform inputs with probability at most

$$
2^{-n(\ell/2+1/4)}.
$$

In particular $B_n/n\ge \ell/2+1/4$. For odd $\ell$ the rounding in §5 improves the extra quarter bit to half a bit. Since separate reads cost at most $\ell$ per copy, the saving factor is at most $4\ell/(2\ell+1)$. The family of §2 shows why a bound uniform in the size of the task must still allow ratios approaching two.

### First remove the local answers

A reader whose answer depends only on its own inputs needs no broadcast. Delete its row and retain its inputs as unassigned. This does not change the optimal price, maximal success probability or residual rank. In the original task the omitted reader can always answer correctly, and its row can be corrected to zero.

Suppose the remaining unassigned columns have rank $r>0$. Start the argument of §5 with this group. Its dimension gain is $r$ at probability cost $r$, since there is no correction direction. Every later gain still costs at least half its dimension. Hence $2q\ge\ell+r$, which proves the claim.

### If every input has a remaining owner

Discard any unassigned zero columns, which cannot affect success. Let $d$ now denote the number of remaining rows. Correct each column at its owner to have even parity. Thus $\ell\le d-1$. Each remaining reader needs information beyond its own inputs. For the full space $V=\mathbb F_2^D$ this gives

$$
F(V)=2D-\sum_i\dim\pi_i V=D-d<D-\ell.
$$

Here $F(L)$ denotes §5.2's entropy expression on a uniform subspace. If its maximum is less than $D-\ell$, it is at most $D-\ell-1$ by integrality, and §5.3 already gives the desired improvement. The remaining case has a proper maximizing subspace. We exploit the information lost outside it.

<!-- page -->

## 6.1. The missing information has a cost

Choose a maximizing subspace $L$ of largest dimension, with $F(L)=D-\ell$. Write $k=D-\dim L$. Equality in §5.3 implies that $L$ is the product of its private projections, since their dimensions sum to $\dim L$. Also $1\le k\le\ell$.

On $V/L$ use the induced maps $\bar\pi_i$ into the quotients by $\pi_i L$. Every nonzero subspace $W/L$ has

$$
2\dim(W/L)-\sum_i\dim\bar\pi_i(W/L)
=F(W)-F(L)\le-1.
$$

Choose a reader $j$ whose private projection loses $t\ge1$ dimensions on $L$. Its quotient transcript has dimension at most $t+1$, since there is just one answer bit. Reduce the weight of this transcript in the sum from one to $1-1/(t+1)$. The expression is still nonpositive on every quotient subspace, including zero. The doubling proof in §5.2 works for any nonnegative weights on transcript entropies.

### Combining the two spaces

Let $X$ be uniform on a successful set at one message. Put $Y=X\bmod L^n$. Let $h$ be the entropy of reader $j$'s quotient private inputs, the images of its local data modulo the private projection of $L$. Its quotient transcript has entropy at least $h$. The weighted bound on the quotient, combined across copies, yields

$$
2H(X)-\sum_i H(\Pi_i X)\le n(D-\ell)-h/(t+1).
$$

Indeed the quotient part contributes at most $-h/(t+1)$ after restoring the weight. For the rest condition on all of $Y$, which can only increase the upper bound compared to conditioning each transcript on its own quotient. The resulting laws are on translates of $L^n$, contributing at most $nF(L)$.

At a successful input every transcript is determined by private data. At reader $j$ those data have entropy at most their nominal size minus $nt-h$, by first specifying their quotient. Thus

$$
2H(X)\le 2nD-n\ell-h/(t+1)-(nt-h)
\le 2nD-n\ell-n/2,
$$

using $h\le nt$ and $t\ge1$. This proves §6.

<!-- page -->

## 7. More than one reader per input

Suppose now that each input bit can be known by at most $a$ readers, where $a\ge1$. Each reader may request a vector of linear answers. Define $\ell_j$ by minimizing the residual rank over all linear corrections available to the respective readers in instance $j$.

**Theorem.** For arbitrary pooled local rules and any such batch, the exact price is at least $\sum_j\ell_j/(a+1)$. In the bounds of §5.4 the denominator two becomes $a+1$. This is a guarantee for overlapping private inputs. We have not established sharpness for $a>1$.

### Proof by counting the same coordinates

Add auxiliary readers with zero requests to make every input known exactly $a$ times. On a subspace of dimension $k$ choose $k$ coordinate positions that index the points injectively. These coordinate functionals are independent there. Counting their occurrences gives $\sum h_i\ge ak$ for the private projection dimensions.

As before let $r_i$ be the extra dimension from the requested outputs in the transcript. This time $r_i$ may exceed one. Choose a linear section of the private projection on the subspace, predict the outputs of that representative, and extend linearly to all private data. On the subspace the residual values for reader $i$ then lie in the image of the kernel of its private projection, of dimension $r_i$. This gives

$$
\ell_j\le D_j-k+\sum_i r_i,\qquad
(a+1)k-\sum_i(h_i+r_i)\le D_j-\ell_j .
$$

Use coefficient $a+1$ in §5.2. Across all instances the total private entropy is at most $aD_*$. Correctness makes this also an upper bound on transcript entropy at a fixed message, with the same additional error term as in §5.4 when needed. The conclusions follow.

> The factor two is a consequence of disjoint information and linear demands. It persists for whole vectors of answers per reader. The stricter estimate of §6 was proved for a single answer bit per reader.

<!-- page -->

<!-- part III   /   POOLED READS -->

## 8. The first informative coefficient

Use the four-reader task with the fixed assignment in §1.1. Reader $i$ sees its own uniform independent $n$-bit word $X_i$. Absorb the diagonal terms into each local prediction table. With one forced message the four error words are

$$
\begin{aligned}
E_1&=X_2+X_3+X_4+f_1(X_1),\\
E_i&=X_1+X_{\sigma^{-1}i}+f_i(X_i),\quad i=2,3,4,
\end{aligned}
$$

where $\sigma$ cycles $2\to4\to3\to2$. Addition is binary. Each table can be any map on words. Let $w$ count all error bits, $0\le z\le1$ and $t=(1-z)/(1+z)$. Normalize by

$$
\Phi(t)=\mathbb E\prod_{i,a}(1+t(-1)^{E_{ia}})
=\left(\frac2{1+z}\right)^{4n}\mathbb E z^w .
$$

**Theorem.** The coefficients in degrees one and two vanish. The cubic coefficient is at most $3n/2$. For even $n$, every table collection attaining the cubic bound satisfies, throughout $0\le t\le1$,

$$
\Phi(t)\le P(t)^{n/2},\quad
P(t)=1+3t^3+7t^4+4t^5+t^7.
$$

Equality is attainable by pairing the positions and using the same table $H(u,v)=(u+v,u)$ on each pair at every reader. For **each fixed even batch size**, pairing therefore maximizes the transform on some interval up to $z=1$. There are only finitely many collections below the cubic bound, and each loses at degree three. This argument gives no uniform interval as $n$ grows.

### The missing reader

Every pair of error words is uniform on all word pairs. Fixing their own inputs leaves an invertible two-by-two cut on the other inputs, as direct inspection shows. This proves the first two vanishings. A contributing cubic must involve three readers. Omitting reader 1 would leave an odd number of signs on $X_1$, with zero mean. Omitting any other reader forces the two positions where that reader contributes to agree.

<!-- page -->

## 9. When every possible triple counts

Let $F_{ia}=(-1)^{f_i(X_i)_a}$, and let $\widehat F_{ia}(u)$ denote its mean against the sign $(-1)^{u\cdot X_i}$. With coordinate vectors $e_a$ and $v=e_a+e_b$, the contributing positions must be $(1,a),(i,a),(\sigma i,b)$. Independence gives cubic coefficient

$$
\sum_{i=2}^4\sum_{a,b}
\widehat F_{1a}(v)\widehat F_{ia}(v)\widehat F_{\sigma i,b}(e_a).
$$

Bound the first factor in magnitude by one and the remaining product by half the sum of squares. For each row $(i,a)$ with $i\ne1$, the two roles use distinct frequencies, respectively zero or weight two, and weight one. Parseval gives the bound $3n/2$.

### Equality gives a matching

Where either of the last two factors is nonzero, equality forces both magnitudes equal and the first magnitude one. Hence at a fixed $a$ at most one destination $b=\phi(a)$ can occur. Every row of readers 2–4 has all its mass on the counted frequencies. Its even part is at most one character times a coefficient, and its odd part is a sum of singleton characters. Since the square is one, the product of those parts vanishes. A nonzero even part is nowhere zero. A purely odd linear sign has just one term by squaring. Thus each row is a signed character.

The resulting edges $(i,a)\to(\sigma i,\phi(a))$ match all $3n$ positions. A tail uses the even frequency $v$, a head the singleton $e_a$. Each matched triple of error bits has constant sum zero by positive sign.

Write $S_a$ for the tail readers at $a$. If $|S_a|=3$, its destination is entirely heads. Remove this isolated pair. Every remaining position in time needs incoming edges from at least one time and can point to at most one. Thus these times form directed cycles, with $S_{\phi(a)}$ the complement of $\sigma S_a$. Sizes alternate one and two. Closure also forces a multiple of three steps since $\sigma$ cycles the three readers.

<!-- page -->

## 10. Comparing all components

For affine error words, a constant shift can only decrease $\Phi$. Expand the product. Each subset of positions contributes zero unless its linear forms sum to zero, in which case it contributes its power of $t$ with a possible sign. The centered system takes every positive sign.

### Isolated pairs

On such a pair the last three tables have linear part $H(u,v)=(u+v,u)$. The first reader's head-time prediction can still be nonlinear and can involve all times. Condition on the entire $X_1$. Translate the other three input pairs by $HX_1$ on this pair. Since $H+H^2=I$, this removes the first input from their errors. The conditional error law is now a shift of the same centered law as when all four tables use $H$.

For that law, $E_1,E_2$ range freely over the four possible words each. Substituting into §8 gives

$$
E_3=E_1+H^2E_2,\qquad E_4=H(E_1+E_2).
$$

Summing the product in §8 over these sixteen equally likely choices gives $P(t)$. Conditional on $X_1$, isolated pairs are independent of one another and of all cycles. Replace each conditional contribution by its upper bound $P(t)$ before averaging. This leaves the unconditional cycle contributions, independent across cycles since all their rows use only their own times.

### Cycles

The matched triples give all linear dependencies on a cycle, as shown next. Each tail time with one outgoing edge then contributes $1+t^3$. Where there are two edges, selecting both triples cancels the common first-reader position and leaves four positions. The factor is $1+2t^3+t^4$. Different such groups have disjoint supports because of the matching.

Thus per two times the cycle factor is

$$
(1+t^3)(1+2t^3+t^4)=P(t)-6t^4-4t^5+2t^6.
$$

This is strictly smaller than $P(t)$ for $0<t\le1$. The only remaining issue is to rule out additional dependencies.

<!-- page -->

## 10.1. Independence of the remaining rows

Index the cycle times consecutively, so that $\phi(a)=a+1$, with indices taken cyclically. Use each matched relation to eliminate its head, leaving the first reader and all tails. Suppose their linear parts satisfy a dependence with coefficients $\lambda_a$ for reader 1 and $\mu_{i,a}$ for tails. Write $\mu_{i,a}=0$ when $i\notin S_a$.

The local linear form for each remaining row sums its reader’s input bits at $a$ and $a+1$. Collecting the coefficients of $X_{1a}$ and $X_{ia}$ respectively gives

$$
\begin{aligned}
0&=\lambda_a+\lambda_{a-1}+\sum_i\mu_{i,a},\\
0&=\lambda_a+\mu_{i,a}+\mu_{i,a-1}+\mu_{\sigma i,a}.
\end{aligned}
$$

### Three times suffice

Take any time $a$ with $S_a=\{s\}$. The adjacent tail sets are

$$
S_{a-1}=\{s,\sigma s\},\qquad
S_{a+1}=\{s,\sigma^2s\}.
$$

At time $a$, the second equation for $i=\sigma^2s$ gives $\lambda_a=\mu_{s,a}$. The first then gives $\lambda_{a-1}=0$. Since this holds at every singleton time, every doubleton time has zero first-reader coefficient.

Now apply the second equation at $a+1$. Taking $i=\sigma s$ first gives $\mu_{\sigma^2s,a+1}=0$. Taking $i=\sigma^2s$ gives $\mu_{s,a+1}=0$. Taking $i=s$ gives $\mu_{s,a}=0$. Thus $\lambda_a=0$ too. These steps exhaust all coefficients.

The remaining linear forms are independent. Every eliminated head used a different matched relation, so those relations freely generate all dependencies. This completes the comparison.

*Scope.* The result applies to arbitrary local truth tables of maximum cubic coefficient. A counterexample to pairing at a positive tilt would have to give up some cubic mass to gain more at higher orders.

<!-- page -->

## 10.2. A quantitative interval for every batch

**Theorem.** For every even $n$ the pairing inequality holds for all tables whenever $0\le t\le10^{-12}n^{-2}$. This conservative interval comes from rounding a nearly optimal cubic coefficient.

Write $C_k$ for the coefficients of $\Phi$ and $D=3n/2-C_3$. Suppose $0<D<10^{-7}$. For an edge term $\zeta xy$ of §9 in the displayed factor order, let

$$
d_e=x^2+y^2-2\zeta xy.
$$

The sum of the $d_e$ plus all uncounted squared Fourier mass of readers 2–4 equals $2D$. Each $d_e$ bounds both $(|x|-|y|)^2$ and $(1-|\zeta|)(x^2+y^2)$ from above. Keep only edges with $|\zeta|\ge3/4$. Since $2(3/4)^2>1$, each time has at most one possible destination. Across all rows of readers 2–4 the total mass outside the kept frequencies is at most $8D$.

### One large coefficient per row

Project a sign row $F$ onto these frequencies and call the projection $g$. Its residual $r=\|F-g\|_2^2$ satisfies

$$
\|g^2-1\|_1\le 2\sqrt r,\qquad
\|g^2-1\|_2\le162\sqrt r .
$$

The first bound is Cauchy–Schwarz. For the second, every polynomial $Q$ of degree at most four in fair signs satisfies $\|Q\|_2\le81\|Q\|_1$. Indeed a degree-$j$ polynomial satisfies $\|Q\|_4\le3^{j/2}\|Q\|_2$. Write $Q=U+xV$ in the last sign. Expanding the fourth moment and using Cauchy gives $\|Q\|_4^2\le\|U\|_4^2+3\|V\|_4^2$, proving the estimate by induction. Now apply $\|Q\|_2^3\le\|Q\|_1\|Q\|_4^2$ and use that $g$ has degree at most two.

<!-- page -->

## 10.3. Rounding and a coefficient estimate

Unordered pairs of different kept frequencies have distinct sums. A pair of singletons gives weight two. Sums involving the unique possible even frequency are odd and distinct. Thus, for $M=\max|\widehat g|$,

$$
26244r\ge\operatorname{Var}(g^2)
=2\left((1-r)^2-\sum_u\widehat g(u)^4\right)
\ge2(1-r)(1-r-M^2).
$$

Since $r<1/2$, we have $1-M^2\le26245r$. Summing gives total loss at most $210000D$. Each dominant magnitude exceeds $0.98$. Its edge partner differs in magnitude by at most $\sqrt{2D}$ and must also dominate its row. The triple sign is positive, since otherwise $d_e$ exceeds $2D$.

Round each such row to its signed dominant character. On reader 1 round just the rows needed by these edges to the corresponding signed characters. They agree on the choice by uniqueness of the kept destination. For these reader 1 rows the total loss $\sum(1-|\zeta|)$ is at most $2D$ since $x^2+y^2>1$ on matched edges. The rounded system attains cubic equality. A correlation $c$ with a sign means disagreement probability $(1-c)/2$. So the sum $L$ of the row change probabilities satisfies $L\le110000D$.

### All degrees, arbitrary tables

For an output mask $u_i$ of size $r_i$ put $G_i=(-1)^{u_i\cdot f_i(X_i)}$. Let $v_i$ be the input mask on reader $i$ from all other selected positions in §8. The contribution to $C_k$ for sizes summing to $k$ is

$$
\sum_{|u_i|=r_i}\prod_i\widehat G_i(v_i).
$$

Its absolute value is at most $\prod_i\binom n{r_i}^{1/2}$. Apply Cauchy–Schwarz across two pairs. With two masks fixed, the opposite masks determine the two corresponding frequencies bijectively by the cut property, so Parseval bounds each squared sum. Thus $|C_k|\le4^k n^{k/2}$.

<!-- page -->

## 10.4. Bounding the rest of the series

Compare with the paired system if $D\ge10^{-7}$ and the rounded system otherwise. In either case the comparison system attains cubic equality and is bounded by pairing. Write $B_k$ for its coefficients. If $D\ge10^{-7}$, then

$$
|C_k-B_k|\le 2\cdot10^7 D\,4^k n^{k/2}.
$$

For smaller positive deficits, every changed subset moment differs by at most twice the sum of its row change probabilities. Thus $|C_k-B_k|\le2L(4n)^{k-1}$, sufficient from degree five onward.

### The fourth coefficient

In §10.3 write each Fourier factor as its rounded value plus a difference. Each difference has supremum at most $2L$ and squared norm at most $4L$, by disagreement and Parseval. For terms with two or more differences, the same cut estimate bounds the sum at fixed sizes by $16L n^2$. Use the improved norm $2\sqrt L$ on two factors and at most two on the others.

For exactly one difference, two of the remaining factors can be chosen affine with combined mask size at most two. If all masks are singletons, use two rounded readers among 2–4. Otherwise some mask is zero, hence its factor is a constant sign before taking Fourier coefficients. Pair it with any remaining affine factor of size at most two. Skip zero-mask differences, which vanish, and patterns with fewer than three nonzero masks, which give no net change by pair independence.

The two chosen masks have at most $n^2$ choices. Their Fourier frequencies are prescribed, determining both remaining masks by the cut. This gives $2Ln^2$ per term. With 35 size patterns and 15 nonempty choices of differences, $|C_4-B_4|\le10^9 D n^2$.

In either case summing the bounds gives $\sum_{k\ge4}|C_k-B_k|t^{k-3}<D$ for $0<t\le10^{-12}n^{-2}$. The geometric ratios are at most $4\cdot10^{-12}$. Hence the cubic loss dominates. Zero deficit was settled in §10.

<!-- page -->

## 11. Near the zero-error endpoint

**Theorem.** For every even $n$, pairing also maximizes $\mathbb E z^w$ for $0\le z\le10^{-12}n^{-2}$. This time we begin with the number of inputs giving no errors.

Write $G=\mathbb F_2^n$ and $N=2^n$. At a fixed error pattern the inputs project injectively onto any pair of private words. Knowing them fixes their two local guesses and hence, by the cut, determines the two remaining words. Each pattern therefore has probability at most $N^{-2}$.

Suppose the probability of zero errors is $(1-\eta)N^{-2}$, with $0\le\eta\le1/100$. We will replace the tables by affine tables attaining $N^{-2}$ while changing at most $55\eta$ in summed private-word disagreement probability.

### Recovering an approximate functional equation

Write the four words as $a,b,c,d$ and the four local tables as $f,g,h,k$. On the successful set,

$$
b+c+d=f(a),\quad a+c=g(b),\quad
a+d=h(c),\quad a+b=k(d).
$$

Each pair projection covers a fraction $1-\eta$ of $G^2$. For some fixed $a$, at least $(1-\eta)N$ values of $b$ occur. Their $g(b)$ are distinct by injectivity onto $a,c$. Extend the restriction of $g$ there to a permutation $g'$.

For independent uniform $a,b$ the first three equations imply

$$
h(a+g'(b))=f(a)+b+g'(b)
$$

except on a fraction at most $2\eta$. Indeed a successful completion is missing on fraction $\eta$, and the permutation repair costs at most $\eta$. Substituting $y=g'(b)$ gives an approximate Pexider equation

$$
h(a+y)=f(a)+r(y),\qquad r(y)=(g')^{-1}(y)+y.
$$

Here $a,y$ are again independent and uniform. We next recover its common linear part, including the extra constraint imposed by the last reader.

<!-- page -->

## 11.1. Repairing the four tables

Put $e=2\eta$. For every $u$, compare the equation at $(a+u,y)$ and $(a,y+u)$. With probability at least $1-2e$,

$$
f(a+u)+f(a)=r(y+u)+r(y).
$$

The sides are independent. The most common value $Hu$ on the left thus has probability at least $1-2e$ there and at least $1-4e$ on the right. For $u,v,u+v$ the three corresponding differences of $f$ can simultaneously equal their most common values on the triangle $a,a+u,a+u+v$, since $6e<1$. Adding them gives $H(u+v)=Hu+Hv$.

Averaging over $u$ now compares $f(a)+Ha$ at two independent uniform points. Its most common value $p$ has probability at least $1-2e$. The analogous value $q$ for $r(y)+Hy$ has probability at least $1-4e$. The original equation then bounds the disagreement of $h(c)$ with $Hc+p+q$ by $7e$.

The permutation $(g')^{-1}$ agrees with $(I+H)y+q$ on more than half the words, forcing $I+H$ invertible. Put $P=(I+H)^{-1}$. The replacements

$$
f_*(a)=Ha+p,\quad g_*(b)=P(b+q),\quad h_*(c)=Hc+p+q
$$

have respective disagreement probabilities at most $4\eta,9\eta,14\eta$, including the initial permutation repair.

### The last reader

Except on at most $28\eta$ of all $a,b$, there is a successful completion with these three values unchanged. This uses pair injectivity to charge errors at $c$. Substitution gives

$$
d=(I+H)a+HPb+\gamma,\qquad \gamma=HPq+p+q.
$$

Use this formula on all inputs. Then $d,b$ are independent uniform, and $k(d)=P(d+\gamma)+(I+PHP)b$ holds more than half the time. Thus $PHP=I$, giving $H=(I+H)^2$ and $P=H$. The fourth replacement $P(d+\gamma)$ costs at most $28\eta$. The four new equations hold for the prescribed completion of every $a,b$, as required.

<!-- page -->

## 12. Turning the comparison around

Write $K$ for the four-by-four off-diagonal matrix in §8. On the repaired tables the error map has linear part

$$
A=K\otimes I_n+I_4\otimes H.
$$

Its affine offset belongs to its image $C$, since zero is attained. The error is uniform on $C$ of size $N^2$. Both $K$ and $H$ satisfy $U^2+U+I=0$, so $A^2=A$. Consequently

$$
C^\perp=\ker A^\top=\operatorname{im}(I+A^\top).
$$

This is another allowable error law when sampled uniformly. Its linear map uses $K^\top$ and $I+H^\top$, and interchanging readers 3 and 4 restores $K$. In the normalized transform of this dual system a subset moment is one precisely for masks in $C$ and zero otherwise. By §10.2, for $z\le10^{-12}n^{-2}$,

$$
\sum_{c\in C}z^{|c|}\le P(z)^{n/2},
$$

where $P$ is the polynomial in §8. The paired mean is exactly $N^{-2}P(z)^{n/2}$ by enumerating the pair in §10.

### Charging changes away from zero

With one private word fixed, a prescribed error pattern has at most $N$ preimages by pair injectivity. Thus for any nonzero error pattern the original tables can exceed the repaired probability by at most $55\eta N^{-2}$. Every extra preimage must use a changed private word, and there are at most $55\eta N$ such words summed over readers. Against the deficit $\eta N^{-2}$ at zero the weighted gain is at most

$$
55\eta N^{-2}\big((1+z)^{4n}-1\big).
$$

For $\eta>1/100$ skip the repair and replace $55\eta$ in this bound by one, using the per-pattern bound directly against pairing. In the stated interval $(1+z)^{4n}-1\le e^{4nz}-1<1/100$. This proves the theorem in both cases.

The conclusions leave the middle interval open. Neither endpoint argument establishes an asymptotic positive-distortion rate for unrestricted pooling.

<!-- page -->

## 12.1. A full-interval finite certificate

Among tables attaining the largest possible probability of zero errors, pairing wins at every $z\in[0,1]$ for $n=2,4,6,8$. This is a finite calculation with integer coefficients. The restriction on the probability at zero is essential to the scope of this search.

At $\eta=0$, §11.1 forces all four tables to have the same linear part $H$. Offsets allowing a zero error do not change the error law. Conversely every $H$ satisfying $H^2+H+I=0$ gives the maximum with zero offsets. The first two error words $u,v$ are uniform and independent, and the others are $u+H^2v,H(u+v)$. Let $W_H(z)$ sum $z$ raised to the total weight over these $N^2$ choices.

| $n$ | Matrices | Permutation classes | Distinct $W_H$ | Ties with pairing |
|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 1 | 2 |
| 4 | 112 | 7 | 7 | 12 |
| 6 | 111,104 | 186 | 185 | 120 |
| 8 | 1,806,106,624 | 46,784 | 46,772 | 1,680 |

### How to repeat the calculation

Start with $H$ defined only at zero. On an invariant subspace $V$, choose the first missing vector $x$ in integer order. Its image $y$ must be outside $V+\langle x\rangle$, since $H$ and $I+H$ are invertible on $V$ and the full space. Every such $y$ gives a valid extension by $Hx=y$, $Hy=x+y$. Recurse. A simultaneous permutation of positions preserves the polynomial, so evaluate one representative per orbit.

For $D(z)=P(z)^{n/2}-W_H(z)$ the script checks every coefficient of $(1+x)^{4n}D(x/(1+x))$ is nonnegative. This covers the full interval by continuity. The ties are exactly the oriented pairings, which already supply $n!/(n/2)!$ matrices.

The bound extends to any $H$ made block triangular by permuting positions, with diagonal blocks of size at most eight. Each diagonal block satisfies the quadratic identity and has even size, since its nonzero vectors occur in orbits of length three. Condition on the input blocks used later in the triangular order. The first block has just a constant shift, handled by §10. Repeat on the remaining blocks.

<!-- page -->

## 12.2. Two different exhaustive checks

### Eight positions with maximal zero-error probability

At $n=8$ the same extension count gives

$$
\prod_{j=0}^3(256-2^{2j+1})=1{,}806{,}106{,}624 .
$$

The compiled check avoids evaluating that many matrices individually. All $H$ with the quadratic identity are conjugate. Indeed the construction in §12.1 supplies a basis of pairs on which $H$ has the standard two-dimensional action.

Starting at the paired matrix, conjugate by every elementary binary shear. These generate the invertible group by row elimination, since three additions exchange two rows. Keep only one representative per simultaneous permutation of positions. This loses no neighbor classes, since a permutation sends the family of shears onto itself.

Order positions by permutation-invariant signatures and try every ordering within ties. Keep the least resulting matrix. The number of orders giving that minimum is the stabilizer size $s$. Count each representative with multiplicity $8!/s$. The total matches the product above. The same coefficient test as in §12.1 proves the comparison.

### Two positions with arbitrary nonlinear tables

For the unrestricted $Z_2$ check of §4.1 translate inputs 3 and 4 to make the first two local answers zero on the zero word. The corresponding cut is invertible. There remain $64^2\cdot256$ choices of the first three tables. For each possible private word of reader 4, compute the nine binomial totals of §4.1 separately for each of its four answers.

Discard a choice when another is at least as good in all nine totals, retaining one representative of each tie. Add the remaining vectors across the four private words. Among 2,519,736 sums the unique undominated vector is

$$
(256,1024,1792,1888,1472,944,448,128,16).
$$

The paired rule attains it. This certificate covers all tables at two positions. At eight positions the extra condition at zero is essential to the enumeration.

<!-- page -->

<!-- part IV   /   EXACT BATCH LENGTHS -->

## 13. Which batch lengths save the last bit?

A sender sees $d$ bits. Reader $i$ owns bit $i$ and wants output $i$ of a fixed invertible binary matrix. On $n$ independent instances, each reader may pool its own $n$ bits. Write $B_n$ for the least fixed number of common bits giving exact recovery. The message and the local rules may be nonlinear.

Suppose $B_n\ge Nn$ for all $n$. Lengths attaining equality are closed under addition, by concatenating protocols. Include length zero by convention. **This is the only restriction when some positive length attains equality.**

**Theorem.** For any additive set $S$ of nonnegative integers containing zero and some positive integer there are a matrix and an integer $N$ such that

$$
B_n=Nn+\mathbf1_{n\notin S}.
$$

For example, choose all multiples of seven, or all sums of threes and fives. In the latter case the extra bit is needed precisely at lengths $1,2,4,7$. The matrix and the ownership do not change with $n$. The exceptional lengths can include gaps before periodic behavior begins, a feature invisible in the limiting number of bits per instance.

### Making linear identities compulsory

Work on the word space $G=\mathbb F_2^n$. Specify a finite list of gates built from an initial word $a$. Gate $j$ takes a sum $t_j$ of $a$ and earlier outputs and returns $z_j=H_{i(j)}t_j$. Each of the $r$ symbols $H_i$ stands for an unknown binary linear map on $G$. Include a gate with input $a$ for every symbol. At the end prescribe $e$ sums of wires that must vanish for every $a$.

For $g$ gates we will build a binary task with

$$
N=2r+3g,\qquad d=2+N+r+2g+e.
$$

Its price is at least $Nn$. Equality holds precisely when the prescribed identities have a solution on $G$. In particular the sender cannot evade the identities by choosing nonlinear local functions.

<!-- page -->

## 13.1. Wiring the task

Each raw coordinate below represents one bit per instance, hence a word in a batch. Begin with free coordinates $a,b$. Add $N$ coordinates as follows.

| Coordinates | Number | Intended values |
|---|---|---|
| $b_i,v_i$ | $2r$ | $b,H_i b$ |
| $s_j,w_j,z_j$ | $3g$ | $t_j,t_j+b,H_{i(j)}t_j$ |

For the reader owning $b_i$ request $v_i$. For those owning $s_j,w_j$ request $z_j,z_j+v_{i(j)}$ respectively. Give each of the following checks its own new private coordinate and request the indicated sum.

$$
b_i+b,\qquad s_j+t_j,\qquad w_j+t_j+b,
$$

together with the $e$ final sums. Here $t_j$ uses the raw earlier $z$ coordinates. The new private coordinates never occur in these sums.

These are the requests beyond a reader's own bit. Add that bit to every request, using it alone for readers with no other request. This costs nothing and makes the matrix invertible. Order the coordinates with $a,b,v_i,z_j$ first, then $b_i,s_j,w_j$, then the private check coordinates. Every request beyond the own bit uses only earlier coordinates. The resulting matrix is triangular with diagonal one.

### Counting at a fixed message

Reveal $a,b$ and all the private coordinates of checks. On inputs decoded correctly with that message, the checks determine $b_i$, then its owner determines $v_i$. In gate order the checks determine $s_j,w_j$ and the first owner determines $z_j$. Hence the successful set has size at most $2^{(d-N)n}$.

If $Nn$ bits suffice, some message attains this bound. Every assignment of the revealed coordinates occurs exactly once on that successful set. Translate it to contain zero by adding one of its members. For a successful input $x_0$, replace each local rule $f_i(y)$ by $f_i(y+(x_0)_i)+f_i((x_0)_i)$. Linearity of the requested outputs makes these rules correct on the translated set. They vanish at zero.

<!-- page -->

## 13.2. Why equality forces a linear solution

Set all private check coordinates to zero in that translated set. The checks vanish and $a,b$ still range freely. In particular $b_i=b$ and $v_i=V_i(b)$ for some function $V_i$. Each $z_j$ depends only on $a$ by induction through its input $s_j=t_j$. The reader of $w_j$ imposes

$$
K_j(t_j(a)+b)=z_j(a)+V_{i(j)}(b).
$$

Setting $a=0$ gives $K_j=V_{i(j)}$. Setting $b=0$ gives $z_j(a)=V_{i(j)}(t_j(a))$. For the gate with $t_j=a$ the equation therefore reads

$$
V_i(a+b)=V_i(a)+V_i(b).
$$

The independent word $b$ matters here. A gate receiving a restricted range of values alone would only test a restricted set of sums. The initial gate tests them all. Thus each $V_i$ is binary linear. Taking $H_i=V_i$ solves all prescribed identities since the final checks vanish too.

### Sending only deviations

Conversely, fix any linear operators and evaluate the intended coordinates of §13.1 on the actual $a,b$. Broadcast the difference between the actual and intended values of each of the $N$ added coordinates.

Each owner can subtract its own difference. On the intended words the three nonlocal requests are evaluations of $H_i$ on $b$, $t_j$ or $t_j+b$. The known differences convert these answers back to the actual requests. The wiring checks vanish on the intended words, so they too can be answered from the differences. Although the checks involve $a,b$, the differences on those coordinates are known zeros. The final checks work the same way when all identities hold.

More generally, concatenate the $e$ intended final sums into one linear function of $a$. If this function has rank $k$, another $k$ bits specify all those sums. The protocol then costs at most $Nn+k$ bits.

> The last observation will let many failed identities cost just one extra bit in total.

<!-- page -->

## 14. Forcing equal dimensions

Any set $S$ in §13 has finitely many positive generators. Take its least positive member $m$ and the least member in every other represented residue class modulo $m$. Every member differs from its representative by a nonnegative multiple of $m$. This argument also gives periodic membership above the largest representative. Residue classes that never occur can be omitted.

Let the generators be $m_1,\ldots,m_k$. Make one group of $m_j$ positions for each generator and number the positions consecutively from $1$ through $L=\sum_j m_j$. Use operators $P_i$ and write $Q_i=P_1+\cdots+P_i$. Impose

$$
P_i^2=P_i,\qquad P_i Q_{i-1}=0\ (i>1),\qquad Q_L=I.
$$

These identities force the images of the $P_i$ to give a direct sum decomposition of $G$.

Indeed, inductively $Q_{i-1}$ maps the previous sum bijectively onto itself. Thus $P_i$ kills that sum and is identity on its own image, giving a direct sum. On the enlarged sum $Q_i$ acts as the old bijection on the previous part and as identity modulo that part on the new image. It is again bijective there. The initial case is a single projection, and $Q_L=I$ gives the full space.

### Inside a group

For every position $i$ except the first one $f$ of its group introduce operators $X_i,Y_i$ and impose

$$
X_iY_i=P_i,\qquad Y_iX_i=P_f.
$$

Then $P_i=P_i^2=X_iP_fY_i$, and likewise $P_f=Y_iP_iX_i$. Comparing ranks gives equal dimensions. Thus $n=\sum_j m_j k_j$ for nonnegative integers $k_j$.

Conversely any such expression gives a solution. Take coordinate spaces of dimension $k_j$ in group $j$, use their coordinate projections, and identify the first space with each other space by inverse maps, extended by zero on the complementary coordinates.

<!-- page -->

## 14.1. Repairing all dimension mismatches with one bit

Take $n\notin S$. Use only the first group of $m=m_1$ positions and give the other groups zero spaces. Write $n=mq+t$ with $0<t<m$. Give the first $t$ positions dimension $q+1$ and the remaining positions dimension $q$. Use coordinate projections as before.

Between two equal spaces use the earlier identifications. To a smaller space let $X_i$ copy the first $q$ coordinates from the first space and let $Y_i$ copy them back, filling the last position with zero. As before, extend both maps by zero elsewhere. Then

$$
X_iY_i=P_i,\qquad Y_iX_i=P_1+E,
$$

where $E$ projects onto the last bit of the first space. For example, at $m=5$ and $n=12$ the dimensions are $3,3,2,2,2$. The last three compositions all drop the same third bit of the first space. In general the same $E$ works for every smaller position. All failed checks on $a$ are copies of $Ea$. Their combined rank is exactly one, even when $q=0$. Section 13.2 gives the upper bound $Nn+1$. The impossibility of equality and integrality of the price finish the proof. Since $B_n/n$ lies between $N$ and $N+1/n$, its limit is $N$ whatever the set $S$.

### How large is the task?

There are $r=L+2(L-k)$ operator symbols. Use the $r$ initial gates on $a$. The other gates evaluate $P_i^2a$ at all $L$ positions, $P_iQ_{i-1}a$ at the last $L-1$ positions, and both compositions for each of $L-k$ noninitial positions within groups. This gives

$$
g=r+L+(L-1)+2(L-k),\qquad e=L+(L-1)+1+2(L-k).
$$

Each equation is a sum of wires since subtraction and addition agree. No additional symbol is needed for $Q_i$. For one generator $m$, the construction uses $48m-31$ readers and $N=27m-19$. Thus even under fixed one-bit ownership the period can grow linearly with the number of readers.

<!-- page -->

## 14.2. Prescribing which mixtures work

Allow several invertible binary task matrices on the same readers, keeping the ownership and the order of instances public. Let $n_i$ count type $i$ in the batch and put $n=\sum_i n_i$.

**Theorem.** Given a nonempty finite list of nonzero vectors $g_j$ of nonnegative integers, a family of such tasks has lower bound $Nn$ with equality exactly for

$$
(n_i)_i=\sum_j k_j g_j,\qquad k_j\in\mathbb Z_{\ge0}.
$$

For each generator $g_j$ make one group of positions in §14, giving exactly $(g_j)_i$ of its positions color $i$. Add one private check coordinate for each position $s$. Its request beyond its own bit is zero on instances of its color and $P_s a$ on all other instances, taken from the gate evaluating $P_s$ on $a$. The matrices remain triangular and $N$ is unchanged.

At equality, the same translated success set and the same identities apply. The new checks say that the image of $P_s$ lies inside the coordinate subspace of its color. The direct sum of these images fills the whole word space. Counting dimensions in each color gives the formula. Conversely such a representation partitions the coordinates of every color into the required spaces. Identifying equal spaces across colors is allowed by pooled local processing. This is exactly where an operator can mix coordinates from different tasks. All the checks then vanish, and the same deviation protocol works without additional bits.

### An example with two types

Take generators $(2,1)$ and $(1,2)$. Counts $(p,q)$ attain the lower bound exactly when $p\le2q$, $q\le2p$ and $p+q$ is a multiple of three. Indeed the two coefficients are $(2p-q)/3$ and $(2q-p)/3$. Equality for the mixture can occur even though neither type can attain the lower bound alone at any positive length.

<!-- page -->

## 15. Different tasks can help one another

There is a second way for pooling to help. Each task can cost exactly the same per instance in batches of its own kind, yet a mixture can be cheaper.

Use three readers owning $a,u,c$. As before we describe only the part of a request beyond what the reader knows. There are two types.

| Task | Reader of $a$ | Reader of $u$ | Reader of $c$ |
|---|---|---|---|
| $A$ | $u$ | $a$ | $u$ |
| $B$ | $u$ | $0$ | $0$ |

Both tasks can be invertible. In $A$ add $c$ to the third request. In $B$ add each reader's own bit.

For $p$ copies of $A$ and $q$ of $B$, the exact pooled price is

$$
p+q+(p-q)_+,\qquad x_+=\max(x,0).
$$

At a fixed message, revealing $a,c$ determines $u$ on the successful set, giving a lower bound $p+q$. Alternatively reveal $c$ and the $B$ parts of $a,u$. The last reader determines $u_A$ and the second determines $a_A$. This gives the bound $2p$. Here a subscript denotes all coordinates of the indicated type. More precisely the first revelation leaves $p+q$ bits to be reconstructed, and the second leaves $2p$. Each possible message can therefore cover at most a fraction $2^{-\max(p+q,2p)}$ of all inputs.

### Meeting both bounds

Send all of $u_A$. Match $\min(p,q)$ coordinates of $u_B$ with distinct coordinates of $a_A$ and send their sums. Also send the unmatched bits of either list. The first reader knows $a_A$ and the second knows $u_B$, so both can undo every matched sum. The third reader receives $u_A$ directly. The length is $p+\max(p,q)$, as required.

The opportunity to match two bits arises because each is known at the reader that needs the other. This gain remains if neither task is rare. For $p=q$ the price is $2p$ instead of the $3p$ bits required when the two types are processed separately.

<!-- page -->

## 15.1. An exact law on a directed graph

Choose any finite directed graph without loops. Make one task type per vertex and one disjoint group of three readers per edge. In the instance of type $i$, an edge $u\to v$ runs $A$ when $i=u$, $B$ when $i=v$, and the identity otherwise. All matrices are invertible and ownership stays fixed.

For counts $n_i$, even with one common message and arbitrary pooled local functions the exact price is

$$
\sum_{u\to v}\big(n_u+n_v+(n_u-n_v)_+\big).
$$

Apply §15 separately on each edge to attain this number. For necessity fix one message. On each edge also fix all inputs from identity instances. The local rules then become ordinary fixed-message rules on that edge, so at most the fraction $2^{-\max(2n_u,n_u+n_v)}$ of its inputs succeeds.

The edge tests depend on disjoint input sets once the message is fixed. Their success fractions multiply. Taking a union over messages proves the lower bound even if the encoder mixes all the groups.

The excess over the sum of the first two terms vanishes exactly when the count never decreases along an edge. On a strongly connected graph this forces all counts equal, since every pair can be connected in both directions.

### A cycle of task types

Use a directed cycle of length $m\ge2$ with $n_{m+1}=n_1$. The price becomes

$$
2\sum_i n_i+\frac12\sum_i|n_i-n_{i+1}|.
$$

Each type on its own costs exactly three bits per instance. The balanced mixture costs two per instance. The lower rate is attained precisely when all counts are equal, since the second term is half the total variation around the cycle.

For example, lengths $3,1,2$ around a triangle cost $14$ bits. Processing the types separately costs $18$. This loss of two bits above the balanced rate is independent of the order in which the instances arrive.

<!-- page -->

<!-- part V   /   FINITE ATTAINMENT -->

## 16. A task that always needs the last bit

The classification in §13 left out just one additive set, $\{0\}$. Here is an explicit invertible binary matrix on 201 readers, one private bit apiece, with

$$
\boxed{B_n=117n+1\qquad\text{for every }n\ge1.}
$$

Its asymptotic rate is 117. No finite block achieves it, even when arbitrary nonlinear protocols are allowed. The matrix is included in the package. We specify it by a list of equations and the construction in §§13–13.2.

### A finite-order obstruction

Use six unknown binary operators $A,B,T,C,D,U$ on $G=\mathbb F_2^n$. Require $DA=UT=I$ and the vanishing of three residuals

$$
E_1=A^2+B^3,\quad E_2=TA+BT,\quad
E_3=C(AB+BA)+I .
$$

If they vanish then $A,B$ are similar invertible matrices, of the same finite order $s$. Their powers $A^2=B^3$ have orders $s/\gcd(s,2)$ and $s/\gcd(s,3)$. These agree only if $s$ is coprime to six. Both $A$ and $B$ are then powers of their common power, so they commute. This makes $AB+BA=0$ in characteristic two, contradicting the third equation in every positive dimension.

### Why approximate identities help

The key is that each of the three residuals can have rank at most one at the same time. We prove this next. To make the errors depend on the same single input bit, replace each $E_i=0$ by

$$
E_i R_i=0,\qquad S_i R_i=I.
$$

These equations are equivalent for exact solutions. For a rank-one residual choose the invertible $R_i$ to take its nonzero row functional to the first coordinate functional. All three failed tests can then be repaired by sending just the first bit of $a$, the common gate input from §13.

*Notes.* The similarity and power equations are related to the defining relation of the Baumslag–Solitar group with parameters 2 and 3. Only the displayed finite-order calculation is used for impossibility.

<!-- page -->

## 16.1. Two almost similar operators

First take $n=2m$ with $m=1$ or $m\ge3$. Regard $G$ as two coordinates over the field $K$ of order $2^m$. Let $s$ generate its multiplicative group. Put

$$
F=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
P=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad
A=s^3 F,\quad B=s^2 P .
$$

Here $F^2=P^3=I$ and $FP+PF=F$. Consequently $A^2=B^3=s^6I$ and $AB+BA=s^5 F$ is invertible. Set $C$ to its inverse. We need only make $TA+BT$ have rank at most one.

### Keeping all but one basis equation

The element $s^6$ generates $K$ as a field over $\mathbb F_2$. This is immediate for $m=1$. Otherwise its multiplicative order is at least $(2^m-1)/3$, larger than $2^{m/2}-1$ for $m\ge3$. Any proper subfield has size at most $2^{m/2}$ by the tower law.

Let $u=(1,0)^\top$. The binary span of $u,Au,A^2u,\ldots$ is closed under multiplication by $s^6$, hence by every element of $K$. It contains two $K$-independent vectors $u,Au$ and is therefore all of $G$. The same holds for $B$ using $B^3$. The first $n$ powers applied to $u$ in each list are bases, since a first dependence would stop the span from growing.

Send $A^j u$ to $B^j u$ by a linear change of basis $T$, for $0\le j<n$. Then $TA$ and $BT$ agree on the first $n-1$ members of the first basis. The remaining discrepancy has rank at most one, exactly what the communication protocol needs.

> A finite exact change of basis is impossible subject to the other equations. Matching the actions on all but a single basis vector is enough to determine the price at every batch length.

<!-- page -->

## 16.2. All lengths, including the exceptions

At $n=4$, write each binary row as an integer whose least significant bit is column one. Use

$$
A=(14,9,4,6),\qquad B=(3,4,6,11).
$$

The rows of $A^2+B^3$ are $(10,10,0,0)$. The rows of $AB+BA$ are $(14,12,11,3)$ and have rank four. Both matrices are invertible. In the same bit convention their two lists of successive vectors are

$$
(4,13,12,14),\qquad (3,4,6,11).
$$

These are bases. Carry one to the other as before. Take $C=(AB+BA)^{-1}$. The first two equations may each fail in one dimension. Section 16 aligns the two defects.

For odd $n>1$ append a one-dimensional identity block to $A,B,T,C$ for dimension $n-1$. The first two residuals are unchanged in rank. Since the old commutator test was exact, its residual now has rank one. At $n=1$ use identities directly. In every case take $D,U$ to be the inverses of $A,T$ respectively.

### Accounting for every reader

There are twelve operator symbols including the three pairs $R_i,S_i$. Start with one evaluation of each on $a$. Use five more gates for the five inverse tests. On $R_1a$, evaluating the powers uses five gates. On $R_2a$, the two compositions use four. On $R_3a$, use four compositions' elementary steps to form $AB+BA$ on that input and one final application of $C$.

Thus $r=12$, $g=31$, $e=8$. Substitution into §13 gives $N=117$ and $d=201$. Section 13.2 gives the upper bound $117n+1$. If $117n$ bits sufficed, the successful set would give an exact operator solution. Section 16 rules this out.

*Notes.* The package includes the matrix as a plain binary CSV, with no header. The code uses a linear encoder, but the converse covers all encoders. No unknown auxiliary maps need be supplied when running the finite examples.

<!-- page -->

## 17. Bounded local processing has a price

Could one encoder span the whole batch and remove the extra bit per group while each reader processes only small groups? For this task the answer is no. The reason is a quantitative version of the rigidity in §13.

**Stability theorem.** For the uncolored equation construction of §13, if the identities have no solution in dimension $n$, then at any one forced message the fraction of exactly successful inputs is at most

$$
\frac34\,2^{-Nn}.
$$

The constant is independent of the number of equations and the batch size. We use the fact that all gate inputs are sums of the same initial word $a$ and preceding gate values, as in §13.

### Extracting a dense system of equations

Suppose the fraction exceeds $(1-\delta)2^{-Nn}$ for some $\delta<1/4$. Projection onto $a,b$ and the private check words is injective on successes. By averaging, fix the private check words so that a set $\Gamma$ of more than $(1-\delta)|G|^2$ pairs $a,b$ remains.

In these equations all wiring checks now have constant answers. Thus $b_i=b+\beta_i$, $s_j=t_j+\sigma_j$ and $w_j=t_j+b+\tau_j$ for fixed offsets. Absorb offsets into the local functions. Gate outputs extend recursively to functions $z_j(a)$ on all $a$. There are functions $V_i$ of $b$ and $K_j$ of one word with

$$
K_j(t_j(a)+b)=z_j(a)+V_{i(j)}(b)
\qquad ((a,b)\in\Gamma).
$$

Every final sum is a fixed constant on the same set. Importantly, all gates are correct on this common set. We will not add separate failure probabilities over gates.

At the initial gate of symbol $i$ this gives $K(a+b)=z(a)+V_i(b)$. Comparing at $(a+u,b)$ and $(a,b+u)$ for independent uniform $a,b$ shows that $z(a+u)+z(a)$ and $V_i(b+u)+V_i(b)$ agree with probability greater than $1-2\delta$ for each fixed $u$.

<!-- page -->

## 17.1. Recovering all the operators at once

By independence the most common vector difference of $V_i$ has probability greater than $1-2\delta>1/2$. Call it $H_i u$. To see linearity, take the signs $F,G_0,L$ of any one output bit of $z,V_i,K$. The initial equation and the normalized binary Fourier expansion give

$$
1-2\delta<\mathbb E F(a)G_0(b)L(a+b)
=\sum_\gamma\widehat F(\gamma)\widehat G_0(\gamma)\widehat L(\gamma)
\le\max_\gamma|\widehat G_0(\gamma)|.
$$

The last step is Cauchy–Schwarz and Parseval. Hence this bit of $V_i$ agrees with an affine bit on more than $1-\delta$ of inputs. For each shift $u$ its difference agrees with the corresponding linear bit on more than $1-2\delta$ of inputs, so this is the same bit of the vector majority. Thus $H_i$ is linear.

### A common set of good inputs

Choose $a_0$ whose section has minimum missing fraction $\delta_0$. More than half the $a$ have section density greater than $\delta_0+2\delta$. Otherwise the mean missing fraction would be at least $(1-\delta_0-2\delta+\delta_0)/2>\delta$.

For any such $a$ and gate $j$, put $u=t_j(a)+t_j(a_0)$. Choose $b$ with $(a,b),(a_0,b+u)\in\Gamma$ and $V_i(b)+V_i(b+u)=H_i u$. The excluded fractions sum to less than $(1-\delta_0-2\delta)+\delta_0+2\delta=1$. The two arguments of $K_j$ agree, so

$$
z_j(a)+z_j(a_0)=H_i\big(t_j(a)+t_j(a_0)\big).
$$

Different gates may use different witnesses $b$. The same set of $a$ works throughout. Induction in gate order now evaluates the intended linear circuit on $a+a_0$. All final sums vanish on these differences, which occupy more than half the space. A nonzero linear map cannot vanish there. The identities therefore hold everywhere, proving §17.

### An operational gap

On the task of §16 let $R_{\le w}$ be the limiting exact rate when local reads use common disjoint groups of size at most $w$. Section 3 and the one-bit construction give

$$
117+\frac{\log(4/3)}{w}
\le R_{\le w}\le117+\frac1w .
$$

Thus approaching within $\epsilon$ bits per instance requires and suffices to have group size of order $1/\epsilon$. This allows a global encoder. It does not cover overlapping windows or a decoder carrying an unrestricted state across groups.

<!-- page -->

## 18. Can an algorithm recognize attainment?

**Theorem.** There is no algorithm that always decides whether some finite batch attains the limiting exact rate, even for invertible binary matrices with one private input per reader. The claim holds with the rate $N$ given, under the promise that the price is either $Nn$ or $Nn+1$ at every length. In fact the two possibilities in the construction are that equality never occurs or that it occurs at every length from some point onward.

We use the theorem of Bridson and Wilton [1]. Given a finite presentation of a group, it is undecidable whether the group has a nontrivial finite quotient. The presented group itself is not assumed finite. The following reduction is supplied here.

### Binary representations

A presentation lists generators and words in them and their inverses which must be identity. Give each generator an unknown binary operator $X_i$. Require inverse operators and impose every relation by successive gate applications to $a$. Let $\mu$ be the smallest positive dimension of a representation with some $X_i\ne I$, taking $\mu=\infty$ if none exists.

This number is finite exactly when there is a nontrivial finite quotient. In one direction, the image is a finite matrix group. In the other, a finite quotient acts faithfully by permutations on its own elements. The corresponding binary permutation matrices are a representation. Moreover, once dimension $\mu$ works, every larger dimension works by adjoining identity blocks.

### One nonzero matrix is enough

If $M$ is any nonzero matrix on $G$, every rank-one operator on $G$ can be written $LMR$. To realize $u\varphi$ for a column $u$ and linear functional $\varphi$, choose $v$ with $Mv\ne0$, put $R=v\varphi$ and choose $L$ taking $Mv$ to $u$. The zero matrix is obtained by setting $L=0$.

This factorization will allow a nonidentity generator to repair a failed check. If all generators are identity, the repair terms vanish, regardless of how their unknown multipliers are chosen.

<!-- page -->

## 18.1. A prescribed but uncomputable cutoff

Add the presentation equations to the system in §16. Retain all inverse requirements. For each $j=1,2,3$ replace $E_jR_j=0$ by

$$
E_jR_j+\sum_i L_{ji}(I+X_i)M_{ji}=0 ,
$$

where $i$ ranges over all generators and the multipliers are new operator symbols. Apply the finite construction of §13 and compute its integer $N$ from its gate list. The matrix and $N$ are obtained directly from the finite presentation. They do not require knowing $\mu$.

If $n<\mu$, every $X_i=I$. No exact solution exists, but the one-bit repair protocol still works by setting the generators to identities and multipliers to zero. If $n\ge\mu$, choose a nontrivial representation and use §16's approximate solution. Each residual has rank at most one. Section 18 cancels each with a single term from a nonidentity generator. Section 13 therefore gives the exact profile

$$
\boxed{B_n=Nn+\mathbf1_{n<\mu}} .
$$

In particular the limit is always $N$. An algorithm for finite attainment would decide the finite quotient problem. This proves §18.

### A stronger promise with a known optimizer

Instead use §14 with one group of two equal summands. Keep its equations except for the final covering equation, which becomes

$$
P_1+P_2+\sum_i L_i(I+X_i)M_i=I .
$$

With trivial generators equality occurs exactly at even lengths. At odd lengths the near-solution of §14.1 fails a composition equation, so we need a different choice. Project onto two disjoint subspaces of dimension $\lfloor n/2\rfloor$ each. Identify these two subspaces exactly in both directions. Their sum misses only one dimension, so a single factor fills that rank-one complement when $n\ge\mu$.

With the usual one-bit upper bound for all lengths, the equality set is exactly the even lengths together with all $n\ge\mu$. In dimension one every invertible binary scalar is identity. Thus the first optimizer is always two, yet existence of any odd optimizer remains undecidable.

<!-- page -->

## 18.2. Three computational consequences

### 1   /   No general stopping rule for block search

At any fixed length a finite algorithm can enumerate all Boolean tables, including the sender's, and decide the exact price. If there were a computable bound in terms of matrix size on the first optimal length whenever one exists, checking through that bound would decide §18. The same reasoning excludes a computable bound on the first successful odd length in the second construction.

For each fixed matrix in §18.1 the answer as a function of length has the simple form of a single step. The difficulty lies in recovering which step function a given finite matrix describes. The proof says nothing about the cost of checking one specified length beyond its finite decidability.

### 2   /   A positive gap in block success

In an unattainable length of either construction, §17 gives maximum success probability at most $3/4$ for **any** protocol using $Nn$ broadcast bits, by summing over messages. At an attainable length that probability is one. Deciding whether the success can ever exceed $3/4$ at the supplied rate in the first construction is therefore also undecidable. The same conclusion holds for odd lengths in the second.

### 3   /   Exact rates and approximations

On the first family the exact price per instance can be approximated uniformly by $N$ with error at most $1/n$. Finding a block whose rate is within $\epsilon$ of the limit takes only $n\ge1/\epsilon$. Yet an algorithm for deciding whether the error can ever be exactly zero would contradict §18.

This also holds if the target is an optimal rate with a fixed finite bound on common disjoint group size, allowing one global encoder. For $w<\mu$, §17.1 gives a rate at least $N+\log(4/3)/w$. For $w\ge\mu$ a group of length $\mu$ achieves $N$. Thus some finite group bound attains the exact rate if and only if a finite batch does.

*Notes.* The input here is an arbitrary binary task with a fixed assignment from the promised family. We do not claim undecidability when the size is fixed, when only one finite length is queried, or for the numerical value of the limit in this family.

<!-- page -->

<!-- part VI   /   CONSEQUENCES AND OPEN PROBLEMS -->

## 19. Four ones per row and column suffice

The conclusions about optimal lengths, success and undecidability survive severe limits on the number of bits in each request and the number of requests using any input. The following transformation applies to any unit triangular binary task, including one triangular after simultaneous reordering. Keep one private bit per reader. Write $p_n$ for the largest uniform success probability at one forced message.

**Proposition.** One can construct a new unit triangular task, up to reordering, with every row and column of weight at most four, and a computable integer $r\ge0$, such that

$$
p'_n=2^{-rn}p_n,\qquad B'_n\le B_n+rn .
$$

Thus if $B_n=\lceil-\log p_n\rceil$, then $B'_n=B_n+rn$. This hypothesis holds throughout the one-bit constructions. The lower bound on $-\log p_n$ is strict at each forbidden length, and at an allowed length it is exact.

### Replacing large sums and repeated uses

Every request has an own bit and a sum of other inputs. To shorten a sum with more than three other inputs, replace two terms $x,y$ by a new raw input $u$ with an own-bit-only request. Add a fresh private check coordinate whose request beyond its own bit is $u+x+y$. Repeat until every sum has at most three terms.

For a coordinate with $k>3$ uses outside its diagonal, append $k-3$ new own-bit-only raw copies in a chain starting at the original. For each link add a fresh private check coordinate requesting, beyond its own bit, the sum of the adjacent values. Distribute the original uses along the chain, two at each end and one at each interior position.

The endpoints now participate in at most three other rows apiece, as do the interior positions. All rows have at most three terms beyond their own input. Order the new raw inputs first, the original matrix next and all new check coordinates last. This exhibits triangularity. Count only new raw inputs in $r$. The total number of coordinates increases by $2r$.

<!-- page -->

## 19.1. Why splitting preserves the price

At a forced message fix the private inputs of all the new check coordinates. Correct answers there force adjacent copies to differ by fixed constants. Substitute along the chains. Each partial sum then equals the sum it replaced plus a constant, in the order in which the partial sums were introduced. Thus all $r$ new raw words are determined by the original input and the fixed check words.

The original requests now differ from their old forms by known constants for this slice. Absorb the constants into the old local tables. Conditional on the check words, at most a fraction $p_n$ of the original inputs can succeed, with only one possible choice of all new raw words per success. This proves the upper bound on $p'_n$. For equality, let every new check reader guess zero beyond its own input, and use optimal old tables.

For the message upper bound, send the old message and the $r$ differences between the actual raw words and their intended copies or sums on the original input. The old readers correct their answers by the relevant differences. The new checks compute sums of differences because their intended residuals vanish. This proves §19.

### A second concrete task

The package applies this procedure to the task of §16. There is one partial sum and there are 103 extra copies. The resulting 409-reader binary matrix has

$$
B'_n=221n+1,\qquad
p'_n\le\tfrac34\,2^{-221n}.
$$

Both matrices have full rank. The reader cost here counts distinct raw inputs to each requested parity. Local decoding may still compute arbitrary functions of the public message and private word.

### A finite example of the cutoff in §18

Take one generator $X$ with $X^{31}=I$. A nonidentity solution would have order 31. The invertible binary matrices of size four form a group of size $15\cdot14\cdot12\cdot8=20{,}160$, indivisible by 31. Smaller sizes embed by padding. Multiplication by a generator of the nonzero elements of the field of order 32 works in dimension five. Thus $\mu=5$. The last two rows of Figure A first disagree there.

<!-- page -->

## 19.2. One instance changes every batch

Can all optimal mixtures be generated by a finite list of optimal batches, as in §14.2? Here are two explicit counterexamples. In each, $p,q$ are the numbers of copies of two fixed invertible tasks on the same readers. Write $n=p+q>0$. The two matrices within each pair differ in just one or two entries.

| Number of readers | Changed entries | Exact price |
|---:|---:|---|
| 249 | 1 | $146n+\mathbf1_{q=0}$ |
| 263 | 2 | $154n+\mathbf1_{p=0\ \mathrm{or}\ q=0}$ |

For 263 readers, either task on its own needs the extra bit at **every** positive length. A single instance of the other task removes it. All its answers must also be delivered at the common rate. The message length still pays for every instance.

### One changed entry

Use the equations of §16. The approximate solutions there have $E_jR_j=u_j\varphi$ for a common functional $\varphi$ reading the first bit. Add a symbol $Q$ and three symbols $L_j$. Replace the three residual equations by

$$
E_jR_j+L_jQ=0 .
$$

Use a private check coordinate requesting, beyond its own input, the gate value $Qa$ on the first type and zero on the second. This is the sole difference between the tasks. By §14.2 the new equation at equality requires the image of $Q$ to lie in the $q$ coordinates of the second type.

If $q=0$, this forces $Q=0$, and the old impossibility and one-bit upper bound apply. If $q>0$, pick a nonzero vector $v$ supported there. Set $Q=v\varphi$ and $L_jv=u_j$. All three equations hold. The construction adds four symbols, seven gates including their initial evaluations, and one check. This gives $N=146$ and 249 readers.

*Notes.* Think of the contribution of the second type as one available direction in a vector space. The same direction can correct all three defects at once because their row functionals coincide.

<!-- page -->

## 19.3. Two individually insufficient tasks

For the second example add a symbol $P$ with image constrained to the coordinates of the first type. This takes a private check with the opposite mask. Keep the constraint on $Q$ and replace $L_jQ$ by $L_jQP$.

If either type is absent the product vanishes. If both occur, choose $P=w\varphi$ with $w$ nonzero supported on the first type. Choose $Q$ with image in the second type taking $w$ to a nonzero vector $v$, and again take $L_jv=u_j$. Both constraints hold, and so do all the identities. This adds one symbol, two gates and one check to the first example, giving the second row of the table.

<!-- figure mixtures -->

*Figure B.* Extra bits above $N(p+q)$. A filled circle means no extra bit. In the right panel, moving one step away from either axis removes the penalty, no matter how far along the axis the batch lies. The origin is omitted.

### No finite list of optimal batches suffices

Every $(p,1)$ for $p\ge1$ is optimal in both examples. None can split into two nonzero optimal batches because both summands would require at least one instance of the second type. Thus any generating list would have to contain infinitely many vectors.

This explains why the argument for one type breaks down. In one dimension the least positive solution can be subtracted from all sufficiently large solutions. In two dimensions even $(1000,1)$ may be impossible to construct by combining smaller optimal solutions.

*Notes.* The checks use all count pairs with $1\le p+q\le12$ for each family, covering 372,736 basis inputs in total. The two tasks in a pair share a fixed coordinate order.

<!-- page -->

## 19.4. Undecidability with known individual costs

**Theorem.** Even given the exact price functions of both tasks separately, it is undecidable whether some positive mixture of them attains their common limiting rate. This remains true when the two invertible binary matrices differ at only two entries. It is also undecidable whether the set of optimal count vectors is finitely generated.

Use the preceding $P,Q$ with their separate support constraints. Require $Q^2=Q$. Encode a finite group presentation on $\operatorname{im} Q$ by matrices $X_i,Y_i$ satisfying

$$
QX_i=X_iQ=X_i,\quad QY_i=Y_iQ=Y_i,\quad
X_iY_i=Y_iX_i=Q .
$$

Use the relator equations of §18 with $Q$ as identity and $Y_i$ in place of inverses. These are precisely representations on $\operatorname{im}Q$ extended by zero on $\ker Q$. In the residual equations use

$$
E_jR_j+\sum_i L_{ji}(Q+X_i)M_{ji}P=0.
$$

If $p=0$, then $P=0$. If $q<\mu$, then $\operatorname{rank}Q\le q<\mu$, so all $X_i=Q$. In either case the old impossibility applies. The all-zero extension of the auxiliary symbols retains the one-bit upper bound.

Otherwise take $Q$ to project onto $\mu$ second-type positions and use a nontrivial representation there. Choose $P=w\varphi$ as before. For some $i$, $Q+X_i$ is nonzero. Choose $M_{ji}$ to carry $w$ to a vector with nonzero image, and $L_{ji}$ to carry that image to $u_j$. Set all unused multipliers to zero. This gives

$$
B(p,q)=N(p+q)+\mathbf1_{p=0\ \mathrm{or}\ q<\mu},\qquad p+q>0.
$$

Both individual profiles are always $Nn+1$. When $\mu=\infty$ only the origin is optimal. Otherwise every $(p,\mu)$ for $p\ge1$ is indecomposable among optimal vectors. Either decision procedure would therefore contradict [1].

<!-- page -->

## 19.5. A gap for approximate success

A stronger computational consequence concerns the probability of getting **all** the answers right, over uniform independent inputs. For the two matrices in §19.4 consider the number

$$
s_*=\sup_{p,q\ge1}\ \max_{\text{protocols of }N(p+q)\text{ bits}}
\Pr[\text{all answers correct}].
$$

**Corollary.** There is no algorithm for approximating $s_*$ within any fixed additive error strictly less than $1/8$, even given both separate price functions, even if the matrices differ at just two entries and each row and column has at most four ones.

### Why the separation is uniform

If $\mu<\infty$ take $p=1$ and $q=\mu$. Then $s_*=1$. If $\mu=\infty$, the required identities are impossible for every mixture. The proof in §17 applies verbatim to the extra two checks. To see this, the gate equations are unchanged. The final checks now include coordinate projections of $Pa$ and $Qa$. On the dense set they are constant, and taking differences gives linear maps vanishing on more than half the inputs, exactly as in §17.1.

Consequently $s_*\le3/4$ in the second case. Estimates with the stated accuracy would distinguish the cases by comparison with $7/8$.

### Sparsity for a pair of tasks

Apply §19 to the union of the two request patterns. The only differences are single terms in two private checks. Route these uses to the same positions in the two matrices, retaining or deleting the term in the original check as appropriate. All new defining equations are identical in the two tasks. The slice argument of §19.1 holds for each mixed batch, because the known type mask simply selects which constant offsets to use.

The two matrices still differ at exactly two entries. The limiting budget increases by $r$ bits per instance and the single-message success fraction falls by $2^{-rn}$. The resulting upper bound after summing over messages is unchanged. Exact protocols at the budget lift by sending the deviations. This completes the proof.

*Notes.* Approximating the communication rate on this family is easy. The probability above is optimized over all finite mixtures at that exact rate. That distinction is essential to the gap.

<!-- page -->

## 20. What remains open

### Can larger groups improve the four-reader distortion curve?

The pairing inequality holds near both endpoints for all even lengths, but each guaranteed neighborhood shrinks as $n^{-2}$. A fixed $z$ in the interior eventually lies outside both. A single strict improvement for an even batch anywhere inside would give a genuine saving in rate at some distortion by §4.1. Conversely, a proof on a fixed interval for every length would already be progress.

A concrete finite target is $n=4$. The missing class consists of rules with fewer zero-error inputs than pairing and a strict deficit in the cubic coefficient of §8. The fact that an affine search finds no improvement among the zero-error maximizers does not exclude those rules.

### What is the sharp additive gap above half?

The four-reader task has $\ell=3$ and a limiting rate of two. It attains the extra half bit for odd rank. At even positive rank §6 gives an extra quarter bit. Can that be improved to a half bit? One can restrict a search for a counterexample to instances where every owner's columns, modulo the owner's own output, span at most one dimension. A larger span gives $2q\ge\ell+1$ by choosing that group first in §5.

### Does a little persistent memory replace a large group?

For the task of §16, the group-size penalty is between $\log(4/3)/w$ and $1/w$ bits per copy. Determine its leading constant. Then allow finite state to pass between groups, charging a fixed number of bits per reader. A forced message no longer gives independent success events. Even a two-state reader can retain one parity of an arbitrarily long prefix.

### Where does the sparsity transition occur?

With unit diagonal, weight two is tractable, as the next page shows. Weight four already permits undecidability with an integer rate supplied. Can weight three in both directions support the same phenomenon? A parity of two other inputs suffices for addition, yet the construction in §19 spends a third input to verify its result.

*Notes.* These questions concern the models defined here. Their status refers to what the present arguments settle. We have not conducted an exhaustive priority search.

<!-- page -->

## 20.1. The easy side of the sparsity boundary

**Proposition.** With one matching private bit per reader, suppose every row has at most one nonzero entry besides its diagonal. Draw an arrow $i\to j$ if reader $i$ requests bit $j$ beyond its own. Let $s$ count the vertices receiving at least one arrow, and let $c_0$ count the directed cycles receiving no arrow from outside. Then

$$
B_n=(s-c_0)n .
$$

Every vertex has at most one outgoing arrow. Thus cycles are vertex-disjoint. With a unit diagonal and both row and column weight at most two, the cycles are all isolated.

### Achievability

Send every requested word except those on isolated cycles. On each such cycle of length $k$ send $k-1$ successive pairwise differences along a path visiting its vertices in order. Each member knows one word and can reconstruct the others by following the path in both directions. This saves one word per isolated cycle. No outside reader requires these omitted words.

### Why an incoming arrow changes the answer

Fix the message. Reveal the words of all $d-s$ vertices with no incoming arrow, together with one word on each of the $c_0$ isolated cycles. From any known word follow its outgoing arrow. Correctness forces the next word. Iteration recovers everything. Indeed, tracing incoming arrows backwards from any vertex outside a cycle must reach a vertex with no incoming arrow. A cycle with an incoming arrow from outside is reached along at least one such path.

Thus at most $2^{(d-s+c_0)n}$ inputs can succeed at one message. The union bound matches the construction. This also shows that mixing across repetitions gains nothing in this regime.

### A three-reader example

For $1\to2$ and $2\to1$, one parity suffices per instance. Add $3\to1$ and the price becomes two bits per instance. Reader 3 has no starting word on the cycle. Its demand eliminates the entire saving, even though it asks for a bit already requested by reader 2.

<!-- page -->

## 21. Reproducing the finite results

The companion archive contains the editable note, its typesetting sources, six binary matrices, the checking programs and their output. Run the included check script with Python 3.10 or newer and a C++17 compiler. It uses integer or rational arithmetic for the finite comparisons.

| Calculation | Coverage |
|---|---|
| Original 201-reader protocol | 93,465 basis inputs across lengths 1–30 |
| Sparse reduction | All 409 rows and columns, rank and ideal substitution |
| Two tasks differing in one or two entries | 180 mixtures and 372,736 basis inputs |
| Cost inequalities | 10,440 pairs of small instances, 12,096 entropy tests |
| Optimal lengths | Generators 2, 3, 7 and the pair 3, 5 through length 15 |
| Cycle formula | 3,900 count vectors and 117 full decoding tests |
| Two-position unrestricted rules | 2,519,736 surviving sums |
| Eight-position exact maximizers | 46,784 permutation classes |

The 201-reader encoder and decoders used for the upper bound are linear. At each tested length a basis check therefore certifies every input. The lower bounds against nonlinear protocols come from the proofs. The program checks the order-31 example by cancellation of the residuals, without constructing a new full communication matrix for that example.

### What a finite test can say about the last bit

If someone offers a task and an optimal finite protocol, its correctness can be checked by finite enumeration. A search through successive lengths can eventually find every positive example in §18. For the promised family, no uniform procedure can always halt and certify that there is no example as well.

The distinction matters even when an optimal batch of size two is already known. In the second family of §18.1 a search restricted to even lengths always sees the exact rate. Only the odd lengths can reveal the additional property encoded by the presentation.

*Notes.* All proofs are written in ordinary mathematical language. Computational checks cover the listed finite claims. No proof assistant has certified the general theorems.

<!-- page -->

## 21.1. Mathematical context and sources

### The one external undecidability theorem used

[1] Martin R. Bridson and Henry Wilton, The triviality problem for profinite completions. Theorem A supplies the decision problem in §18. The reduction from presentations to the particular binary tasks in this note is given in §§13, 16 and 18.

### Network coding and side information

[2] Cheuk Ting Li, Undecidability of Network Coding, Conditional Information Inequalities, and Conditional Independence Implication. This provides important precedent for encoding group constraints in information problems. Our question fixes binary linear demands and asks whether an integer limiting rate supplied with the task is ever attained.

[3] Randall Dougherty, Chris Freiling and Kenneth Zeger, Unachievability of Network Coding Capacity. A precedent for asymptotic capacity without a finite achieving code. Here the cost is specified to the bit at every length.

[4] Noga Alon, Avinatan Hasidim, Eyal Lubetzky, Uri Stav and Amit Weinstein, Broadcasting with side information. The comparison between joint and separate broadcasts is related to §3. In this note each reader has a designated set of private inputs and requests a linear function.

### Entropy and linear projections

[5] Michael Christ, The optimal constants in Hölder–Brascamp–Lieb inequalities for discrete Abelian groups. The finite-group viewpoint relates best constants to subgroups.

[6] Jingbo Liu, Thomas A. Courtade, Paul Cuff and Sergio Verdú, Information-Theoretic Perspectives on Brascamp–Lieb Inequality and Its Reverse. The doubling argument in Part II is written out so it can also be applied to the weighted quotient in §6.

*Notes.* Prior project note, *Computation in blocks*. Parts I and III reproduce the setup and selected earlier results. All numbering in this document is local.
