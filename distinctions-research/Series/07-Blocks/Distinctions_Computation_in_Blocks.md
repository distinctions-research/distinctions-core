<!-- part RESEARCH NOTE   /   25 DECEMBER 2026 -->

# Computing together, observing separately

**How much can computations on independent inputs share?**

Four readers need four parity bits. Each can see one of the inputs. Solving one instance takes three more bits sent to everyone. Now give each reader a second input from an independent instance. A four-bit message solves both. With arbitrarily many readers the cost per instance can fall from almost one bit per answer to half a bit, even when we optimize who gets to see which inputs.

The distinction is in the local computation. The sender could always encode the two instances together. The saving comes when the readers, too, can use the two instances together.

<!-- figure rate -->

*Figure A.* The four-reader example under a long block error budget. The two solid curves are exact when readers process inputs individually or in pairs. The shaded region is unresolved here. Error is measured per four-bit answer.

### Results at a glance

**Observation.** A sharp input threshold for three observed outputs, and a way around the square-root construction for four or more.

**Computation.** A finite reduction for the optimal nonlinear broadcast problem and a bound obtained by sampling local linear rules from Fourier coefficients.

**Dependence.** A majority theorem and a sharp exponent for how independent copies of weakly dependent Boolean pairs can be combined.

**Geometry.** A smallest obstruction to the earlier cycle test, with an improved bound that adds across products.

*Notes.* A continuation of How many outputs reveal a computation? This note gives proofs, computational checks and open problems. Claims of priority would require a separate literature investigation.

<!-- page -->

## The four questions we started with

The preceding note ended with four problems. Here is where each stands, including the distinctions that still matter.

### 1   /   How cheap can the easy task be?

**Improved bound.** For any fixed number of observed rows and any $\alpha>0$, there are matching tasks with costs $o(d^\alpha)$ and $d-o(d)$ on $d$ outputs. The number of inputs stays linear with a constant depending on $\alpha$ and the observation order. A matching rank exponent holds within the incidence construction. The general lower bound is still logarithmic. See §9.1.

### 2   /   How many inputs do triple views require?

**Solved at leading order.** With a fixed easy budget $b\ge2$, the least limiting coefficient of $d^{3/2}$ needed to conceal a cost of $d-o(d)$ is $2/\sqrt{2^{b-1}}$. For two bits this closes the interval from $\sqrt{2/3}$ to $2$ at $\sqrt2$. The proof is in §§10–13.1.

### 3   /   Does majority obey the same dimension bound?

**Yes for disjoint opposing votes.** Arbitrary unweighted thresholds over selected words obey the same lower bound as the earlier OR example. A separate result on absolute correlation needs no voting hypothesis. See §§14–17.2.

### 4   /   Can every acyclic candidate be realized?

**No.** Six labels suffice for a minimal admissible enlargement. The proof of impossibility uses only interval containment. An exhaustive search shows why five cannot suffice under this minimality condition. See §§18–20.1.

### Reading paths

Start with §§1–3 for the cost of processing two instances together, §§5–7.3 for information and algorithms, or §§17.1–17.2 for the shortest independent result. Sections 8–13 study anonymous observations. Sections 14–20 change the model and state their own assumptions.

*Notes.* Asymptotic existence results may use sequences of dimensions. A finite test of an incidence identity does not certify the limiting communication cost.

<!-- page -->

<!-- part I   /   TWO COPIES OF A LINEAR MAP -->

## 1. A computation that gets cheaper in pairs

A sender sees $x\in\mathbb F_2^D$. Reader $i$ needs bit $i$ of $Ax$, where $A$ has $d$ rows. Before seeing $x$, we can assign each raw bit to at most one reader, at no charge. Everyone sees the same $b$ broadcast bits. The **price** $B(A)$ is the smallest $b$ for exact recovery on every input. Encoding and local decoding may be nonlinear. Logarithms are base two.

For this example, fix the assignment. Each of four readers owns the input with its own index. The task matrix is

$$
J=\begin{pmatrix}
1&1&1&1\\
1&1&1&0\\
1&0&1&1\\
1&1&0&1
\end{pmatrix},
\qquad J^2=J+I.
$$

At a fixed message every reader computes a function of one bit. All four such functions are affine. Together their guesses have form $Lx+c$ with $L$ diagonal. The inputs they get right solve $(J+L)x=c$.

Of the 16 possible diagonals, nine give rank four and seven give rank three. Thus each message works on at most two of the 16 inputs. Three bits suffice by choosing $L=\operatorname{diag}(1,1,0,0)$, sending a basis of the rows of $J+L$ evaluated at $x$, and correcting locally.

### Two instances for four bits

Give reader $i$ its own pair $x_i,y_i$. Send the four bits $M=Jx+y$. Every reader can compute its coordinate of both vectors

$$
Jx=M+y,\qquad Jy=JM+M+x+y.
$$

The second identity uses $J^2=J+I$. No reader needs to see another reader's inputs. Fix both copies of inputs 3 and 4. Readers 3 and 4 together can recover the remaining four bits from their requested outputs since the lower left two-by-two minor is invertible. Hence four bits are necessary.

> The same example costs exactly three bits per instance for any number of copies if each answer can use only its own single local bit and the common message. At a fixed message the success sets then multiply.

<!-- page -->

## 1.1. The price of an odd batch

Keep the four-reader matrix and the same ownership as in §1. Allow full local processing across $n$ instances. The **exact** price is

$$
2n+{\bf1}_{n\text{ odd}}.
$$

Pair up the instances and send three bits for a remaining singleton. For necessity, every two-by-two cut between a pair of readers and its complement has rank two, as inspection of the six cuts shows. For a fixed message the successful set therefore projects injectively onto any two input words. Each word lies in $G=\mathbb F_2^n$. At most $|G|^2$ inputs can succeed, so at least $2n$ bits are needed.

### Equality forces linear structure

If $2n$ bits suffice, a successful set of size $|G|^2$ must exist. Every pair of input words then ranges freely and determines the others. Write the four words as $a,b,c,d$ and absorb each diagonal entry into its local table. For this message the equations on the successful set are

$$
b+c+d=f(a),\quad a+c=g(b),\quad a+d=h(c),\quad a+b=k(d).
$$

Since $a,b$ and $a,c$ both range freely without repetition, $g$ is bijective. Substitution gives

$$
h(a+g(b))=f(a)+b+g(b).
$$

Thus every translate difference $h(a+u)+h(a)$ is constant in $a$, by comparing $g(b)=u$ and $g(b')=0$. It follows by evaluation at zero that $H=h+h(0)$ is additive, hence binary linear. Consequently $(I+H)g(b)=b+\text{constant}$, so $I+H$ is invertible and the linear part of $g$ is $P=(I+H)^{-1}$.

Now $d=(I+H)a+HPb+\text{constant}$. Since $k(d)=a+b$, varying $a$ at fixed $b$ forces $k$ affine with linear part $P$. Varying $b$ then gives $PHP=I$, or $H=(I+H)^2$. Thus $H^2+H+I=0$. Every nonzero word has an orbit of size three under $H$, so three divides $2^n-1$. This requires even $n$.

*Notes.* The conclusion concerns exact fixed-length communication with the specified assignment. A one-bit penalty on the batch vanishes in the rate as $n$ grows.

<!-- page -->

## 2. When the wiring can change

For $n$ instances allow one common message. In the **separate** model each answer may use only its private inputs from that instance and the message. Assignments can differ across instances. In the **pooled** model reader $i$ may use all the inputs it owns to compute all $n$ of its answers. The constraint of at most one owner per raw bit applies throughout.

**Theorem.** For a sequence of even $d$ there are invertible binary $d\times d$ matrices $J$ with $J^2=J+I$ and the following bounds, uniform in the number of instances.

| Model | Necessary bits | Sufficient bits |
|---|---:|---:|
| Separate | $n(d-o(d))$ | $nd$ |
| Pooled, even $n$ | $n(d/2-O(\sqrt d))$ | $nd/2$ |
| Pooled, any $n$ | $n(d/2-O(\sqrt d))$ | $\lceil n/2\rceil d$ |

The bounds allow optimization over assignments. With uniform independent inputs, the probability of getting everything right using $b$ bits is at most $2^{b-L}$ for the respective lower bound $L$. Pair the instances as in §1 for the pooled upper bound. The rest of the proof explains why the savings survive arbitrary nonlinear alternatives.

### A random change of basis

Conjugate a direct sum of copies of $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ by a uniformly random invertible binary matrix. Write $J$ for the result. For prescribed pairs $(x_i,y_i)$ such that the $2k$ vectors together are independent,

$$
\Pr[Jx_i=y_i\ \text{for all }i]
=\prod_{i=0}^{k-1}(2^d-2^{2i+1})^{-1}\le 2^{2-dk}\quad(2k\le d).
$$

After $i$ pairs, their span is invariant. In the quotient $J$ has neither fixed nor killed nonzero vectors, by the quadratic identity. So the next image lies outside that span enlarged by the next input. The invertible maps fixing all exposed vectors and that input act transitively there. Conjugation symmetry gives the formula. For the bound, the factors $1-2^{2i+1-d}$ have product at least $1/2$ times $1-\sum_{j\ge1}2^{-2j-1}$ in the worst case, hence greater than $1/4$.

<!-- page -->

## 2.1. Why one copy is expensive

We need a statement about one forced message simultaneously for all assignments and local truth tables. For each such choice let $Z$ be the number of successful inputs, ignoring readers with more than $T$ bits. At most $d/T$ answers are ignored. Counting the wirings and truth tables gives at most

$$
(d+1)^d\,2^{d\,2^T}\quad\text{choices}.
$$

For each choice count ordered $k$-tuples of successes for which $x_1,Jx_1,\ldots,x_k,Jx_k$ are independent. Before choosing $J$ there are $2^{dk}$ possible input tuples, and at most $2^{dk/T}$ output tuples consistent with the tables. By §2 the expected count is at most $4\cdot 2^{dk/T}$.

Conversely, if $Z\ge 2^{2k}$ there are at least $(Z/2)^k$ such tuples. At step $i<k$ no more than $2^{2i}$ choices lie inside the previous invariant span. Every choice outside adds two dimensions, by the quotient argument in §2.

### Simultaneous bound

Take $T=\lfloor(\log\log d)/2\rfloor$ and $k=\lceil\sqrt{d\log d}\rceil$. By Markov's inequality and the union bound, except with probability $2^{-d}$ every choice satisfies

$$
\log\max(1,Z)
\le 2k+1+\frac{d}{T}
+\frac{d\log(d+1)+d\,2^T+d+2}{k}=o(d).
$$

This also bounds the number of actual successes. With separate local reads and a fixed message the $n$ constraints use disjoint instances, so the product is at most $2^{n\,o(d)}$. Taking a union over messages proves the first line of §2, including its probability bound.

*Notes.* The random map is highly constrained. Its image on any vector fixes its image on a second vector. Counting only independent input vectors would miss this dependence. The invariant span lets us count independent pairs instead.

<!-- page -->

## 2.2. A bound for every square submatrix

We will need a simultaneous bound for **every** choice of equally many rows and columns. With probability tending to one, all $s\times s$ submatrices of $J$ have rank at least $s-O(\sqrt d)$, even when their index sets overlap.

Fix row and column sets $S,U$ of size $s$. If the deficiency is $r$, there is an $r$-dimensional space of inputs supported on $U$ whose images vanish on $S$. If $r\ge 2k$, select $k$ ordered inputs from this space with independent input-image pairs. As in §2.1 there are at least $2^{k(2k-1)}$ such tuples.

Before exposing $J$, there are at most $2^{sk}$ possible inputs and $2^{(d-s)k}$ possible images. By §2 the expected number of such paired tuples is at most four. The probability of deficiency at least $2k$ anywhere is at most

$$
4\cdot 2^{2d-k(2k-1)}.
$$

Take $k=\lceil 2\sqrt d\rceil$. This proves the claim simultaneously with §2.1. For rectangular submatrices use a square submatrix of the smaller dimension.

### Why the obvious cut needs care

If ownership is repeated across copies, take the half of the readers with the fewest private inputs. At least half the inputs of every instance are hidden from them. The cut matrix has rank $d/2-O(\sqrt d)$ on each copy. Fix what the readers see. Their missing outputs require at least that many bits per copy.

With different assignments the same half could own every input of one instance and none of another. Then summing those cut ranks can lose half the intended bound. We use a single reader order and a different stopping point for each instance.

*Notes.* No union bound over assignments or batch sizes is needed for the next step. The same property of the single matrix handles all of them at once.

<!-- page -->

## 3. An ordered decoding bound

This argument works for different matrices in different instances. Assign any unused bits to arbitrary readers who may ignore them. Fix one order of readers. For each instance $j$ choose a prefix $S_j$ of that order and let $U_j$ be its unowned inputs, meaning the inputs owned outside that prefix. Set $r_j=\operatorname{rank} A^j_{S_j,U_j}$.

**Lemma.** Even with pooled reads, any exact message costs at least $\sum_j r_j$ bits. Under uniform inputs each fixed message succeeds on at most a fraction $2^{-\sum_j r_j}$.

Select $r_j$ independent columns of each cut. Reveal all raw bits except those columns. Process the prefixes in increasing order of length. At a prefix, all selected bits belonging to any still unprocessed instance are owned outside that prefix. Every private bit its readers need is therefore known, including any already reconstructed. Given the message we can compute their outputs. On successful inputs the linear equations determine this instance's selected bits uniquely. Continuing recovers every hidden bit, proving the count.

<!-- figure cuts -->

*Figure 1.* Dark cells are the prefix. Dots mark owners of selected bits. Solve in order of the marked cuts. Bits hidden for the later equations are unavailable to the earlier readers anyway.

### Choosing the cuts

For each instance give reader $i$ weight one plus its number of inputs in that instance. The total is $2d$. Stop at the longest prefix of weight at most $d$. Its size $s$ is at most the number of inputs owned outside. Its rank contribution is therefore at least $s-O(\sqrt d)$ by §2.2.

Reverse the order. The two prefix lengths add to at least $d-1$, because at most the reader crossing the midpoint is excluded from both. One of the two orders has total length at least $n(d-1)/2$. The lemma now proves the pooled bound of §2.

<!-- page -->

## 4. The same example with errors

For fixed $0\le\rho\le1/2$, require at most $\rho nd$ incorrect output bits on the whole batch. Let $h$ denote binary entropy. For the maps in §2 and separate reads, a uniform input satisfies the requirement with probability at most

$$
\min\{1,2^{b-nd(1-h(\rho))+n\,o(d)}\}.
$$

Indeed apply §2.1 separately to every possible error vector by flipping the designated answers of the local tables. There are at most $2^{nd h(\rho)}$ such vectors. The leading rate $d(1-h(\rho))$ per instance suffices even for worst-case error, up to $o(d)$. Cover the output cube by Hamming balls as in §5. A radius $\lfloor\rho nd\rfloor$ ball has log size $nd\,h(\rho)+o(nd)$ by the largest binomial term.

### A lower bound with pooled reads

For this paragraph use the natural assignment throughout. For every half-set $S$ of readers, condition on their own inputs. Their $nd/2$ requested bits have conditional entropy at least $n(d/2-O(\sqrt d))$ by §2.2 and uniformity. Given the message and their private inputs, the error vector specifies their answers. If the overall expected fraction of errors is at most $\rho$, choose a half-set with average error at most $\rho$. Subadditivity and concavity then give

$$
b\ge (nd/2)(1-h(\rho))-O(n\sqrt d).
$$

For even $n$ the sender can always choose the better of the exact pair protocol and ordinary output covering. Time sharing gives the lower convex envelope of these two achievable rates as an upper bound. They do not settle the pooled distortion curve.

### An exact endpoint under natural ownership

One can insist that the first half of the rows see the second half of the columns with full rank. Expose images of successive second-half basis vectors. Conditional on the preceding projections being independent, the excluded span in §2 projects inside their span. At step $i$ the chance of extending is at least $1-2^{i-d/2}$. Their product is bounded below by a positive constant. Hence this event intersects both high-probability properties in §2. The half-rate bound is then exact at zero error for even batches with this assignment.

<!-- page -->

<!-- part II   /   INFORMATION AND PREDICTION -->

## 5. A covering problem behind the message

Fix an assignment, with disjoint sets $S_i$ of bit indices. A choice of local tables $f$ returns $f_i(x_{S_i})$. Write $w_f(x)$ for the number of wrong bits relative to $Ax$. Put

$$
p_e=\max_f\Pr[w_f(X)\le e],\qquad X\text{ uniform}.
$$

**One-shot bound.** With $M$ messages the optimal uniform success probability lies between $1-(1-p_e)^M$ and $\min(1,Mp_e)$. The number $M_*$ needed to succeed everywhere satisfies

$$
1/p_e\le M_*\le\left\lceil(1+D\ln 2)/p_e\right\rceil.
$$

One message selects one table collection, giving the union bound. For a shift $a$, replace $f_i(u)$ by $f_i(u+a_{S_i})+(Aa)_i$. This translates the successful set by $a$. With $M$ independent uniform translates of a maximizing set, each point is missed with probability $(1-p_e)^M$. Send the index of a covering set whenever possible. The expected number missed is less than one at the stated upper bound, so some selection covers the cube.

### Zero errors and a graph

Join two inputs if some reader sees identical private bits and needs different answers. A set can use a single message exactly when it is independent in this graph. Indeed each reader can fill its table consistently on that set. Thus $M_*$ is its chromatic number and $2^Dp_0$ its independence number. Translation makes the graph vertex-transitive. Giving every translate of a largest independent set equal weight to cover each vertex once shows that $1/p_0$ is the fractional chromatic number.

With $n$ copies under separate reads, the maximal success probability at one message is $p_0^n$. Thus the exact asymptotic price per copy is $-\log p_0$. Pooling local bits changes which sets one message can cover, as §1 shows.

*Notes.* The graph reformulation and the distinction between treating instances individually and using blocks have a long history in source and index coding. See §22.

<!-- page -->

## 6. The entire distortion curve from one copy

For separate reads repeat the fixed assignment. Measure distortion $\Delta$ in **wrong answers per instance**, from zero to $d$. Define

$$
Z(s)=\max_f\,2^{-D}\sum_x 2^{-s w_f(x)},\qquad
R(\Delta)=\sup_{s\ge0}\{-s\Delta-\log Z(s)\}.
$$

**Theorem.** The least asymptotic broadcast rate with total errors at most $\lfloor n\Delta\rfloor$ on every input is $R(\Delta)$. The same rate holds for expected distortion under uniform inputs. At rate $r<R(\Delta)$ the chance of meeting the error budget is $2^{-n(R(\Delta)-r)+o(n)}$ under optimal coding.

For a fixed list of $n$ tables, exponential Markov bounds its success by $2^{sn\Delta}Z(s)^n$. Optimize and sum over messages. For expected distortion let $F$ be the selected list. Compare the conditional law of inputs given $F$ with the probability proportional to $2^{-s\sum_j w_{F_j}(x_j)}$. Nonnegative relative entropy gives

$$
H(X^n\mid F)\le nD+n\log Z(s)+sn\Delta .
$$

Since $H(F)\ge I(X^n;F)$, this proves the expected-error converse too.

### Attaining the exponent

At zero distortion take $s\to\infty$ and use §5. When $\Delta$ is at least the smallest unweighted mean error, a minimizing table repeated $n$ times succeeds on $2^{-o(n)}$ of the inputs. At equality this follows by rounding the uniform type toward lower error, as on the next page.

Otherwise $0<\Delta<\min_f\mathbb E w_f$. A finite positive $s$ attains the supremum. Indeed the objective has positive right derivative at zero and tends to minus infinity since $Z(s)\ge2^{-D}$. Each function $\log\mathbb E 2^{-s w_f}$ is convex with derivative the negative mean error under the corresponding tilted probability. At a maximum of the objective, the smallest and largest tilted means of the maximizing tables bracket $\Delta$.

<!-- page -->

## 6.1. Why two table choices suffice

Choose at most two maximizing tables and proportions so that their tilted means average to $\Delta$. For a maximizing table $f$ the tilted law on inputs is

$$
Q_f(x)=\frac{2^{-s w_f(x)}}{2^D Z(s)},\qquad
D-H(Q_f)=-s\,\mathbb E_{Q_f} w_f-\log Z(s).
$$

Use the two tables in the chosen proportions of positions, rounding toward the smaller mean. Within each positive-sized part, round down the desired counts of each word and give the remaining counts to a word of least error. This never raises the mean. For fixed alphabets the change in each frequency tends to zero. The multinomial formula gives $2^{mH(Q_f)+o(m)}$ inputs of the rounded type on $m$ positions.

Multiply the counts and divide by $2^{nD}$. A fixed message now succeeds on at least $2^{-nR(\Delta)-o(n)}$ of the cube. For the large-distortion case use $s=0$ and one table minimizing mean error. Translate in the product space by §5. The extra factor $1+nD\ln2$ for full coverage has vanishing log cost per instance, and the random-cover bound gives the stated success exponent.

### The four-reader example

For §1, let $z=2^{-s}$. Direct enumeration of diagonal choices gives

$$
16 Z(s)=\max\{(1+z)^4,\ 2+2z+6z^2+6z^3,\ 2+12z^2+2z^4\}.
$$

The middle polynomial wins on $0\le z\le1$. Its advantages factor as $(1-z)^3(1+z)$ and $2z(1-z)^3$. Constant offsets cannot improve the sum, since the Fourier expansion of $z^{|u|}$ has nonnegative coefficients and the output before the offset is uniform on a subspace. Section 7 gives the expansion.

At $\Delta=0$ the price is three. At $\Delta=2$ a fixed guess suffices on average and a subexponential number of guesses covers every batch. Between them the formula determines the full rate with one real parameter.

*Notes.* The two table choices refer to the composition of one successful set. Its translates can require exponentially many distinct messages. The limit here fixes $A$ and sends $n$ to infinity.

<!-- page -->

## 6.2. Exact distortion with reads in pairs

Let each reader in §1 use its two private inputs together, with the common message allowed to cover arbitrarily many independent pairs. Put $z=2^{-s}$. For the eight requested bits in a pair, the exact generating function is

$$
Z_2(s)=\frac{1+3z^3+7z^4+4z^5+z^7}{16}.
$$

The achievable and necessary rate **per instance** is $\sup_{s\ge0}\{-s\Delta-\tfrac12\log Z_2(s)\}$ by §6 applied to pairs. This is a computer-assisted finite maximization. Each reader can use any function from four local states to four output states.

### A certificate with integer coefficients

Predict $(y_i,x_i+y_i)$ at each reader. The errors are $(M,(I+J)M)$ with $M=Jx+y$ uniform. Enumerating its 16 values gives the displayed polynomial. Let $c$ be the number of correct bits. For each table combination compute the nine integers $a_k=\sum_{x,y}\binom ck$. These predict the sum of $z^{8-c}$ via the identity

$$
z^{8-c}=\sum_{k=0}^8\binom ck z^{8-k}(1-z)^k.
$$

All factors are nonnegative. The program in the package checks that the displayed predictor simultaneously maximizes every $a_k$, with vector

$$
(256,1024,1792,1888,1472,944,448,128,16).
$$

Translate inputs as in §5, shifting only readers 3 and 4. By the invertible cut this lets us normalize the first two readers' guesses at local zero to zero. Enumerate the $64^2\cdot256$ choices at readers 1–3. For each of the four local states of reader 4, compute the four possible contribution vectors. Discard any dominated componentwise, keeping one copy of ties. Enumerate sums of the survivors and retain the maximal vectors. Exactly one remains, the one above.

This proves the curve for local windows of size two. With unrestricted windows an upper bound is this same curve. The half-set argument of §4 gives the lower bound $2(1-h(\Delta/4))$ for $0\le\Delta\le2$, since all six cuts have full rank.

<!-- page -->

## 7. What can nonlinear local tables buy?

Fix disjoint ownership and one instance. Write $\ell$ for the minimum binary rank of $A+L$ over matrices $L$ with row $i$ supported on $S_i$. This is the linear broadcast price. Send a basis of the residual and correct locally. Conversely, any linear broadcast and linear decoder give such a factorization.

Let $Z_{\rm lin}$ restrict §6 to linear local guesses. Form a random $d$-vector $U$ with independent coordinates of probability $(1-2^{-s})/2$ of being one. Set $v=A^\top U$. Let $E$ require $v$ to vanish on unassigned inputs and on every $S_i$ with $U_i=0$. Then

$$
Z_{\rm lin}(s)\le Z(s)\le
\sqrt{\Pr(E)\,Z_{\rm lin}(s)}.
$$

**Proof.** Write $g_i=(-1)^{f_i}$, and use normalized Fourier coefficients $\widehat g_i(a)=\mathbb E_y\, g_i(y)(-1)^{a\cdot y}$. For an error vector $u$, $2^{-s|u|}=\mathbb E_U(-1)^{U\cdot u}$. Independence across owners gives

$$
\mathbb E_X 2^{-s w_f(X)}
=\mathbb E_U\left[{\bf1}_E\prod_{i:U_i=1}\widehat g_i(v_{S_i})\right].
$$

Apply Cauchy–Schwarz with the indicator. For the second factor sample row $i$ of $L$ independently with probabilities $\widehat g_i(a)^2$, which sum to one by Parseval. The expectation of the indicator times the squared product is the probability that $(A+L)^\top U=0$, averaged over $L$. By the same expansion it is at most $Z_{\rm lin}(s)$. This proves the bound.

### A lower bound on broadcast length

As $s\to\infty$, $U$ becomes uniform and $Z_{\rm lin}\to2^{-\ell}$. Thus every exact nonlinear protocol with this assignment costs at least

$$
-\log p_0\ \ge\ \tfrac12\big(\ell-\log\Pr_{\rm uniform}(E)\big)\ \ge\ \ell/2.
$$

Optimizing over assignments preserves the factor two. Here every reader requests one bit. The argument samples a single row at each reader and does not justify the same bound for arbitrary vector outputs.

<!-- page -->

## 7.1. Deciding whether a budget suffices

Return to a single exact instance with freely chosen ownership. A different computational question is whether $B(A)\le b$ can be decided in time $f(b)$ times a fixed polynomial in the input size. The truth tables being optimized can originally have exponentially many entries.

**Theorem.** Put $K=2^b$. There is such an algorithm. Its search over truth tables needs only an equivalent instance with $O(K^3)$ rows and $O(K^4)$ inputs. The bound is for decidability and is far too large for routine numerical use.

First delete zero columns and retain just one column of each distinct nonzero kind. Restriction cannot increase the price. Conversely the sender and the retained column's owner can replace all copies by their XOR, assigning all of them to that owner.

### Find a cover of the columns

Any successful protocol places all columns in $K$ radius-one Hamming balls. For input equal to unit $j$, evaluate the decoders at the actual message but all local inputs zero. The resulting column $U_j$ depends only on that message and differs from column $j$ at most at its owner.

Find **any** such cover or reject. Maintain up to $K$ centers, each either fixed or specified by just its first point. Take a point not covered by fixed centers and not itself a first point. Branch on starting a new center there, or using a pending center. In the latter case the two distinct points admit at most two common centers, by direct inspection at distances one and two. Branch on these and fix that center. At completion make any pending point its own center.

The depth is at most $2K$, with branching at most $2K+1$. A feasible cover has a consistent branch, since already covered points require no further commitment. Assign each column a covering center and discard unused centers. Write $C$ for this matrix of centers. Each column either equals its center or is its center with row $i$ flipped. In the latter case call it attached to $i$.

*Notes.* Both computing the center cover and solving the eventual reduced problem can take superpolynomial time in $b$. The exponent of the polynomial in the original matrix size is independent of $b$.

<!-- page -->

## 7.2. Why an arbitrary cover works

For a yes instance compare the chosen centers $C$ with the protocol centers $U$. The binary rank of $C+U$ is at most $2K$, and each column has weight at most two. A column basis therefore confines all differences to some set $E$ of at most $4K$ rows. Off $E$, every attached column must be owned by the row to which it is attached. Otherwise the forced and actual entries at that row would agree.

Record the values at each row of the at most $K$ chosen centers. Call this its signature. There are at most $6K$ distinct signatures in a yes instance. Indeed set aside the owners of a column basis of $U$, at most $K$ readers. On inputs supported on the basis positions, every other reader sees zero. Its projected output vector therefore ranges over at most $K$ possibilities. These outputs are all combinations of the projected basis columns. Hence $U$ on these readers has rank at most $b$, giving at most $K$ different rows. Restore the set-aside readers and $E$. Reject if the signature bound fails.

### The reduction

Within each signature, for each center, reserve up to $4K+1$ distinct rows with a column attached at that center, taking them all if necessary. Keep the union of those reserves. In addition retain up to

$$
H=4K+(4K^2+K)+1
$$

other rows of that signature. Delete the remaining rows and the columns attached to them. Keep the center-only columns. This leaves at most $6K[K(4K+1)+H]$ rows and at most $K$ columns per retained row plus $K$ more. Do not merge again during the proof, since columns becoming identical under projection can have different jobs.

A full solution restricts to the reduced problem by setting deleted inputs to zero. To prove the converse we must recover a protocol even if the solution found on the reduced problem chooses surprising owners. This is why the reduction saved both the reserves and the $H$ extra rows.

<!-- page -->

## 7.3. Restoring the deleted readers

Run the comparison of §7.2 on the **reduced** solution and the restricted centers. It again supplies an exceptional set $E$ of at most $4K$ retained rows. At most $4K^2+K$ inputs are attached to exceptional rows or have no attachment. All other inputs must be owned by their attachment row.

In every signature with deletions, choose one of its $H$ unreserved retained readers outside $E$ that owns none of those exceptional inputs. Such a reader exists by counting. Call it the witness. It owns only its attached inputs. For every center with a column attached to the witness or a deleted row, all $4K+1$ reserves for that center exist in this signature. Choose one outside $E$. Its attached column at that center will be used to collect a parity.

### What the sender does

Given the full input, set the witness's attached bits to zero in the simulated small input. For each center XOR their former values and the deleted bits of that center into its chosen reserve bit. Do this for every affected signature, using a different column for each signature and center pair. Run the small encoder. The parity of **all inputs at each center** is unchanged.

For an affected signature, the witness's small decoder at zero local data gives the common center contribution to its outputs. Every reader there outside $E$, including restored readers, can compute this from the message and add its own actual attachment parity. Assign all newly restored bits to their own rows.

All remaining readers use the small decoders unchanged. Every altered retained bit was owned by a witness or a chosen reserve outside $E$ in an affected signature. No remaining reader sees a changed private input or has a changed attachment. This proves the equivalence. Enumerating assignments and truth tables on the bounded instance completes the algorithm.

> This argument gives a constructive extension of the small protocol. It does not assume that a linear protocol is optimal or require finding the original protocol's centers.

<!-- page -->

<!-- part III   /   UNNAMED INPUTS -->

## 8. Breaking the square-root bound

For a set of named output rows, keep their entries and forget the order of the input columns. The resulting multiset is a **view**. It specifies all single-input effects on the chosen outputs up to a renaming of inputs. Renamings can differ between views. Matching all views through order $t$ is equivalent to matching all counts of joint ones through order $t$ and the input count, by inclusion-exclusion.

**Theorem.** Fix $t\ge 1$ and $m\ge 2$. There are pairs of onto binary linear tasks with $d$ outputs, all inputs active, matching views through order $t$, and

$$
\begin{aligned}
D&=(2^{t(m-1)}+1)d,\\
B_{\rm easy}&=O_{t,m}\big(d^{1/m}(\log d)^{2-2/m}\big),\\
B_{\rm hard}&=d-o(d).
\end{aligned}
$$

In particular for every fixed $\alpha>0$ the easy cost can be $o(d^\alpha)$ at a constant input ratio depending on $\alpha,t$. The order of these quantifiers matters. This alone does not produce a single linear-size family with subpolynomial cost.

### From the plane to polynomial evaluation

Take all $L=p^m$ polynomials of degree below $m$ over a prime field of order $p$. Regard them as points. Use $k=t(m-1)+1$ distinct evaluation arguments, taking $p\ge k$. For point $a$, the $j$th set through it consists of polynomials $x$ satisfying $x(j)=a(j)$, with $j$ ranging over the chosen arguments. Denote its indicator by $\ell_{a,j}$.

Each other point belongs to at most $m-1$ of these sets, since a nonzero polynomial of degree below $m$ has at most $m-1$ roots. Thus any $t$ other points together miss one of them. When $m=2$, this recovers the earlier line construction. With larger $m$ the sets can overlap far away from $a$.

*Notes.* These incidence sets are the familiar polynomial construction from sparse group testing. The use here is to switch between two lists of columns without changing any of the permitted views.

<!-- page -->

## 8.1. The two lists

For every point $a$ and subset $J$ of the $k$ arguments, make the binary column

$$
v_{a,J}=e_a+\sum_{j\in J}(\ell_{a,j}+e_a).
$$

Keep odd-sized $J$ on the easy side and even-sized $J$ on the hard side. Every column is one at $a$. Elsewhere it gives the parity of the chosen agreements. For any view on at most $t$ points, toggle an argument missed by all inspected points other than $a$. This pairs the lists with identical observations, even when $a$ itself is inspected.

<!-- figure selectors -->

*Figure 2.* Four quadratic competitors to the zero polynomial over the field of order 11. The colored entries indicate roots. Each competitor can cover two arguments, leaving at least one of nine available for the toggle.

### Expand the points

Replace each point $x$ by $q$ output rows. Choose an independent uniform binary $q\times q$ matrix $R^x$ for each. Replace each base column by $q$ columns, indexed by $h$. Their entries in rows $(x,i)$ are

$$
v_{a,J}(x)R^x_{ih}.
$$

The toggle still works at fixed $a,h$. Each odd base column is a sum of whole evaluation sets. Across all $a$ there are only $kp$ such sets. Broadcast one parity for each set and $h$, giving a cost at most $kpq$. The even columns at $J=\varnothing$ contain the whole block diagonal task with blocks $R^a$.

Set $q=\lceil(\log L)^2\rceil$, so $d=Lq$. The chance that any matrix column vanishes is at most $Lq2^{-q}=o(1)$, so we may ensure activity. Add the $d$ unit columns on each side for surjectivity and assign each privately. This gives the input count and easy bound of §8. The hard bound follows next.

<!-- page -->

## 8.2. Why the hard blocks survive rewiring

Here is the counting lemma from the preceding note, included because inputs from one block can be assigned to readers of another. Freeze every input except the block diagonal subtask. Ignoring readers with more than $T$ bits as in §2.1, fix one collection of tables and a wiring. Write $Z$ for the number of correct inputs at those tables.

Expand $\mathbb E Z^K$ over ordered tuples of $K$ full inputs. In each block these form a $q\times K$ matrix. There are at most $2^{qr+rK}$ such matrices of rank $r$ by factoring through $r$ dimensions. On $r$ independent columns the outputs of the random block are independent uniform $q$-vectors. For the fixed tuple, all guesses are already determined, regardless of wiring. Each ignored reader costs at most $K$ constraints. Hence

$$
\mathbb E Z^K\le 2^{Kd/T}
\left[\sum_{r=0}^{\min(q,K)}2^{qr+rK}2^{-qr}\right]^L
\le 2^{Kd/T}[(K+1)2^{K^2}]^L.
$$

Combine Markov's inequality with the choice count of §2.1. Except with probability $2^{-d}$, simultaneously for every retained table collection,

$$
\frac{\log\max(1,Z)}d\le
\frac1T+\frac Kq+\frac{\log(K+1)}{qK}
+\frac{\log(d+1)+2^T+1}{K}.
$$

Take $K=\lceil\sqrt{q\log d}\rceil$ and $T=\lfloor(\log\log d)/2\rfloor$. This tends to zero whenever $q/\log d\to\infty$. Each message accounts for at most $2^{o(d)}$ inputs. Covering all $2^d$ inputs requires $d-o(d)$ bits.

### Robustness to error

At a fixed nonzero error fraction $\rho<1/2$, the same argument as §4 gives a lower bound of $d(1-h(\rho))-o(d)$ for the uniform block subtask. Independently fixing the other columns just translates answers and fixes some local inputs. Averaging over those choices gives the same success bound on the full hard task under uniform input.

<!-- page -->

## 9. When the exponent is forced

Suppose a binary subspace of dimension $r$ on $L$ points supplies $k$ indicator vectors through each point $a$. Assume that any $t$ other points together miss at least one of these sets. The sets need not come from polynomials.

Partition the $k$ sets into at most $t$ packets, each of size at most $m=\lceil k/t\rceil$. At least one packet intersects in precisely $\{a\}$. Otherwise choose another point in the intersection of each packet and all $k$ sets have been hit. Thus every unit is the coordinatewise product of at most $m$ vectors in the space.

Expand in a basis and remove repeated factors by idempotence. All $L$ units are in the span of the resulting square-free monomials, so

$$
L\le\sum_{j=1}^m\binom rj.
$$

This gives $r=\Omega_m(L^{1/m})$. Section 8 has $\lceil k/t\rceil=m$ and span at most $kp$. Thus the base rank exponent is sharp for the entire stated class of constructions. This is a rank bound for the incidence space. Other ways of matching views, or other ways to implement the resulting computation, could do better.

| $t=4$ | Sets per point | Inputs per output | Base rank exponent |
|---|---:|---:|---:|
| Linear polynomials | 5 | 17 | $1/2$ |
| Quadratic | 9 | 257 | $1/3$ |
| Cubic | 13 | 4,097 | $1/4$ |
| Quartic | 17 | 65,537 | $1/5$ |

### Allowing a slowly growing input ratio

Take primes $p\to\infty$, $m=1+\lfloor(p-1)/t\rfloor$ and $q=\lceil\log L\,\log\log L\rceil$. Now $p=\Theta_t(\log d/\log\log d)$ since $\log L=m\log p$. The same proof yields

$$
D=d\exp(O_t(\log d/\log\log d)),\qquad
B_{\rm easy}=O_t((\log d)^3/\log\log d).
$$

Thus the distinction between linear and nearly linear input count matters already at the scale of this explicit family.

<!-- page -->

## 9.1. Where the general lower bound stands

Suppose the easy price is $b$. The basis argument of §7.2 removes at most $2^b$ readers. On all remaining rows $i$, the easy entries are

$$
A_{ij}=\langle v_i,u_j\rangle+E_{ij},\qquad |E_{\cdot j}|\le1,
$$

for binary labels and tags of length $b$. Indeed the matrix $U$ of forced answers has rank at most $b$ there, and its columns differ from the originals only at their owners. At most $2^b-1$ readers need be removed since the message used at zero has forced answers zero.

Group rows by their labels. Every easy column is constant on every group with at most one correction in total. For each column, in group $g$ let $w_g$ be its weight and $n_g$ the size of that group. The polynomial

$$
\sum_g w_g(w_g-1)(n_g-w_g)(n_g-w_g-1)
+\sum_{g\ne h}w_g(n_g-w_g)w_h(n_h-w_h)
$$

is nonnegative and vanishes exactly for this property. The total over all columns is determined by views through order four. Thus it also vanishes at every column of the hard task whenever four-row views agree.

Broadcast the exceptional answers and one parity per group of its common column values. Route each correction locally. This proves $B_{\rm hard}\le 2^{b+1}-1$ and hence

$$
B_{\rm easy}\ge\log(B_{\rm hard}+1)-1.
$$

### A more precise remaining question

For a fixed ratio $D/d\le C$, define the infimum of achievable growth exponents $\limsup\log(1+B_{\rm easy})/\log d$ along matching sequences with hard cost $d-o(d)$. Section 8 drives this infimum toward zero as $C$ grows. Does it reach zero at a finite $C$ for order four? If it does, a second question is whether the logarithmic lower bound is tight there. Section 9 excludes the simplest fixed-length toggle route to that rank scale.

<!-- page -->

## 10. Three observations and a fixed budget

At order three the hard cost can approach $d$ with the easy price held fixed. This part determines the least leading coefficient of $D/d^{3/2}$ for every fixed $b\ge2$. We first collect the ingredients needed from the previous note. Use the labels of §9.1. All asymptotics here have $d\to\infty$.

Within one large label group of size $s$, let $u_i$ count the easy corrections at row $i$. The notation $u_i$ now denotes a count, not a tag. Across groups these counts sum to at most $D$. For distinct hard rows $v_i,v_j$ within this group, pair matching yields

$$
\|v_i-v_j\|_2^2=u_i+u_j,\qquad
\left\|\sum_i a_i v_i\right\|_2^2=\sum_i u_i a_i^2\quad\text{if }\sum_i a_i=0.
$$

The second formula follows by expanding distances. Complementing any columns within the group preserves both formulas. If $u_i=0$, complement to make this row zero. The other supports then become disjoint, giving the group price at most one bit. All other answers can be sent directly.

### Orienting the columns

Otherwise put $w_i=1/u_i$, $W=\sum w_i\ge s^2/D$. Complement to make each column's mass $z=\sum w_i c_i\le W/2$. Substitution of $a_i=w_i(c_i-z/W)$ gives $[z(1-z/W)]^2\le z(1-z/W)$. Consequently $z\le2$ and then $z\le1+4/W$.

For oriented row supports $B_i$ put $e_i=(|B_i|-u_i)/2$ and $E=\sum_i w_i e_i$. Then $|B_i\cap B_j|=e_i+e_j$. At most one $e_i$ is negative and its weighted value is at least $-1/2$. Summing the diagonal and pair terms of the squared masses gives

$$
W(1+2E)=\sum_c z_c^2\le(1+4/W)(s+2E).
$$

Thus $E=O(s/W)$ for growing $W$. Rows with $e_i=0$ have mutually disjoint oriented supports, so a single parity serves them. These are the weighted estimates used in §11.

<!-- page -->

## 10.1. Building a hard list with pair count one

A list reaching all $2^s$ outputs by sums of at most $h=o(s)$ columns has price $s-o(s)$. Under one forced message its answers on inputs of weight at most $h$ are within distance $h$ of its forced answer at zero, because each flipped bit has at most one owner. The ball has size at most $\sum_{j\le h}\binom sj=2^{o(s)}$.

Take a large prime $t$, $p=t^2$ and $s=p^2$. Label rows by points in the plane over the field of size $p$. Include the $p^2$ lines $y=ax+b$, grouped by slope. Each pair at distinct first coordinates occurs once. Inside each vertical group repeat the construction over the field of size $t$. Only pairs within final groups of size $t$ remain.

### Packing inside a final group

Forbid any prescribed $O_b(t)$ pairs. For fixed $k\ge4$ sample $\lceil10(2k)^k t\rceil$ independent uniform $k$-sets. Each subset of size $\lceil t/k\rceil$ contains a draw with probability at least $(2k)^{-k}$ per trial for large $t$. If $N$ counts contained draws, then

$$
\Pr(N<t)\le 2^t\mathbb E 2^{-N}\le 2^t\exp(-5t).
$$

A union bound covers all subsets. The expected number of draws hitting a forbidden pair plus the expected number of pairs of draws intersecting twice or more is $O_{k,b}(1)$, by the inclusion probability $k(k-1)/(t(t-1))$ of a fixed pair. Fewer than $t$ deletions can therefore remove all conflicts while keeping a draw in every such subset.

Greedy disjoint removal and singletons express any target set using at most $2t/k$ pieces. Let $k$ grow sufficiently slowly with $t$. Include all singletons and fill every uncovered pair with its pair column. Across all final groups the number of flips needed is $o(s)$. Denote the entire list by $\mathcal C$. It has $O(st)$ columns, row degrees $p+O(t)$ and

$$
A=\sum_{c\in\mathcal C}(|c|-1)=p^3+O(st).
$$

<!-- page -->

## 10.2. Balancing the lists

For any fixed positive integer $M$ we may arrange that

$$
R=\frac{A-(s-1)}{s-2}\quad\text{is integral with }R+1\equiv0\pmod M .
$$

In each final group reserve the pairs in all translates modulo $t$ of $\{0,a,3a\}$ for $a=4^j$, $0\le j<M$. The signed differences $\pm a,\pm2a,\pm3a$ are distinct across shapes for large $t$. Reserve also the pairs of cyclic difference $4^M$. These are the forbidden pairs of §10.1, covered individually. Each reserved triangle can replace its three pair columns with the triple, preserving pair counts and lowering $A$ by one. The $Ms$ available substitutions suffice. The last $s$ extra pairs stay available.

### A one-bit pair construction

For $M=1$, the easy list has $R$ copies of every column omitting one row. The hard list has $\mathcal C$ and $A-s$ full columns. Both have pair count $(s-2)R$ and total excess $\sum_c(|c|-1)=s(s-2)R$. Top up lower degrees with singletons. The number of columns now agrees since it is the total degree minus the excess. Each degree gap was $O(t)$ because $R=p+O(t)$. All columns are active. A parity and private corrections suffice on the easy side, while §10.1 applies on the hard side.

### The tables used later for several groups

At an active tag with prescribed positive degree difference $T$ and integer $z>T$, use $z-T$ copies per omission on the easy side. On the hard side use $z$ empty and $s(z-T)-z$ full local columns, assuming this last count is nonnegative. Lengths agree, and easy minus hard degree is $T$.

At an inactive tag with difference $-F$, start with the specified hard columns. Top up every hard degree to at least $F$ by singletons. Give the easy list each resulting degree minus $F$ using singletons. Pad the shorter list by local zeros. No padding is needed if initial hard excess was $sF$. Tag values on external groups are identical on both sides for equal tag counts.

<!-- page -->

## 11. The exact threshold for triples

**Theorem.** Fix $b\ge2$ and put $m=2^{b-1}$. If the easy task costs at most $b$ bits, the hard task costs $d-o(d)$ and all triple views agree, then

$$
D\ge\left(\frac{2}{\sqrt m}-o(1)\right)d^{3/2}.
$$

The leading coefficient is attainable with all inputs active and both maps onto. For two bits it is $\sqrt2$.

The lower bound comes from two restrictions. Within a group, a pair of rows must meet just as often with each common sign. Across groups, having too many distinct labels forces some of the meeting columns to occur twice, even after restricting them to two groups at once.

### Keeping rows with bounded counts

We may suppose $D=O(d^{3/2})$. Use the labels of §9.1, passing to a subsequence with limiting group proportions. Discard the exceptional readers and groups of size $o(d)$. The zero group is negligible since it has disjoint supports. For each remaining group apply the weighted orientation of §10. No $u_i$ can vanish, and $e_i=0$ on only $o(d)$ rows, since either case would save too many answers. Drop those rows and at most one negative $e_i$ per group.

Fix a small $\epsilon>0$. We can keep all but $\epsilon d+o(d)$ rows with

$$
0<u_i\le K\sqrt d,\qquad 0<e_i\le K
$$

for a constant $K$ depending on $\epsilon$ and the sequence. Indeed $\sum u_i\le D$, and in each large group $W=\Omega(\sqrt d)$, so §10 gives $\sum_{e_i>0} e_i/u_i=O(\sqrt d)$. First bound $u_i$, then bound $e_i$. Choose $\epsilon$ small enough to keep every large group of order $d$. Each oriented column now contains $O(\sqrt d)$ rows per group by the weighted mass bound. Each retained row occurs in $u_i+2e_i=O(\sqrt d)$ such columns.

<!-- page -->

## 11.1. Triple views balance the two signs

Encode a bit $u$ by $(-1)^u$. In one group write each hard sign entry as $z_c(1-2x_{ic})$, where $x_{ic}$ is the oriented bit in column $c$ and $z_c$ the common sign. Let $S_I$ sum $z_c$ over columns with $x_{ic}=1$ for every $i\in I$, including $S_\varnothing=\sum_c z_c$. Use primes for the easy group with its tag signs. Then $S'_I=0$ for $|I|\ge2$, since there is at most one local correction.

Put $\lambda=(S_\varnothing-S'_\varnothing)/2$. Single-row agreement gives $S_i-S'_i=\lambda$. Expanding the product of three signs and using triple agreement yields

$$
S_{ij}+S_{ik}+S_{jk}-2S_{ijk}=\lambda.
$$

For each pair, only $O(\sqrt d)$ third rows can have a common column with it. Indeed the pair meets $e_i+e_j=O(1)$ times, and the column sizes are bounded as in §11.

### From a sparse exception to exact cancellation

Compare rows $i,i'$ and write $a_j=S_{ij}-S_{i'j}$ for the other rows. For each $j$, all but $O(\sqrt d)$ choices of $k$ give $a_j+a_k=0$ by subtraction. Any two $j$ have a common such $k$, so the $a_j$ are equal, and therefore zero. By symmetry all $S_{ij}$ are one constant. A triple with no common column fixes $\lambda$ at three times that constant, so every $S_{ijk}$ vanishes.

Fix $i$ and let $y_c$ be the oriented column on the other rows. The matrix

$$
\sum_{c:x_{ic}=1} z_c y_c y_c^\top
$$

has zero off-diagonal entries and constant diagonal $S_{ij}$. Its real rank is $O(\sqrt d)$, smaller than its dimension. Thus $S_{ij}=0$. Each sign accounts for exactly $(e_i+e_j)/2$ meetings. In particular every $e_i$ is an integer, since twice $e_i$ is the sum of two pair counts minus a third, all even.

<!-- page -->

## 11.2. How much each sign costs

We use a weighted column bound for a binary matrix $X$, with rows in one or more groups. Suppose that whenever real coefficients $a_i$ sum to zero separately in each group,

$$
\|a^\top X\|^2\le\sum_i h_i a_i^2,
\qquad 0\le h_i=O(\sqrt d).
$$

For fixed $\eta>0$ put $w_i=1/(h_i+\eta\sqrt d)$. For group $G$ let $W_G=\sum_{i\in G}w_i$. In a column $c$ let $z_G=\sum_{i\in G}w_i X_{ic}$. Each $W_G$ is of order $\sqrt d$ and each $z_G=O(1)$ because our columns have size $O(\sqrt d)$.

Take $a_i=w_i(X_{ic}-z_G/W_G)$ in each group. The selected coordinate of $a^\top X$ is $L=\sum_G z_G(1-z_G/W_G)$, and the right side is at most $L$. If the column occurs at least $k$ times, then $kL^2\le L$. In particular

$$
\sum_G z_G\le 1/k+o(1).
$$

### Applying the bound to one sign

Take one sign of one group of size $s$. Let $X$ be the columns of that sign, $h_i$ their row weights, and $a$ a lower bound for all $e_i$ in this group. The off-diagonal Gram entries are $(e_i+e_j)/2$, so the quadratic form on zero-sum vectors has diagonal coefficients $h_i-e_i\le h_i$. Writing $W=\sum w_i$ and $z_c$ for each column mass gives

$$
a(W^2-\sum_i w_i^2)\le\sum_c z_c^2
\le(1+o(1))\sum_c z_c\le(1+o(1))s .
$$

Here $\sum w_i^2=O(1)$. Cauchy–Schwarz implies $\sum h_i+\eta s\sqrt d\ge s^2/W$. Add the two signs, subtract $\sum 2e_i=O(d)$ and let $\eta$ tend to zero. The group requires at least $2\sqrt a\,s^{3/2}-o(d^{3/2})$ easy corrections.

<!-- page -->

## 12. When three labels sum to zero

Consider three retained groups $A,B,C$ whose distinct nonzero labels sum to zero. Their easy common bits have even parity. For a hard column let $x_A,x_B,x_C$ be its fractions of oriented ones in the groups, and put $X=x_A+x_B+x_C$.

For three independently uniform rows, one per group, the probability of odd parity of their oriented bits is

$$
p=X-2(x_Ax_B+x_Ax_C+x_Bx_C)+4x_Ax_Bx_C.
$$

The original hard parity has probability $p$ or $1-p$ of being odd, according to its common parity. Each fraction is $O(1/\sqrt d)$. Also $\sum_c x_G^2=O(1)$ in each group $G$, by averaging the bounded pair counts and including a diagonal contribution $O(1/\sqrt d)$.

Summed over all columns, the easy odd probability is exactly the sum of the three group averages of $u_i$. The hard sum of $X$ exceeds this by the group averages of $2e_i$, hence by $O(1)$. Since $\sum_c(X-p)=O(1)$, triple agreement permits only $O(1)$ columns with odd common parity. Each adds $1-2p=1-o(1)$ to the sum. Delete every row with a deviation in those columns, costing $O(\sqrt d)$ rows. Do this for every such triple of labels, of which there are only constantly many.

### A constraint on cross-group meetings

Write $r_I$ for the number of columns containing all the indicated oriented ones. For $i,j,k$ from $A,B,C$ and $L$ columns of odd common parity, expansion of the observed parity count now gives

$$
r_{ij}+r_{ik}+r_{jk}-2r_{ijk}
=e_i+e_j+e_k+L/2.
$$

In fact odd common columns count once each and have no selected deviations. The left side counts columns containing at least two of the three rows. In particular every cross-group pair meets $O(1)$ times.

<!-- page -->

## 12.1. Which groups can share a column?

Compare $i,i'$ in $A$. For fixed $j$ all but $O(\sqrt d)$ choices of $k$ avoid both triple intersections, so

$$
(r_{ij}-r_{i'j})+(r_{ik}-r_{i'k})=e_i-e_{i'}.
$$

Any two $j$ admit a common such $k$. Thus the first difference is independent of $j$, and likewise the second is independent of $k$. The displayed equation holds everywhere. Comparing with §12 shows $r_{ijk}=r_{i'jk}$ for all choices, hence zero since every pair $j,k$ admits some avoiding $i$.

Each cross-group table $r_{ij}$ is consequently a row term plus a column term. Both may be taken as bounded integers by fixing a reference row. Split each group by these terms for its two other groups and by $e_i$. There are boundedly many types. Pass to a subsequence, discard types of vanishing proportion and take one remaining type in each group. Write $e_A,e_B,e_C$ and $c_{AB},c_{AC},c_{BC}$ for their fixed individual and pair values.

### An equality in the sum of squares

Use the column fractions on these three types only. Then $\sum_c x_A^2=2e_A+o(1)$ and $\sum_c x_Ax_B=c_{AB}$. Since no column hits all three types,

$$
0\le\sum_c\big(x_A^2+x_B^2+x_C^2-2x_Ax_B-2x_Ax_C-2x_Bx_C\big)
=-L+o(1).
$$

Each summand is either a single square or a squared difference. Thus $L=0$ and the sum tends to zero. On columns with $x_A>0$ the summand is exactly $(x_A-x_B-x_C)^2$. Cauchy–Schwarz there gives $\sum_c x_A(x_A-x_B-x_C)=o(1)$, hence $2e_A=c_{AB}+c_{AC}$ by integrality. Cycling yields

$$
c_{AB}=e_A+e_B-e_C.
$$

Holding the two types in $A,B$ fixed and varying the third forces $e_C$ to be constant across its types. The same applies in the other groups, so all three pair counts are constant too. The square estimate now holds for the whole retained groups.

<!-- page -->

## 12.2. Two meetings force identical columns

We still need a constraint on the parity of $c_{AB}$. For two rows $i,i'$ of $A$, every easy column in which they differ is constant on $B$. Thus the sum of the signs of row $j\in B$ over these columns is independent of $j$. Triple agreement transfers this fact to the hard task.

Write $P_{ij}$ for the sum of the common signs of $B$ over the oriented intersections of $i,j$, and $Q_{ii'j}$ for the analogous sum over triple intersections. Since the disagreement indicator is $x_i+x_{i'}-2x_ix_{i'}$ in the oriented bits, the transferred identity says

$$
P_{ij}+P_{i'j}-2Q_{ii'j}
\quad\text{is independent of } j.
$$

Compare two rows $j,j'$ of $B$. For each $i$, all but $O(\sqrt d)$ choices of $i'$ make both triple intersections empty. As in §11.1 the differences $P_{ij}-P_{ij'}$ must all vanish. Then $Q_{ii'j}$ is independent of $j$ and vanishes too, since the pair $i,i'$ can avoid some $j$.

Fix $j$ and sum the outer products of the oriented columns on $A$ containing $j$, weighted by their common signs on $B$. This real matrix is diagonal with entries $P_{ij}$ and rank $O(\sqrt d)$. Some diagonal entry vanishes, so the common count $c_{AB}$ is even.

### If the count is two

Suppose a column contains oriented ones at $i\in A,j\in B$, with $c_{AB}=2$. Any other row of $A$ in this column must occur in the other meeting column too, since $Q_{ii'j}=0$. Interchanging groups gives the same statement on $B$. Therefore the two columns agree on $A$ and $B$. Both vanish on $C$ by §12.1.

This statement concerns the oriented columns on the three groups. They may differ on other groups, which we will omit when applying the weighted bound.

<!-- page -->

## 12.3. Pairing the groups

Choose a present label $A$ with the smallest minimum $e_i$. Pair every label $B$ with $C=A+B$, including absent labels as empty groups. We claim that a pair of total size $s$ requires at least $2s^{3/2}-o(d^{3/2})$ easy corrections.

For an empty partner this is §11.2 with $a=1$. If both groups are present and their minimum values are at least two, apply §11.2 with $a=2$ and use convexity. Otherwise label the group with minimum one by $B$. Then the pivot has minimum one too. All deletions of vanishing types in §12.1 may be made before choosing the pivot, since there are only finitely many triples.

Now $e_A=e_B=1$ and $c_{BC}=e_C$ is positive, even and at most two. Therefore

$$
e_C=2,\qquad c_{BC}=c_{AC}=2,\qquad c_{AB}=0.
$$

### Counting a shared column only once

On $B,C$ use the bound of §11.2 with $h_i=u_i$ and both signs together. The quadratic inequality holds by the distance identities inside groups and constant cross-group meetings. Every column touching two of $A,B,C$ occurs twice on $B,C$ by §12.2. Thus its combined mass $z=z_B+z_C$ is at most $1/2+o(1)$.

Columns touching just one group contribute $o(d)$ to $\sum z^2$. Indeed the sum of their squared fractions is $o(1)$ by §12.1 and $z_G\le |G|x_G/(\eta\sqrt d)$. Use $\sum z\le\sum w_i(u_i+2e_i)\le s+O(\sqrt d)$. The Gram expansion gives

$$
2(W_B+W_C)^2
\le 2W_B^2+4W_C^2+4W_BW_C
\le\sum z^2\le s/2+o(d).
$$

Cauchy–Schwarz and then $\eta\to0$ give the claimed cost. Sum over the $m$ label pairs and use convexity. Their sizes total at least $(1-\epsilon)d-o(d)$. Taking $\epsilon\to0$ gives the lower bound of §11.

<!-- page -->

## 13. Attaining the triple threshold

Take all $m=2^{b-1}$ labels $\alpha$ satisfying $\alpha\cdot h=1$ for one fixed nonzero vector $h\in\mathbb F_2^b$. We will construct a pair-matched family with $m$ groups of size $s$ and $(1+o(1))ms^{3/2}$ inputs. Its easy task has the tag representation of §9.1. Every column on both sides is nonempty and differs from the all-ones column.

Append all unit columns on both sides, then append the complement of every column. This preserves pair agreement and cancels all odd sign moments, giving agreement through triples. It leaves all inputs active. In the easy task the complement just replaces a tag $u$ by $u+h$. Send the sum of the tags weighted by their input bits. Each reader takes the dot product with its label and adds its local corrections. Thus $b$ bits suffice.

For $b=2$ take two independent copies of §10.2 on separate groups before appending complements. The two distinct labels are independent, so each group's common masks can be encoded by tags. Its columns are nonempty and supported only on that group. Restricting the hard task to its two local lists $\mathcal C$ reaches every output in $o(d)$ flips.

### More than two groups

For $b\ge3$ we use §10.2, assigning a family to each label $\alpha$. On all other groups each input column of tag $u$ is constant with value $\beta\cdot u$. We must avoid empty columns at tag zero and full columns at tag $h$. We will omit tag $h$ entirely.

Use $s=p^2$, $p=t^2$, $t$ a large prime. In §10.2 take $M=m(m-1)$. This gives the same local list $\mathcal C$ with

$$
R=\frac{A-(s-1)}{s-2}=p+O_b(t),
\qquad R+1\equiv0\pmod{m(m-1)}.
$$

Write $T=(R+1)/(m-1)$ and $K=2(R+1)/m$. Both are integers with $0<T<K<p$ for large $t$.

<!-- page -->

## 13.1. Balancing without the all-ones mask

In each local row require the following degree differences, easy minus hard. Activity means $\alpha\cdot u=1$.

| Tag | Difference |
|---|---|
| $h$ | $0$ |
| Other active | $T$ |
| Zero | $-K$ |
| Other inactive | $T-K$ |

These sum to zero since $2(m-1)T=mK$. Pair each inactive $u$ with the active $u+h$. The two differences, active minus inactive, give $K$ for every pair. For any other label $\beta$, the external signs are opposite within each pair and balanced as $u$ ranges over $\ker\alpha$, since $\beta$ is independent of $\alpha$. Thus the prescribed differences sum to zero against each external sign. This ensures cross-group agreement. The differences sum to zero on every set of tags where a given external row is one. For columns assigned to neither row, identical tag counts suffice.

### Realizing the differences

Use the active-tag table of §10.2 on the $m-1$ tags other than $h$. Choose the $z_u$ as equal as possible with sum $2R+1$. For large $R$, all $z_u>T$. Since $(m-1)T=R+1$, the easy side has $R$ copies per omission and the hard side has $(s-2)R-1$ full local columns.

Give tag zero $K$ complete slopes and $pK$ reserved pair columns of $\mathcal C$, of total excess $sK$. Split the remaining slopes evenly among the other inactive tags, with the remaining columns distributed arbitrarily among them. Since $(p-K)/(m-1)=K-T+O_b(t)$, the singleton adjustments and local zero padding of §10.2 cost $O_b(st)$. Use degree gap $K$ at zero and $K-T$ at other inactive tags. Tag zero needs no padding. Every other used tag is constant one on half the groups and zero on half before local changes, so neither global extreme occurs.

Local pair counts are $(s-2)R$ from the easy omissions and $(s-2)R-1+1$ from the hard full columns and $\mathcal C$. After the complement step, freeze all but the original inputs of the local lists $\mathcal C$. Their tags are inactive in their own groups, so $b$ extra bits expose all the local computations. Section 10.1 gives price $d-o(d)$, with $D\sim2ms^{3/2}=2d^{3/2}/\sqrt m$.

<!-- page -->

<!-- part IV   /   STABILITY -->

## 14. When a shared vote matters

Partition the shared inputs of two Boolean functions into words of arbitrary lengths. Each reader has its own private bits. Given private states $a,b$, each word casts at most one yes vote for each reader. The two yes events on that word are disjoint for every pair of private states. A reader can ignore words, choose its own integer threshold and complement its answer, all as functions of its own private bits.

Write $X,Y$ for the counts and $k,l$ for the thresholds. Before any complements the answers are $[X\ge k]$ and $[Y\ge l]$. Absorb deterministic votes into the thresholds. This includes majority over selected votes. Strict majorities over the very same list of all words would never both win, a simpler special case.

### Two tests

The statistical discrepancy is the largest total variation distance between the joint output law and the product of its marginals under any product law on the raw bits. At a given start and set of desired outputs, project every solution with an inclusion-minimal set of input flips. The result should be exactly the desired outputs with inclusion-minimal sets of changed output bits. The update discrepancy is the uniform fraction of starts failing this test for some goal. Goals may be any subsets of the four possible answer pairs.

**Theorem.** Suppose both discrepancies are at most $\varepsilon$. Under fair independent inputs, give each predictor a disjoint set of input positions. If every assignment and pair of predictors has maximum individual error at least a fixed $\delta>0$, the input dimension satisfies

$$
D=\Omega_\delta\!\left(\varepsilon^{-3/2}\log(1/\varepsilon)\right).
$$

The word lengths, thresholds and number of votes are unrestricted. There is no sparsity assumption.

For parity a vote always matters. For a threshold, a single vote matters only near the threshold, and this may be rare. The proof tracks that probability twice. It controls both what a predictor loses by ignoring a vote and how often a change to the other reader can disturb the count.

<!-- page -->

## 14.1. Put both counts at the threshold

Put $\eta=\delta/4$. Call a private state balanced if each answer has conditional probability at least $\eta$ under fair shared bits. Other states can use their better constant with error at most $\eta$. Work with a balanced pair $a,b$ throughout the next steps, keeping the private inputs fixed.

All four pairs of raw answers occur for sufficiently small $\varepsilon$. Indeed each has product probability at least $\eta^2$, and the statistical test allows fixed private bits. Independent complements do not affect the distance.

Let $p_i,q_i$ be the two yes probabilities on word $i$. Call a word shared in this pair if $p_iq_i>0$. We claim

$$
2p_iq_i\le\varepsilon .
$$

### An integer feasibility argument

There are $A$ words voting only for the first reader, $B$ only for the second and $C$ shared. Among the shared words, $R$ are compulsory, meaning they always vote for one side or the other. Joint wins and joint losses imply

$$
k\le A+C,\qquad l\le B+C,\qquad
R\le k+l-2,\qquad k+l\le A+B+C.
$$

Remove a shared word $i$. We can attain counts $k-1,l-1$ using the others. Indeed, the required numbers of shared votes for the two readers lie in the integer intervals

$$
[(k-1-A)_+,k-1],\quad [(l-1-B)_+,l-1].
$$

The sum of the lower endpoints is at most $C-1$ by the displayed inequalities, considering whether one or both are positive. The sum of the upper endpoints covers every remaining compulsory vote. Thus an attainable sum lies between the remaining compulsory count and $C-1$. Use all compulsory words, then enough optional shared words, assigning each vote to the prescribed side. Fill the remaining counts on the one-sided words.

Fix those words and leave $i$ fair. Both answers now equal their respective flags before complements. Two disjoint events have distance $2p_iq_i$ from independence. This proves the claim.

<!-- page -->

## 15. Two facts about independent votes

For a sum $X$ of independent nonconstant Bernoulli variables write $s=1+\sqrt{\operatorname{Var}X}$. At a balanced threshold $k$,

$$
\Pr(X=k)\ge c_\eta/s,\qquad
\max_j\Pr(X_{-i}=j)\le C/s,
$$

where $X_{-i}$ omits any one vote. Also, supports of the yes votes conditional on $X=m$ can be coupled to grow by inclusion as $m$ increases.

### Growth and the lower bound

The mass sequence $r_j$ is log-concave without internal zeros. Adding a Bernoulli replaces $r_j$ by $u r_j+v r_{j-1}$ for nonnegative $u,v$ summing to one. Expanding the new log-concavity inequality uses the two old inequalities and $r_jr_{j-1}\ge r_{j-2}r_{j+1}$. Start with a point mass.

The conditional probability the added vote is yes at total $m$ is

$$
\frac{v r_{m-1}}{u r_m+v r_{m-1}}.
$$

It increases weakly with $m$ by log-concavity. Couple this last vote monotonically for totals $m,m+1$. The remaining totals are equal or consecutive in order, so induction couples the other votes by inclusion.

By Chebyshev an interval of $O_\eta(s)$ integers around the mean contains all but $\eta/2$ probability. On each side of the threshold it therefore has some point of mass at least $c_\eta/s$. Log-concavity gives the same at $k$.

### The upper bound

For a Bernoulli variable of variance $v$, its characteristic function has squared magnitude $1-4v\sin^2(t/2)$. Independence and Fourier inversion therefore bound any point mass of a sum of variance $V$ by

$$
\frac1{2\pi}\int_{-\pi}^{\pi}
 \exp(-2Vt^2/\pi^2)\,dt=O((1+\sqrt V)^{-1}).
$$

Here $\sin(|t|/2)\ge |t|/\pi$ on that interval. Omitting a vote lowers variance by at most $1/4$, proving the stated estimate.

<!-- page -->

## 16. Charging a failed edit

Let $S$ be the shared words for this pair of private inputs. Write $U$ for the event that at least one first-reader vote on $S$ is yes. A failure is forced whenever

$$
X=k,\qquad Y<l,\qquad U.
$$

Choose a word witnessing $U$. Its opposite vote is currently no. Raise the second count to $l$ by switching exactly $l-Y$ eligible no votes including this one. Enough exist because a second-reader win is possible. Within each chosen word use an inclusion-minimal edit. Their union is minimal for a second-reader win, since losing any required vote defeats it and no private bits were changed. Every chosen word now votes no for the first reader. Its count drops below $k$. Asking to toggle only the second answer therefore fails.

### Why conditioning does not hide the failure

Given the whole support of the first yes votes, second votes are independent. On a first yes they are zero and elsewhere they have probabilities $q_i/(1-p_i)$. Hence the conditional chance of $Y<l$ increases with the first support. Section 15 gives

$$
\Pr(Y<l\mid X=k)\ge\Pr(Y<l\mid X<k)
\ge\eta-\varepsilon/\eta\ge\eta/2 .
$$

The second inequality uses the statistical test. Further conditioning on $U$ cannot lower the left side. When $U$ fails, every possible second vote is available with its maximum conditional probability.

If $S$ is empty the final bound is trivial. Otherwise, by the same growing coupling, $\Pr(U\mid X=k)\ge\Pr(U\mid X\le k)\ge\eta\Pr(U)$. For the last step partition $U$ by its first yes in a fixed order on $S$. The remaining independent votes sum to at most $k-1$ with probability at least $\Pr(X<k)$, since they are a subset of the original votes.

Put $P=\sum_{i\in S}p_i$, $Q=\sum_{i\in S}q_i$, and $t=1+\sqrt{\operatorname{Var}Y}$. Using $\Pr(U)\ge1-e^{-P}$, §15 and the symmetric failure event, the conditional bad fraction satisfies

$$
B_{ab}\ge c_\eta\left(\frac{\min(1,P)}s+\frac{\min(1,Q)}t\right).
$$

<!-- page -->

## 17. The same factor in prediction

Let $A_a,B_b$ be private state probabilities. Use balanced states only. In a network from source through $a,i,b$ to sink put outer capacities $A_a,B_b$. Give arc $a\to i$ capacity $A_a c_{ai}$, where

$$
c_{ai}=2p_i(1-p_i)\Pr(X_{-i}=k-1)\le C p_i/s
$$

by §15, and use the analogous capacity $B_b d_{bi}$ on $i\to b$.

Give source-side words of a cut to the first reader and the rest to the second, with each keeping its private inputs. A cut pays the private mass or the capacities of the omitted words. The latter cover error by independently refreshing those words one at a time. Each refresh changes the answer with exactly the displayed probability. The optimal deterministic predictor is at least as good. Thus every cut costs at least $\delta-2\eta$ after allowing constants on discarded states.

### Matching the two costs

Divide arc flows of a maximum flow by their private masses to get $f_{ai},g_{bi}$, taking zeros on discarded states. Row sums are at most one. Their column averages equal the same throughputs $x_i$. Suppress the private indices for a fixed balanced pair. By §§14.1 and 16,

$$
\begin{aligned}
\sum_i f_i g_i
&\le C\sqrt{\frac{\varepsilon}{st}}
 \sqrt{\sum_{i\in S}f_i\sum_{i\in S}g_i}\\
&\le C'\sqrt{\frac{\varepsilon\min(1,P)\min(1,Q)}{st}}
\le C_\eta\sqrt{\varepsilon}\,B_{ab}.
\end{aligned}
$$

Use the cap on each product, Cauchy–Schwarz and the arithmetic mean bound. Independent private states give $\sum_i x_i^2\le C_\eta\varepsilon^{3/2}$ by averaging. Max flow equals min cut, so $\sum_i x_i\ge\delta/2$. Thus at least $\Omega_\delta(\varepsilon^{-3/2})$ words carry flow. Each such word has two nonempty events for some balanced pair. If its length is $h$, then $2\cdot4^{-h}\le\varepsilon$ by §14.1. Summing lengths proves §14.

<!-- page -->

## 17.1. From absolute error to correlation

**Theorem.** For any two Boolean functions, statistical discrepancy at most $\varepsilon$ under every product input law implies absolute correlation at most $\sqrt{2\varepsilon}$ under every such law. Give constants correlation zero. No voting or update hypothesis is needed.

We may take $\varepsilon<1/2$, since otherwise the result is automatic. Complement or swap events to get probabilities $0<q\le p\le1/2$. Write $r$ for the joint probability and $e=\varepsilon/2$. Then $|r-pq|\le e$. Our target is correlation at most $2\sqrt e$ in magnitude.

If $pq\ge e$ or the covariance is nonpositive, then $|r-pq|\le\sqrt{epq}$, enough since the standard deviations multiply to at least $\sqrt{pq}/2$. For positive covariance with $q<4ep$, use $r-pq\le q(1-p)$ to bound squared correlation by $q/p<4e$.

### Stopping at a prescribed probability

Otherwise set $\theta=\sqrt{eq/p}$, so $q<\theta<1$. Split the law into product laws where the second event has probability zero or $\theta$. Fix a free input bit both ways. If both probabilities are below $\theta$, recurse on both branches. If one reaches or exceeds $\theta$, interpolate that bit's bias to hit $\theta$ exactly. The old bias lies between the new one and the lower endpoint. Stop at the new bias and recurse at the lower endpoint. Continuing branches fix a bit, so the process ends.

The $\theta$ components weigh $q/\theta$. Applying the original bound on each gives $r\le\theta p+eq/\theta=2\sqrt{epq}$. Hence

$$
\frac{r-pq}{\sqrt{pq}}\le2\sqrt e-\sqrt{pq}
\le2\sqrt e(1-p)\le2\sqrt{e(1-p)(1-q)}.
$$

### Independent repetitions

The bound persists for arbitrary real functions of the respective lists of independent output pairs. Drop constant coordinates and standardize each remaining bit. Products over subsets form orthonormal bases. Only matching nonempty subsets contribute to covariance. Their factors are products of the individual correlations. Apply Cauchy–Schwarz. Each side sees only its own list.

<!-- page -->

## 17.2. The square root is necessary

For two binary outputs $A,B$, the statistical discrepancy at a fixed input law is twice the absolute covariance. Thus §17.1 bounds the discrepancy of **any two Boolean summaries** of the respective independent lists by $\sqrt{\varepsilon/2}$. The number of pairs may grow without bound. Each initial pair must satisfy the product-law hypothesis, and pairs are independent across the list.

For those two summaries with joint law $P$ and product of marginals $Q$, direct substitution in the four cells gives $\chi^2(P\|Q)=\operatorname{Corr}(A,B)^2$ when both are nonconstant. Jensen's inequality applied under $P$ to $\log(P/Q)$ yields

$$
I(A;B)\le\log(1+\chi^2(P\|Q))\le\log(1+2\varepsilon).
$$

The bound concerns binary summaries. Mutual information of the full lists can grow linearly with the number of copies.

### A construction with the matching exponent

On a word of $k$ independent bits, let $A$ mean all zeros and $B$ all ones. At biases $p_i$ the events are disjoint and their discrepancy is

$$
2\prod_i p_i(1-p_i)\le 2\cdot 4^{-k}=\varepsilon.
$$

Take $n=2^k$ fair independent words. On each side form the OR of its own event over all words. Each OR is zero with probability $(1-1/n)^n$. Both are zero with probability $(1-2/n)^n$. Hence the output discrepancy is exactly

$$
2\big[(1-1/n)^{2n}-(1-2/n)^n\big]
=\frac{2\exp(-2)}{n}+O(n^{-2}).
$$

The expansion follows from $\ln(1-x)=-x-x^2/2+O(x^3)$. Since $\varepsilon=2/n^2$, the ratio to $\sqrt\varepsilon$ tends to $\sqrt2\exp(-2)$. This establishes the exponent. The best constant for separate Boolean processing remains undetermined here.

> Rare mutually exclusive events have tiny absolute covariance. Waiting until one occurs makes both outputs nondegenerate and converts that small covariance into a larger observable dependence. The uniform product-law assumption limits how far this can go.

<!-- page -->

<!-- part V   /   LEGAL STATE SPACES -->

## 18. Can an interval image actually occur?

Let $X,Y$ be finite subsets of Boolean cubes. Their points are the legal detailed words and the abstract labels. Write $[s,t]$ for the legal words that agree with the endpoints wherever the endpoints agree. A set is convex if it contains each interval between its members. An onto map $\pi:X\to Y$ satisfies **coverage** when

$$
[\pi(s),\pi(t)]\subseteq\pi([s,t])\quad\text{for all }s,t.
$$

Fix $x$ with label $a$. A word $z$ over $v$ is a minimal lift if it is the only word over $v$ in $[x,z]$. Can a proposed set $C$ be the image of such an interval under coverage?

Necessarily $C$ contains $I=[a,v]$. It is convex by applying coverage inside the interval. It avoids

$$
U_a(v)=\{b\ne v:v\in[a,b]\},
$$

since a word over $b$ would force a closer lift of $v$. Call a convex strict enlargement of $I$ that avoids this set admissible. Minimality of an enlargement refers to inclusion of label sets. Minimality of a lift refers to detailed words.

### The earlier cycle test

Section 20 of *How many outputs reveal a computation?* used a directed graph on $C\setminus\{v\}$. For distinct $p,q$, put an edge $p\to q$ if some $r\in C$ satisfies

$$
q\in[p,r],\qquad v\in[q,d]\text{ for some }d\in[a,r].
$$

Every actual minimal lift image has an acyclic graph. The argument below proves this together with a stronger condition.

**Result.** Acyclicity in the earlier graph is insufficient. Six labels suffice for a counterexample that is a minimal admissible enlargement. A finite construction in §20.1 proves that six is the smallest possible number. If inclusion minimality is dropped, the smallest number falls to five.

<!-- page -->

## 18.1. Six labels and no realization

Use supports on three bits, abbreviated by concatenation. Take

$$
Y=\{\varnothing,A,AB,C,AC,BC\},\quad a=\varnothing,\quad v=AB.
$$

The basic interval is $\{\varnothing,A,AB\}$. There is no forbidden label. Either $AC$ or $BC$ forces the singleton $C$ between itself and the start. The interval from $C$ to $AB$ contains everything. Thus $Y$ is the only admissible enlargement.

The entire earlier graph has edges

$$
C\to\varnothing,A,AC,BC,\qquad
\varnothing\to A,\qquad AC\to A.
$$

It is acyclic.

### Why coverage is impossible

Suppose this enlargement occurs. Translate the detailed start to empty support and call the minimal lift $z$. All detailed words used below are subsets of $z$.

Choose $s$ maximal by inclusion among words over $A$ in the interval. Take any $t$ over $BC$. Since $AC$ lies between $A$ and $BC$, coverage supplies $u\in[s,t]$ over $AC$.

Now $A$ lies between the start and $AC$. Hence some $s'$ over $A$ satisfies $s'\subseteq u$. Since $AB$ lies between $A$ and $BC$, we must find $z$ between $s'$ and $t$. It follows that $u\cup t=z$.

Every bit of $s$ outside $t$ therefore belongs to $u$. Every bit of $s$ inside $t$ belongs to $u$ because $u\in[s,t]$. So $s\subsetneq u$. But $A$ lies between $AC$ and $AB$. Coverage between $u$ and $z$ gives a representative of $A$ strictly above $s$, contradicting maximality.

The same argument works if we delete the singleton $C$. The earlier graph then retains only $\varnothing\to A$ and $AC\to A$. The five remaining labels form an admissible image candidate, though adding just $AC$ to the basic interval already gives a smaller one.

<!-- page -->

## 19. A stronger cycle test

Write $\operatorname{conv}(S)$ for the smallest convex set containing $S$. Compute it by repeatedly adjoining intervals between current members. Use the same graph as in §18 but draw $p\to q$ whenever $p\ne q$ and some $r\in C$ satisfies

$$
q\in[p,r],\qquad
v\in\operatorname{conv}\{a,q,r\}.
$$

This includes every earlier edge. In §18.1 it adds $A\to AC$ using $r=BC$, because the hull of $\varnothing,AC,BC$ contains $A$ and then $AB$.

**Theorem.** For every minimal lift image under coverage, the stronger graph is acyclic.

Normalize the detailed start to zero. Fix any occurrence $s$ of $p$ below $z$. Choose an occurrence $t$ of $r$ in the interval and obtain $u$ over $q$ between $s,t$ by coverage. Consider the legal words whose supports are contained in $u\cup t$. Their set is convex even if $u\cup t$ itself is illegal. Its image is convex by coverage and contains $a,q,r$. Thus it contains $v$. Uniqueness of the lift forces $u\cup t=z$.

As before, $s\cap t\subseteq u$ by betweenness and $s\setminus t\subseteq u$ by the union equality. The different labels give

$$
s\subsetneq u\subsetneq z.
$$

Each edge forces strict progress from every occurrence of its initial label. A directed cycle would produce an infinite strictly increasing sequence in a finite interval.

### A dimension bound

If the graph contains a path of $h$ edges, the detailed start and target differ in at least $h+1$ bits. Follow the path and then make the final strict step to $z$. If the initial label differs from $a$, another bit is needed for the first occurrence. Thus an acyclic graph can also exclude realizations in small cubes.

<!-- page -->

## 19.1. Consequences for goal tests

From a start $x$, an offered word $z$ is minimal when $[x,z]$ contains no other offer. A goal $G\subseteq Y$ passes if projecting the minima of $\pi^{-1}G$ gives exactly the minima of $G$ from $a=\pi(x)$. Let $T(Y)$ be the least size through which passing every goal at every start guarantees all goals, uniformly over the detailed space and map.

Passing pairs forces coverage. A missing predecessor in the image of an interval lets a minimal lift inside that interval survive against it. With coverage, a dominated abstract label cannot survive. A label $v$ survives whenever required if it has some lift whose interval image is precisely $I=[a,v]$. Call this attainment.

### Computing the bound

For each $a,v$, list the inclusion-minimal admissible enlargements. To obtain them, close $I$ together with each possible new point, discard forbidden sets, remove duplicates and retain inclusion minima. Discard also every enlargement cyclic under §19. Write $k(a,v)$ for the remaining count.

If attainment fails, each minimal lift image contains some remaining enlargement. A cycle in a subset would remain in that image. Offer $v$ with one new label from each remaining enlargement. This loses the abstract minimum $v$ with $1+k(a,v)$ offers.

For a fixed start draw a separate arrow $v\to y$ whenever $y\in U_a(v)$ and no remaining enlargement fits inside $[a,y]$. If $y$ is attained, descend in its exact interval to a minimal lift of $v$. Its image must equal $I$. Thus failure propagates along arrows, which strictly enlarge intervals.

Let $R_{\rm hull}(Y)$ be the largest count at any destination without an outgoing arrow, over all starts. Following a failure to such a destination gives

$$
T(Y)\le\max\{2,1+R_{\rm hull}(Y)\}.
$$

Relative to the earlier test this only removes candidates and adds arrows, so the bound cannot increase.

<!-- page -->

## 19.2. The improvement adds across products

**Theorem.** For finite nonempty legal spaces,

$$
R_{\rm hull}(Y\times Z)=R_{\rm hull}(Y)+R_{\rm hull}(Z).
$$

Intervals are products. Every nonempty convex set contains all coordinate mixtures of its members and has convex projections. Thus it is a product, and convex hulls can be computed factor by factor.

Consequently minimal admissible enlargements grow in just one factor. A forbidden point in a projection can be combined with the other target coordinate to give a forbidden point in the product. Conversely any forbidden point has a forbidden component.

### The cycle check respects the factors

Normalize the start to zero. Along an edge $p\to q$, a bit present in both $p$ and the target cannot disappear. Otherwise $q\in[p,r]$ forces that bit absent in $r$, hence throughout the hull in §19. Thus on a cycle every target bit stays fixed.

Project the cycle onto a factor in which it moves. The projection never equals the factor target, since touching it would force every target bit present throughout and avoidance would force that coordinate constant. Delete stationary steps. The remaining closed walk follows factor edges by the product rule for hulls. An unchanged basic interval permits no such cycle since only target bits can occur there. Conversely a cycle in the enlarged factor lifts by holding all other coordinates at their targets, including in the witnesses $r$.

Hence the surviving counts add. A one-factor arrow of §19.1 exists exactly when the corresponding factor arrow exists. An arrow changing both factors implies both individual arrows. So terminal destinations are products of terminal destinations, proving the formula.

### A strict improvement

For the six-bit labels $5,7,11,12,17,19,25,48,61$ in decimal, direct enumeration gives the earlier maximum four and the new one three. The sole earlier maximizing pair is $(5,25)$. Its enlargement $\{5,7,11,17,19,25\}$ acquires a cycle between $17$ and $19$. On $s$ copies the bounds differ by $s$. This compares upper bounds, leaving the exact threshold open.

<!-- page -->

## 20. An exact construction at bounded size

Fix a budget of $N$ detailed words, allowing any number of bits. There is a finite algorithm that returns a realizing map or proves none exists within this budget.

For each size through $N$, name the rows, designate the start and lift, and assign labels onto $Y$. Guess the rows inside the proposed interval. Their labels must give exactly the requested image and only the chosen lift can carry the target label there.

### A column at a time

A column is an assignment of zero or one to each row. Complement as needed to put zero at the start. For $n$ rows there are at most $2^{n-1}$ distinct columns. Duplicate columns have no effect on intervals.

Begin with all columns. To require $u\in[s,t]$, discard every column in which $s,t$ agree and $u$ differs. Do this for the prescribed inside rows. For every pair $s,t$ and every label between their labels, choose a row $u$ over that label and impose the same requirement. Branch over all choices. These are the witnesses for coverage.

Keep all remaining columns. Check that each pair of distinct rows is separated in some column and that each prescribed outside row lies outside the designated interval. The latter requires one retained column in which the endpoints agree and the row differs.

### Why this is complete

Every success supplies actual Boolean words. Conversely, in any solution choose the witnesses it uses. No column of the solution can be discarded on that branch. Adding the other retained columns preserves all required betweenness relations, all separations and every required exclusion. Thus failure of all branches proves impossibility at that size.

The construction also works with several requested images at the same start. Specify which row is each minimal lift and repeat the inside and outside requirements for each interval. This is a decision procedure for fixed size. It supplies no general cutoff for unbounded realizability.

<!-- page -->

## 20.1. Why six labels are necessary

The abstract geometries themselves admit a finite enumeration. With $n$ named labels choose any subset of the $2^{n-1}-1$ nonconstant columns normalized at label zero. Discard choices that fail to separate labels. Record the interval table and keep each distinct table once. This includes every finite Boolean encoding of those labels, however many coordinates it originally used.

Name the start zero and the target one. Relabeling covers every distinct ordered pair. Equal endpoints cannot have an admissible enlargement. For each table enumerate the minimal admissible enlargements as in §19.1 before either cycle filter. Run §20 in order of increasing number of extra rows beyond one detailed word per label.

| Labels | Tables | Candidates | 0 extra | 1 extra | 2 extra | 3 extra |
|---|---|---|---|---|---|---|
| 3 | 4 | 2 | 1 | 1 | 0 | 0 |
| 4 | 74 | 64 | 40 | 22 | 2 | 0 |
| 5 | 5,248 | 6,693 | 4,689 | 1,587 | 381 | 36 |

The last four columns count the minimum number of extra rows. In all **6,759 cases** the algorithm supplies words. A separate check recomputes every detailed interval from the resulting words, checks coverage, verifies the image and counts one occurrence of the target in the designated interval.

With four labels there are also 22 nonminimal admissible enlargements. All are realizable. There are none with fewer labels. Together with §18.1 this proves both minimum sizes by exhaustive finite calculation.

### What remains open

The hull condition rules out the first counterexample. Can a candidate pass the stronger test and still have no realization? A general bound on the number of repeated rows needed for any realizable instance would turn the construction in §20 into a decision procedure with no supplied budget.

<!-- page -->

<!-- part VI   /   WHAT REMAINS -->

## 21. Four routes for the next round

### Can three or more reads beat two at positive distortion?

For the four-reader matrix the paired rate from §6.2 and the half-set bound agree at zero error and at the trivial endpoint. In between, the best unrestricted price is open here. A concrete conjecture is that for every $s\ge0$, the maximum success transform for $2m$ pooled copies is $Z_2(s)^m$. The product rule gives one inequality. A single collection of local tables with a larger value at any $s$ would refute the other. The classification of equality in §1.1 constrains only the zero-error endpoint.

### Is there a fixed input ratio with a logarithmic easy cost?

At order four the largest gap in the observation results is between §§8 and 9.1. A useful intermediate problem is to allow an arbitrary pair of short matching lists for each point, with one list containing its unit and every column of the other lying in the same binary subspace. Does bounded list length force a positive rank exponent even without the missed-set condition of §9?

### What happens with unequal voting weights?

Section 14.1 isolates a word by moving both vote counts just below threshold. Weights one and two already make some counts unreachable. An extension might charge a pair of words together to cross such a gap. Alternatively, a weighted construction beating the exponent in §14 would separate thresholds from their weighted versions. Section 17.1 still applies in either case.

### Does the convex-hull test characterize realizability?

A counterexample must escape every strict increase forced by §19. The bounded solver can supply positive witnesses, yet a long sequence of failures cannot certify a negative answer without a size bound. One approach is to show that sufficiently many copies of a label always permit a deletion, preserving all witnesses for betweenness.

*Notes.* These are questions in the models defined here. No claim is being made about the status of similarly worded problems under other assumptions.

<!-- page -->

## 22. Where the methods meet

### Side information and source coding

**N. Alon, A. Hassidim, E. Lubetzky, U. Stav and A. Weinstein.** Broadcasting with side information. The benefit of block processing and joint coding is established in index coding. Here the requested outputs are linear forms and ownership can be optimized. The quadratic identity in §1 exhibits the mechanism even when every reader owns only its own bit per copy.

**E. Byrne and M. Calderini.** Error Correction for Index Coding With Coded Side Information. A broader setting for linear side information, linear demands and generalized minimum rank. Section 7 uses disjoint raw input sets to factor a Fourier expectation for arbitrary Boolean local tables.

**MIT 6.441.** Rate-distortion theory, chapter 23. In §6 one reproduction symbol is a collection of decoder tables. Uniform input and translation symmetry give an elementary covering proof that includes worst-case distortion and a success exponent.

### Designs and correlation

**H. A. Inan, P. Kairouz and A. Ozgur.** Sparse Combinatorial Group Testing. The sparse disjunct matrices of Kautz and Singleton supply the polynomial incidence pattern of §8. Section 9 counts the dimension of a binary span rather than the number of tests.

**E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov.** On the volumes and affine types of trades. Equal small-set incidence counts link the anonymous views to combinatorial trades.

**S. Kamath and V. Anantharam.** On Non-Interactive Simulation of Joint Distributions. The preservation of maximal correlation under independent repetition is classical. Section 17.1 supplies a bound from an absolute discrepancy hypothesis over all product laws before using that principle.

*Notes.* The preceding note, How many outputs reveal a computation?, supplies the old four problems, random-block lemma, label reduction, weighted orientation, local packing and earlier cycle test. Their needed arguments are included here.

<!-- page -->

## 23. What was checked

The package includes mathematical source, a companion for exploring the four-reader code, standard-library Python tests and a separate C++17 certificate for §6.2. The tests are intended to be rerunnable. The actual transcripts and commands are included.

| File | Finite checks |
|---|---|
| `blocks.py` | 256 input pairs, 6,144 ordered cuts, 112 quadratic maps |
| `pairs.cpp` | 1,048,576 triples of tables, 2,519,736 retained sums |
| `prediction.py` | 32,768 Fourier identities, 512 center searches |
| `observation.py` | 7,053,888 projected counts across four designs |
| `tri3.py` | 130,327 views, 222,180 signed-incidence triples |
| `stab3.py` | 5,967 minimal edits, 540,672 scalar correlation checks |
| `geo3.py` | 6,759 realizations for minimal enlargement candidates |

### What requires computation

The paired distortion result uses complete enumeration after the exact symmetries and domination rule described in §6.2. The lower bound on the number of labels for a counterexample uses the search of §20.1. The six-label impossibility itself is a short direct proof. The remaining asymptotic claims rest on the arguments in the text.

### Limits of the checks

The observation programs count joint ones on small row sets. Inclusion-exclusion recovers all patterns. The finite hard matrices are used to test the construction and the balancing identities. Their asymptotic prices come from separate counting arguments. The algorithm checks include one restoration from 212 readers to 320 and small exhaustive center covers. They do not perform brute-force nonlinear protocol optimization at the general bound of §7.2.

The proofs have received internal checks. They have not been formally verified or independently peer reviewed. In particular, the universal quantifiers in the problem definitions should be kept with the results when transferring them to other models.

*Notes.* No empirical conclusions about Triad training follow from these idealized models. The connection to learning systems is through the distinction between what is visible in the data and which computations can be performed jointly.
