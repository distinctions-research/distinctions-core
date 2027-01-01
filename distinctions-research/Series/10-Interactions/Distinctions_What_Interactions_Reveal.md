<!-- part RESEARCH NOTE   /   DECEMBER 2026 -->

# What interactions reveal

**Two systems give the same answers to every test we’ve tried. Which further experiments could distinguish them, and what would those experiments cost?**

Here the observable is usually a price. We specify who holds each input, which answers are required and what kinds of communication are available. An observer chooses a workload and learns the least resource needed for exact computation. Two systems are equivalent for that observer if all permitted workloads have the same price.

### A four-bit example

Two readers know opposite lists of bits and each needs the other list. Some inputs arrive late. Two networks agree on the optimal cost of exchanging any isolated pair. Give them all four bits and require the minimum two public bits. The first network needs two private transmissions across paid links. The second needs only one.

<!-- figure intro -->

*Figure 1.* The center holds one bit of each list. Each leaf receives one late bit. A shared link lets both leaves reuse the same intermediate parity. All single-pair experiments miss this distinction. The converse appears in §§12–12.3.

### The organizing question

When does knowledge of simpler interactions determine the cost of a larger one? We get exact answers for a family of binary matrices and for static communication on a metric space. With deadlines, the order of arrival can erase every saving. In a different family, even a single mixture parameter yields a price curve that cannot be described by finitely many polynomial inequalities.

*Notes.* A research draft with mathematical proofs, finite checks and explicit counterexamples. The previous note, *Composition and the entropy cone*, is included in the companion archive for the sparse construction used in Part III.

<!-- page -->

## A map of the six questions

| Part | Observer can vary | Main result |
|---|---|---|
| I | Number of task types tested | Sharp identification and all four-reader prices |
| II | Relative frequency of tasks | A dual geometry and a nonalgebraic cost curve |
| III | Allowed probability of failure | A uniform gap at row and column weights at most three |
| IV | Time, deadlines and memory | An exact shortest-path price and an online separation |
| V | Local group size | A quantitative cost of bounded access to private bits |
| VI | Location and route | Exact transport cost and a factor-two limit with deadlines |

### Three distinctions to keep in view

**Repeated measurements and joint execution.** Measuring two workloads separately and averaging their costs is different from letting the machine combine their inputs. Every calculation below specifies which operations the machine has.

**Exact costs and limiting rates.** A finite cost counts public bits on one entire batch. A rate divides this cost by a scale and takes a limit. One extra bit per batch disappears in this limit. Part III shows why it may still control a positive fraction of successes at the limiting budget.

**Information about a system and information available inside it.** An external observer may know a complete schedule that a streaming sender sees only one tick at a time. The sender’s information changes the best attainable cost. Part IV makes this difference measurable in storage bits.

### Reading paths

For a short route through the results, read §§1–1.2, 4, 8.2, 11.2 and 12.2. For the classification of all four-reader tasks, see §§2.3–2.7. For the entropy argument, follow §§3–4.5 and §§9–10. The quantitative stability proof is in §§5–6.2. Sections 13–14 bring the results together and propose further problems.

All logs are binary. A binary sum is XOR. A fixed message means we run the local decoding functions with the same public message on all possible inputs and count the assignments on which those functions succeed.

<!-- page -->

<!-- part I   /   COMPUTATIONAL EQUIVALENCE -->

## 1. One changed entry saves one bit per pair

Each reader owns one input bit and wants one specified parity. In a batch the task types are public. Each reader can pool its own bits across instances. The price is the least fixed number of bits a sender seeing all inputs must broadcast to make every answer correct. All functions may be nonlinear.

Take five readers owning $a,b,c,z,d$ in order. Write $t=b+c+z$ over the binary field. Two invertible matrices differing in a single entry give requests

$$
A=(a+b,c,b,z,d+t),\qquad B=(a+b+z,c,b,z,d+t).
$$

For $p$ instances of $A$ and $q$ of $B$, put $n=p+q$. The exact price is $3n-\min(p,q)$. Send all of $t$, then $b_A,c_B$, using subscripts to restrict words to one type. Pair the remaining lists $b_B,c_A$ as far as possible and send matched sums and unmatched bits. Readers two and three know opposite halves of each pair. The first reader gets the missing $b+z$ on type $B$ from $t+c$.

At a fixed message, reveal $a,d$. The first and last readers determine $t,b_A,c_B$ on successful inputs. Reveal also the shorter of $b_B,c_A$. Now all of $b$ or all of $c$ is known, so its owner supplies the other. Then $t$ gives $z$. The message covers at most a fraction $2^{-3n+\min(p,q)}$ of inputs, proving necessity.

### Many independent blocks

Index tasks by strings $x$ of length $k$, choosing $A$ or $B$ per bit on disjoint readers. The fixed-message fractions multiply across blocks, so the exact price for strings $x_1,\dots,x_n$ is

$$
3kn-\min_{y\in\{0,1\}^k}\sum_i d_H(x_i,y).
$$

Indeed a Hamming median $y$ chooses a majority bit in each column. Every pure batch has price $3kn$. This meets a general limit. Changing a matrix by rank $r$ changes the price by at most $r$ bits per changed instance, since one can send the difference of the outputs in a basis of its image. Here the matrix difference has rank $d_H(x,y)$. Replacing the less frequent of two types by the other gives exactly the saving bound above.

<!-- page -->

## 1.1. Which experiments identify every price?

Consider two lists of $m$ named task types with $k$ blocks each. A **probe** on a subset uses one instance of each selected type. A column of the list splits the names by their choice of $A$ or $B$. Count each split without distinguishing its two sides, including constant columns. For a split $J$ and multiplicities $w_i$ its contribution to the saving is

$$
\min\left(\sum_{i\in J}w_i,\sum_{i\notin J}w_i\right).
$$

**Theorem.** Agreement on all even probes of size at most $t$ is equivalent to equality of the split counts on every restriction to at most $t$ names. It therefore implies equal prices for every mixture on that many names, with arbitrary multiplicities.

Only the forward implication needs proof. On one name the split count is always $k$. Suppose some restriction differs and choose one of smallest size $s$. Write a split using signs $u\in\{\pm1\}^s$. Let $D(u)$ be the difference between its two counts, so $D(-u)=D(u)$.

Deleting any name produces identical counts. The two possible extensions of a fixed sign pattern therefore have opposite differences. Flipping any one sign negates $D$, forcing

$$
D(u)=\lambda\prod_i u_i
$$

for a nonzero integer $\lambda$. Invariance under global reversal forces $s$ even.

### The price sees the missing information

A column with $j$ minus signs saves $\min(j,s-j)$ bits on this probe. Each split occurs twice in the sum over all sign patterns. Thus the absolute price difference is

$$
\frac{|\lambda|}{2}\left|\sum_{j=0}^s(-1)^j
\binom sj\min(j,s-j)\right|
=|\lambda|\binom{s-2}{s/2-1}.
$$

For the identity, group opposite terms about $s/2$, use $j\binom sj=s\binom{s-1}{j-1}$ and telescope the alternating sum by Pascal's rule. This contradicts the proposed probe agreement if $s\le t$. In particular, knowing every pair price suffices to price every mixture of three types, regardless of how many copies of each are processed together.

<!-- page -->

## 1.2. A sharp interaction order

On the first differing set of $s$ names, each sign of the parity occurs on $2^{s-2}$ unoriented splits. Hence each list needs at least $|\lambda|2^{s-2}$ blocks. Conversely, on any even $s$ take all splits of positive parity for one list and all of negative parity for the other. Use one representative of each split, for example by fixing the first bit to zero. Every proper restriction agrees, by flipping a deleted sign.

With $m\ge2$ names and $k\ge1$ blocks, the smallest maximal probe size sufficient in the worst case is consequently

$$
\boxed{\min\{2\lfloor m/2\rfloor,\ 2+2\lfloor\log_4 k\rfloor\}.}
$$

For unused blocks append identical columns. Extra names can duplicate an existing row. The formula allows distinct names to describe the same task. For example, the worst case needs pairs for $k=1,2,3$, four names from $k=4$ through $15$, and six names starting at $k=16$, provided enough names are available.

### Four types, four blocks

| Name | First list | Second list |
|---|---|---|
| 1 | 1000 | 0000 |
| 2 | 0100 | 0011 |
| 3 | 0010 | 0101 |
| 4 | 0001 | 0110 |

Every pair has Hamming distance two in each list. Even knowing the exact prices for all mixtures of up to three types leaves the full probe ambiguous. The first list saves four bits, the second six. Their prices for one copy of each are $44$ and $42$ bits.

### Measurement error

On a first differing probe, the price difference per instance is at least $\binom{s-2}{s/2-1}/s\ge1/2$. The inequality holds at $s=2,4$ and the ratio increases thereafter. Thus absolute measurement error strictly below a quarter bit per instance on each required probe still permits unique identification of the entire price function. A constant split versus a separating split on two names shows that the quarter cannot be increased.

<!-- page -->

## 2. The most revealing proportions

Take a first differing set of $s$ names as in §1.1. Give them counts $w_i$, total $n>0$. **Equal proportions maximize the price difference per instance.** In fact the absolute difference is bounded by

$$
|\lambda|\min_i w_i\binom{s-2}{s/2-1}.
$$

Equal counts give equality by §1.1. Otherwise $\min_i w_i<n/s$.

### A bound for monotone sets

Let $\mathcal F$ be an upward-closed family of subsets of $q\ge1$ elements. Its even–odd imbalance is at most $\binom{q-1}{\lfloor(q-1)/2\rfloor}$.

Indeed the fraction of the $j$-element sets in $\mathcal F$ is nondecreasing in $j$, by taking prefixes of a random permutation. Hence the fractions are a mixture of step functions. For a step starting at $r\ge1$, the alternating sum of the level counts is $(-1)^r\binom{q-1}{r-1}$. The all-zero and all-one steps contribute zero.

### Applying the bound

A column saves $(n-|w\cdot u|)/2$. Thus the gap is

$$
\frac{|\lambda|}{4}\left|\sum_u\left(\prod_i u_i\right)|w\cdot u|\right|.
$$

Put $x=w_1=\min_i w_i$ after reordering and $y=\sum_{i>1}w_i u_i$. Pairing the two signs of $u_1$ produces

$$
|y+x|-|y-x|=2\int_{-x}^x
(\mathbf1_{y\ge z}-1/2)\,dz.
$$

For each $z$, the sets of positive signs among the other $s-1$ positions satisfying $y\ge z$ form a monotone family. The constant part cancels in the alternating sum. Apply the imbalance bound at each $z$ and integrate to get the claim.

For $k\ge 2^{s-2}$ the largest gap per instance on a first differing set of size $s$ is therefore

$$
\left\lfloor\frac{k}{2^{s-2}}\right\rfloor \frac1s\binom{s-2}{s/2-1}.
$$

Repeat the parity lists of §1.2 and pad with identical columns.

<!-- page -->

## 2.1. How much can larger mixtures hide?

Suppose all probes through size $t$ agree in two lists of equal width. Over all list sizes, block counts and mixtures, the **supremum price difference per block per instance** is

$$
E_t=\inf_{\deg P\le t}\max_{-1\le x\le1}
\big||x|-P(x)\big|.
$$

Choose a column uniformly and orient its signs $u$ by a fair global reversal. For normalized mixture weights $w$ the saving per block per instance is $(1-\mathbb E|w\cdot u|)/2$. By §1.1 the first $t$ moments of $w\cdot u$ match, since each monomial uses at most $t$ names. Subtracting the same polynomial from both expectations bounds the gap by $E_t$.

### Realizing the bound

Restrict to the grid $x_j=2j/m-1$, $0\le j\le m$. By linear programming duality, the best uniform error there equals the maximum of

$$
\sum_j c_j|x_j|,\qquad
\sum_j |c_j|\le1,\quad
\sum_j c_j x_j^r=0\quad(0\le r\le t).
$$

If positive, the optimum uses unit absolute mass. Choose a rational optimizer. Twice its positive and negative parts give probability laws with matching moments. Under each law sample $j$, then a uniform column with $j$ positive signs out of $m$. A specified pattern on $r$ names with $a$ positive signs has probability $(j)_a(m-j)_{r-a}/(m)_r$, with falling factorials. This is a polynomial of degree at most $r$ in $j$. Thus the laws match through $t$ names. Clear denominators to obtain equally many actual columns. The uniform mixture gives exactly the grid error.

On nested dyadic grids these errors increase to $E_t$. The minimizing polynomials have bounded coefficients by evaluation at $t+1$ fixed distinct grid points. A convergent subsequence therefore achieves the limiting bound on a dense set, hence everywhere.

For example $E_2=E_3=1/8$. The polynomial $x^2+1/8$ gives the upper bound and the four-name table attains it. At $t=4$ the eight-name grid gives $1/15$, exceeding $1/16$ for six names. Give each possible column of weight $j$ signed multiplicity $(12,-5,0,3,-4,3,0,-5,12)_j$ for $j=0,\ldots,8$. The sign selects the list.

<!-- page -->

## 2.2. Reconstructing prices adaptively

Testing every subset is unnecessary. **At most $k(m-1)$ probes suffice**, at the sharp size limit of §1.2. Even the quarter-bit noise guarantee survives.

Orient each column so name 1 has sign $+1$. Start with its known count $k$ and add names one at a time. Suppose the old patterns form a known set $P$ with known multiplicities. For subsets $S$ of old names excluding 1, consider the functions

$$
\chi_S(u)=\prod_{i\in S}u_i.
$$

Greedily keep a basis on $P$ in increasing size, breaking ties lexicographically. These functions span since products of $(1\pm u_i)/2$ isolate patterns. The basis is closed under taking subsets. If $T\subset S$ was rejected, multiply its earlier expansion by $\chi_{S\setminus T}$. Overlapping indices cancel, reducing degree. Without overlap the order is preserved. Thus $S$ would also be rejected.

### One probe per basis element

For a new name $x$, recover the sum of $u_x\chi_S(u)$ over columns, in basis order. Probe $S\cup\{x\}$, adding name 1 if needed for even size. Expand the saving $f$ of one column in sign products. By orthogonality the coefficient of $\chi_T$ on an $r$-name probe is $2^{-r}\sum_u f(u)\chi_T(u)$. Odd terms vanish by global reversal. All proper even terms are known from the old counts or earlier probes. The top coefficient is the nonzero alternating sum in §1.1 divided by $2^r$.

The possible top sums differ by multiples of $2^{r-1}$, since the sum of all even products equals $2^{r-1}$ on a constant pattern and zero otherwise. The resulting price spacing is at least half a bit per instance by §1.2, so rounding recovers the true value.

Inverting the basis gives the signed count of the new bit at each old pattern. Its total and signed counts determine its two extensions. Each step uses $|P|\le k$ probes. Since every chosen $S$ has $2^{|S|}\le|P|$, rounding $|S|+1$ up to even stays within the claimed limit.

<!-- page -->

## 2.3. Every binary task on four readers

Is five the smallest number of readers in §1? The search leads to a classification. Take any four-by-four binary matrix, with one private bit per reader. Ignore the diagonal, which each reader can supply locally. The remaining twelve bits give 4,096 patterns, including singular tasks. Write $B_n$ for the exact cost of $n\ge1$ copies with pooling within each reader.

**Theorem.** The following table is exhaustive. The counts refer to labeled patterns before identifying permutations. Every price is attained by a linear code, with a converse allowing arbitrary decoders.

| Exact price | Patterns |
|---|---:|
| $0$ | 1 |
| $n$ | 165 |
| $2n$ | 2,430 |
| $3n$ | 1,254 |
| $\lceil 5n/2\rceil$ | 144 |
| $2n+\mathbf1_{n=1}$ | 88 |
| $2n+\mathbf1_{n\ {\rm odd}}$ | 14 |

### Proof by finite reduction

At a fixed public message, knowing input word $i$ gives its requested parity. Close any set of known linear forms under addition and this rule. Let $f$ be the fewest individual words needed to generate all four. A message covers at most $2^{fn}$ inputs. If $r$ is the smallest binary rank after any diagonal correction, then

$$
(4-f)n\le B_n\le rn.
$$

The upper bound sends a basis of the corrected outputs for each instance. Evaluate both integers on each pattern by trying the 16 starting subsets and 16 diagonal corrections. They agree in the first four rows of the table. All 246 remaining cases have $f=2,r=3$. Up to simultaneous permutation of rows and columns they give the 13 representatives on the next two pages.

On each representative a fixed message at length one covers at most two inputs. Translate one input to zero. For each pair of distinct nonzero differences $u,v$ the check finds a reader with zero local difference and nonzero demanded difference in at least one of $u,v,u+v$. Thus no three inputs can occur together. This proves $B_1=3$.

*Notes.* The finite parts of §§2.3–2.7 are proved by exhaustive enumeration. The archive includes the complete enumeration and all certificates in four6.py.

<!-- page -->

## 2.4. The half-integral cases

Use decimal masks for the four coordinates $a,b,c,d$ with values $1,2,4,8$. For example 13 denotes $a+c+d$. A row tuple lists the four requests. The following six representatives each have 24 labelings.

| Requests | $(x,y,z,j)$ | Three generators on two copies |
|---|---|---|
| $(2,12,9,7)$ | $(1,4,5,13)$ | $11,53,192$ |
| $(2,12,10,7)$ | $(1,4,6,14)$ | $11,53,192$ |
| $(2,13,2,3)$ | $(1,4,5,2)$ | $7,89,153$ |
| $(2,13,10,7)$ | $(1,4,6,14)$ | $5,26,192$ |
| $(6,5,9,3)$ | $(1,2,8,7)$ | $7,88,176$ |
| $(6,5,11,5)$ | $(1,2,3,7)$ | $5,57,82$ |

### Two ways to determine everything

Take a uniform successful input $T$ at a fixed message. Evaluate the four forms in the middle column on $T$ to obtain $X,Y,Z,J$. In each row the closure rule of §2.3 gives all of $T$ from $X,Y$ and also from $J,Z$. Moreover $J$ belongs to each of the closures of $X$ and $Y$ separately. For example in the first row, $a$ gives $b$ and then $c+d$. Meanwhile $c$ gives $a+d$. Either starting word therefore determines $a+c+d$.

Since $J$ is a common function, $I(X;Y)\ge H(J)$. It follows that

$$
\begin{aligned}
H(T)&=H(X,Y)\le H(X)+H(Y)-H(J),\\
H(T)&=H(J,Z)\le H(J)+H(Z).
\end{aligned}
$$

Adding gives $2H(T)\le3n$. Counting messages gives $B_n\ge\lceil5n/2\rceil$.

### A code for two copies

Read each generator as eight bits, low four for the first copy. The generators are independent. On all eight vectors they span, a zero pair of private bits at any reader implies a zero pair of requested bits. By linearity each coset therefore works as one message. Sending the coset index takes five bits. Pair copies and send a possible last one in three bits to attain the bound.

<!-- page -->

## 2.5. When does the extra bit recur?

For the seven remaining representatives the lower bound is $2n$. Here are diagonal corrections giving rank two over extension fields. Use the power basis in increasing degree, with the same binary mask convention. The moduli are $t^2+t+1$ and $t^3+t+1$.

| Requests | Labelings | Width two | Width three |
|---|---:|---|---|
| $(0,1,9,7)$ | 24 | $(0,2,3,2)$ | $(0,2,7,4)$ |
| $(0,5,9,3)$ | 8 | $(0,2,2,2)$ | $(0,2,6,4)$ |
| $(2,1,1,7)$ | 24 | $(2,3,2,0)$ | $(2,5,6,0)$ |
| $(2,1,9,7)$ | 24 | $(2,3,2,3)$ | $(2,5,6,3)$ |
| $(2,4,1,7)$ | 8 | $(2,2,2,0)$ | $(2,4,6,0)$ |
| $(6,9,10,5)$ | 6 | $(2,2,3,3)$ | — |
| $(6,12,11,5)$ | 8 | $(2,2,2,2)$ | — |

One may check the ranks over the binary field after expanding each field multiplication. Every $n\ge2$ is a sum of twos and threes, settling the first five rows.

### The last two rows

If $2n$ bits suffice, some message has $2^{2n}$ successes. As $a,b$ determine everything, every pair $a,b$ occurs. Write $c=f(a)+b$. In row six we have $d=a+g(b)$ and $b+d$ is a function of $c$. In row seven $d=c+g(b)$ and $a+b+d$ is a function of $c$. Thus in both rows, absorbing $c$ into that function if necessary,

$$
h(f(a)+b)=a+b+g(b).
$$

This forces $f$ injective. With $u=f(a)$ we have $h(u+b)=f^{-1}(u)+b+g(b)$. Setting each argument to zero in turn shows $h-h(0)$ is additive. Thus $f,g$ are affine with linear parts $F$ and $I+F^{-1}$.

The final reader recovers $a+c$ from $d$. In row six the linear part of this decoder must be $I+F$ by varying $a$, so $(I+F)(I+F^{-1})=I$ by varying $b$. In row seven it must be $F$ by varying $b$, so $F^2=I+F$ by varying $a$. Both give $F^2+F+I=0$. Nonzero vectors then have orbits of size three, forcing $n$ even. This proves the last line of §2.3.

<!-- page -->

## 2.6. Five readers are necessary

**Theorem.** Suppose two binary matrices differ in just one entry. Each has exact repeated cost $rn$ for all positive lengths, with the same $r$. If one copy of each costs $2r-1$ bits together, there must be at least five readers.

A diagonal change is locally irrelevant, so only an off-diagonal entry can work. Pad smaller systems to four readers by adding readers who want only their own bit. This preserves every price, by fixing the new inputs for the converse. By §2.3 only the first four rows of its table need to be checked.

Permute the readers to put the change in the first row and second column. Set every diagonal entry to zero. Orient the pair $A,B$ so that this entry changes from zero to one. There are $2^{11}$ possibilities before filtering by pure price.

### A finite obstruction to joint coding

On the eight binary input coordinates consider differences $t=(u,v)$ of two assignments. Call a difference admissible if for every reader $i$

$$
u_i=v_i=0\quad\Longrightarrow\quad (Au)_i=(Bv)_i=0.
$$

Every pairwise difference in a single message class must be admissible. Translate one member to zero. On the nonzero admissible differences form a graph joining $s,t$ when $s+t$ is admissible. A class with $K$ elements requires a clique of size $K-1$.

| Pure price $r$ | Pairs remaining | Class size required $2^{9-2r}$ | Pairs passing |
|---|---:|---:|---:|
| 1 | 19 | 128 | 0 |
| 2 | 821 | 32 | 0 |
| 3 | 355 | 8 | 0 |

The class size follows by dividing 256 inputs by the proposed number of messages. To verify the last column, try every possible least vertex of a clique, restricting its successors to larger neighbors. Stop a branch if too few candidates remain. Every clique has one increasing enumeration, so this discards none of the required size.

This finishes the proof. The test includes singular matrices. Section 1 attains the minimum with two invertible matrices. The common linear pure price and the full one-bit saving on the first pair are both hypotheses of this conclusion.

<!-- page -->

## 2.7. Which lengths identify a four-reader task?

The classification makes the inverse problem elementary. A set of batch lengths determines every pure price sequence on four readers **if and only if** it includes one and at least one odd length greater than one.

Indeed $2n$ and $2n+\mathbf1_{n=1}$ agree everywhere except one. The latter and $2n+\mathbf1_{n\ {\rm odd}}$ agree at one and all even lengths. Conversely, one separates the first three linear prices and leaves only four candidates with $B_1=3$. At any odd $n\ge3$ their costs are strictly ordered,

$$
2n<2n+1<(5n+1)/2<3n.
$$

At lengths one and three the smallest separation in the larger of the two per-instance discrepancies is $1/3$. Measurement error strictly below $1/6$ bit per instance suffices. Even observing every length cannot improve this guarantee, since the two extra-bit formulas differ most per instance at length three.

### How many entries change the answer?

Let $S$ denote a penalty only at one, $O$ a penalty at all odd lengths and $H$ the half-integral rate. Flip one of twelve off-diagonal entries. Count all directed changes between the seven price sequences, keeping the four readers labeled.

| From / to | $0$ | $n$ | $2n$ | $3n$ | $H$ | $S$ | $O$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $0$ | 0 | 12 | 0 | 0 | 0 | 0 | 0 |
| $n$ | 12 | 456 | 1,512 | 0 | 0 | 0 | 0 |
| $2n$ | 0 | 1,512 | 19,704 | 5,904 | 1,224 | 720 | 96 |
| $3n$ | 0 | 0 | 5,904 | 8,520 | 360 | 240 | 24 |
| $H$ | 0 | 0 | 1,224 | 360 | 96 | 0 | 48 |
| $S$ | 0 | 0 | 720 | 240 | 0 | 96 | 0 |
| $O$ | 0 | 0 | 96 | 24 | 48 | 0 | 0 |

Every one-entry change to an $O$ pattern changes its price sequence. Checking all $88\times14$ pairs shows that the minimum Hamming distance from $S$ to $O$ is three. The examples $(0,5,9,3)$ and $(14,5,9,3)$ differ only in what the first reader needs. The second is the pattern from *The Last Bit*. They agree in their first two prices and their limiting rate.

<!-- page -->

<!-- part II   /   THE GEOMETRY OF MIXTURES -->

## 3. The cost of an interaction graph

An elementary task $u\to v$ asks reader $u$ for the parity of its own bit and the bit at $v$. Other readers want their own bits. Equivalently, $u$ wants the bit at $v$. In a batch with $m_e$ copies of each type $e$, group these active bits into one word per edge. A reader knows its incoming words and wants its outgoing words. Fixing all other bits gives a converse for this reduced problem. Ignoring them gives an achievable code.

Let $C(m)$ be the largest set of assignments of edge words on which the outgoing words of every vertex are functions of its incoming words. These are consistent assignments of a graph guessing game [2]. Write $|m|=\sum_e m_e$ and let $B(m)$ denote the exact broadcast price.

### An operational count

A fixed message covers at most $C(m)$ active inputs. Conversely any binary translate of a consistent set works, because readers can translate their private words and restore the output shifts. For $M$ random independent translates the expected missed count is at most $2^{|m|}\exp(-MC(m)/2^{|m|})$. Taking $M=\lceil(|m|+1)2^{|m|}/C(m)\rceil$ and sending an index yields

$$
|m|-\log C(m)\le B(m)\le |m|-\log C(m)+O(\log(2+|m|)).
$$

For real counts $c\ge0$ per unit of scale define

$$
\gamma(c)=\lim_{n\to\infty}n^{-1}\log C(\lfloor nc\rfloor),\qquad
b(c)=\lim_{n\to\infty}n^{-1}B(\lfloor nc\rfloor)=|c|-\gamma(c).
$$

Concatenation gives superadditivity of $\log C$. Adding one bit increases it by between zero and one. For the upper bound, fix that bit to its more frequent value on a maximizing set. Superadditivity along each rounded ray gives the limit. Rescaling by integers, then rationals and continuity gives homogeneity. Thus $\gamma$ is concave, monotone and 1-Lipschitz in the sum norm.

*Notes.* Costs are in bits. Divide $b(c)$ by $|c|$ for the price per individual instance. This part uses the elementary tasks from *Composition and the entropy cone*.

<!-- page -->

## 3.1. An exact entropy optimization

For a profile $h$ of joint entropies on the edge set $E$, put $h_e=h(\{e\})$. Write $I_v,O_v$ for the incoming and outgoing edges at $v$. Define $h(S\mid T)=h(S\cup T)-h(T)$. Let $\mathcal E$ be the closed cone of almost entropic profiles, the closure of positive multiples of finite joint entropy vectors.

**Theorem.** The asymptotic saving is exactly

$$
\boxed{\gamma(c)=\max_{h\in\mathcal E}
\left[h(E)-\sum_v h(O_v\mid I_v)-\sum_e(h_e-c_e)_+\right].}
$$

Here $x_+=\max(x,0)$. The penalties have coefficient one. One can equivalently impose zero conditional entropies and the edge bounds $h_e\le c_e$ as hard constraints.

### Proof

Put the uniform law on maximizing consistent sets at $\lfloor nc\rfloor$ and divide all entropies by $n$. A convergent subsequence exists by the edge bounds. The limit satisfies the hard constraints and has total entropy $\gamma(c)$. This gives an optimizer once the converse is shown.

Start with a rational joint distribution of edge variables. At lengths $r$ clearing its denominators, take all lists having precisely that empirical distribution. There are $2^{r h(E)+o(r)}$ such lists. Each marginal list has a support of size $2^{r h_e+o(r)}$. At a vertex and fixed incoming list there are at most $2^{r h(O_v\mid I_v)+o(r)}$ possible outgoing lists. These counts follow from multinomial coefficients.

Independently at each vertex and each incoming list choose one possible outgoing list uniformly. By expectation there is a consistent subset whose log size is at least $r[h(E)-\sum_v h(O_v\mid I_v)]+o(r)$. Relabel each marginal support by binary strings, rounding lengths up. If an edge exceeds its budget, fix the surplus bits to their most frequent joint setting and delete them. Each deleted bit costs at most one bit in the log count. Pad shorter edges with zeros.

Divide by $r$. Homogeneity gives the statement for scaled entropy profiles, and continuity gives it on the closure.

<!-- page -->

## 3.2. Information inequalities as prices

For the same graph define a compact convex set of weights

$$
\mathcal K=\left\{\lambda\in[0,1]^E:
h(E)\le\sum_v h(O_v\mid I_v)+\sum_e\lambda_e h_e
\ \text{for every finite joint law}\right\}.
$$

**Duality.** Every asymptotic saving is the cheapest valid bound,

$$
\gamma(c)=\min_{\lambda\in\mathcal K}\lambda\cdot c.
$$

Indeed every such weight bounds the hard-constraint optimum. Conversely at positive $c$ take a supporting plane above the concave function $\gamma$. Homogeneity makes its intercept zero. Monotonicity and the coordinate Lipschitz bounds make its slope $\lambda$ lie in the unit cube. Apply §3.1 with capacities equal to the singleton entropies of an arbitrary law. It gives the inequality defining $\mathcal K$. Compactness and continuity handle zero capacities.

In particular $\mathcal K$ consists of exactly the cube points majorizing $\gamma$ on the nonnegative orthant. Equality of all asymptotic prices is equivalent to equality of these sets of information inequalities.

### The best distinguishing mixture

Compare two graphs on the same list of edge labels. The largest price difference per instance is exactly a Hausdorff distance,

$$
\sup_{c\ge0,\ |c|=1}|b_1(c)-b_2(c)|
=d_{\rm H}^{\infty}(\mathcal K_1,\mathcal K_2).
$$

The right side uses the largest coordinate difference. To see the easy bound, move an optimizer to a nearest point in the other set. For the reverse direction suppose the left side is at most $a$. Every $\lambda\in\mathcal K_1$ satisfies $(\lambda+a\mathbf1)\cdot c\ge\gamma_2(c)$ on the entire orthant. Truncating coordinates above one preserves this property. Indeed set the corresponding capacities to zero, apply the bound, then restore them using the Lipschitz estimate. This yields a point of $\mathcal K_2$ within $a$. Exchange the two sets to conclude.

*Notes.* Task families may share the same names but assign them to different edges. Parallel labels can be retained as separate words. The metric concerns limiting rates, leaving finite overheads invisible.

<!-- page -->

## 4. One mixture parameter is enough

The earlier entropy construction ruled out a finite maximum of linear formulas across a high-dimensional family. It left open whether an explicit two-dimensional slice could already have infinitely many slopes. We obtain a stronger obstruction.

**Theorem.** There are two concrete batches $P,Q$ of elementary tasks on 102 readers, of lengths 2,469 and 3,949. Pool the raw bits of each reader across repetitions. At a fraction $t$ of batches of type $Q$ the limiting cost per batch is

$$
2359+1427t+D(t).
$$

For sufficiently small $t>0$ and positive constants $a,b$,

$$
\boxed{a\,\frac{t}{\log(1/t)}
\le D(t)\le b\,\frac{t}{\sqrt{\log(1/t)}}.}
$$

Here $D(0)=0$. The graph of the rate on **any** right neighborhood of zero cannot be specified by a finite Boolean combination of polynomial equalities and inequalities with real coefficients. In particular it has infinitely many slopes. A batch here is a prescribed multiset of elementary tasks. The theorem does not represent each entire batch by a single elementary matrix.

### The two endpoints

Let $h(t)$ be the following monotone profile on four letters. The empty set has value zero. Feed $h(0)$ and $h(1)$ into the linear recipe on the next page to obtain $P,Q$.

| Subsets | Value |
|---|---:|
| $A,B$ individually | $3$ |
| $C,D$ individually | $2+t$ |
| $AB,AC,AD,BC,BD$ | $3+t$ |
| $CD$, all triples, and $ABCD$ | $3+2t$ |

The proof uses the exponential inequalities of Dougherty, Freiling and Zeger [4] and a distribution of Csirmaz [5]. The additional step is to put those distributions within a controlled distance of **one fixed affine line** in the full space of entropy profiles. The construction gives integral endpoints for the operational experiment.

*Notes.* The two endpoint batches are supplied as edge-count lists. The bounds describe the order of the deviation within a logarithmic factor. They do not determine its leading constant.

<!-- page -->

## 4.1. Converting a profile into a batch

Here is the graph from our preceding note, based on entropy tests of Chan and Grant [3]. Use $T=h(ABCD)$ and $h_i=h(\{i\})$. Make a lower test for each nonempty $S$ and an upper test for each $S$ with at least two letters. For the latter set $i=\min S$ in alphabetical order and $R=S\setminus\{i\}$. Capacities are numbers of elementary instances. A named transmission uses its own directed edge. All relay outputs in the converse may be arbitrary functions of their inputs.

### Shared words

Each of the 26 test decoders returns a word $U_j$ of capacity $T$ to its own relay. The relay forwards it to all other test decoders and a mixer. The mixer sends one word $X$ of capacity $T$ to a distributor. The distributor sends $V_i$ of capacity $h_i$ to a dedicated relay for each letter. Each forwarded copy has the capacity of the named word.

Each lower decoder receives $V_S$ and an edge of capacity $T-h(S)$ from the distributor. The other $U$ words are already available.

### The eleven upper tests

Each has a second decoder returning a word $K$ of capacity $h_i$ to its own relay. This relay sends it to the main decoder and to a vertex receiving $V_i$ as well. This vertex sends $W$ of capacity $h_i$ to a relay reaching both decoders. In addition to the inputs just specified, use the following edges.

| Recipient | Additional inputs |
|---|---|
| Main decoder | All other $U$ words and a supplement of size $T-h_i$ from $X$ |
| Second decoder | $V_R$ and a supplement $Z$ of size $h(S)-h(R)$ from $X$ |

The second decoder gets no other inputs. Deleting all return edges makes the graph acyclic. Thus their total capacity $L=26T+\sum_{\rm upper} h_i$ bounds $\gamma$ from above.

Denote the full vector of capacities by $c(h)$. The 870 entries at $h(t)$ sum to $2469+1480t$, and $L=110+53t$. Thus the stated deviation is $D(t)=L-\gamma(c(h(t)))$. Rounding the batch counts changes no limit by §3.

<!-- page -->

## 4.2. The quantitative transfer

**Lemma.** For a monotone normalized profile $h$ the deficit $\delta=L(h)-\gamma(c(h))$ satisfies

$$
\operatorname{dist}_\infty(h,\mathcal E_4)\le6\delta,\qquad
\delta\le K_0\operatorname{dist}_\infty(h,\mathcal E_4)
$$

where $K_0$ may be the sum of the absolute coefficients of the linear maps $L,c$.

Take the hard optimizer of §3.1. All entropy arguments hold for its normalized limit. Return words determine every edge. Thus each subset of return words, conditioned on the others, has entropy at least its capacity minus $\delta$.

At a lower test the main decoder must recover $U_j$ given the other returns, $V_S$ and a supplement of capacity $T-h(S)$. Hence $H(V_S)\ge h(S)-\delta$. At an upper test the corresponding argument gives $H(W\mid K)\ge h_i-\delta$. Since $W$ depends on $V_i,K$, we get $H(V_i\mid W,K)\le\delta$. Also $X,K$ together determine $U_j,K$ given the remaining returns, so $H(X,K)\ge T+h_i-\delta$. The second decoder recovers $K$ from $W,X$, giving $H(W\mid X)\ge h_i-\delta$ and $I(W;X)\le\delta$. Consequently

$$
H(V_i\mid V_R,Z)\le H(V_i\mid W,K)+I(W;X)\le2\delta .
$$

Here $V_i,V_R,Z$ depend on $X$ and $K$ is available given $W,V_R,Z$. Inducting on $|S|$ yields $H(V_S)\le h(S)+2(|S|-1)\delta$. This proves the first bound, also for any feasible entropy vector at the given deficit.

For entropic $h$ use uniform joint type classes as in §3.1. The independent $U$ words add to a joint index $X$, each missing summand recoverable from the sum and the others. Use the projected indices as $V_i$. Each lower supplement indexes the joint word given $V_S$. The upper main supplement indexes it given $V_i$. At upper tests send $W=V_i+K$ with independent uniform $K$, and use $Z$ to index $V_i$ given $V_R$. Type-class fibers have equal size by permutation symmetry. Round the joint index width down, using a subset of the joint class, and round all other widths up. This attains zero deficit in the limit. Closure and the Lipschitz bound give the second inequality.

<!-- page -->

## 4.3. A lower bound from information inequalities

Use letters as variables and write

$$
\begin{aligned}
J&=I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D),\\
F&=I(A;B\mid C),\\
G_C&=I(A;C\mid B)+I(B;C\mid A),\\
G_D&=I(A;D\mid B)+I(B;D\mid A),\qquad G=G_C+G_D .
\end{aligned}
$$

The exponential family of [4, Theorem 10], in the indexing of [5, Theorem 2], gives for each integer $k\ge1$ and every almost entropic profile

$$
(2^k-1)J\le F+k2^{k-1}G_C+(k2^{k-1}-2^k+1)G_D .
$$

On our line $J=t$, $F=1-t$ and $G_C=G_D=0$. Thus every $t>0$ violates some member of the family. We need the size of the violation.

If an almost entropic profile is within $d$ in largest coordinate distance, the changes in $J,F,G$ are bounded by $10d,4d,16d$ respectively, by expanding into joint entropies. Both components of $G$ are nonnegative on that profile. Consequently

$$
2^kt-1\le [10(2^k-1)+4+8k2^k]d.
$$

Choose $k=\lceil\log(2/t)\rceil$. By §4.2,

$$
D(t)\ge \frac{t}{12(10+8k)} .
$$

### What a finite list misses

At $t=0$ the profile comes from three independent bits, shared respectively by all four letters, by $ABC$ and by $ABD$. For any finite list of the displayed inequalities the point $h(t)$ still passes that list for all sufficiently small $t$. Its true deficit is positive throughout the punctured interval. The next step shows it is also smaller than every fixed positive multiple of $t$ near zero.

<!-- page -->

## 4.4. A family of distributions near the line

We spell out the finite construction from Csirmaz [5]. Use an odd integer $m$ and a set $S$ of $r$ residues with no nonconstant three-term arithmetic progression. We need $\Delta=\log(m/r)=O(\sqrt{\log m})$.

For completeness take $d=\lceil\sqrt{\log m}\rceil$, $l=\lfloor(m/2)^{1/d}/2\rfloor$ and all $d$-digit vectors with entries $0,\ldots,l-1$ in base $2l$. Keep a largest class of equal squared norm. It has at least $l^d/(1+d(l-1)^2)$ members. All numbers are below $m/2$, so a progression modulo $m$ is an integer progression. Addition has no carries and a sphere contains no nontrivial midpoint of two of its points. These estimates give the claimed bound for large $m$.

### The random variables

Choose $k$ uniformly modulo $m$, $s$ uniformly in $S$, independently, and put $i=k-s$, $j=k+s$. Draw an independent uniform binary word $w$ of length $m$. The values $A,B$ are $w$ and $w$ with bit $k$ flipped. Give $C$ the index $i$ and all bits of $w$ outside $i+S$. Give $D$ the index $j$ and all bits outside $j-S$.

The omitted sets meet exactly at $k$. A second intersection would give a second pair of elements of $S$ with midpoint $s$. Thus $C,D$ together recover $i,j$ and all but one bit. These indices determine $k,s$ since $m$ is odd. With $l_m=\log m$ the entropy table is

| Subsets | Entropy |
|---|---:|
| $A,B$ individually | $m$ |
| $C,D$ individually | $m-r+l_m$ |
| $AB,AC,AD,BC,BD$ | $m+l_m$ |
| $CD$ | $m+2l_m-\Delta-1$ |
| Triples and full set | $m+2l_m-\Delta$ |

The two long words reveal the flipped position. Either long word and one of the short records reveal just the long word and the record’s index, since the flipped bit is absent there. Every triple recovers the full outcome.

<!-- page -->

## 4.5. Straightening the family

Let $u_S$ be the entropy vector of one fair bit copied to the letters of $S$, other letters constant. Thus $u_S(R)=\mathbf1_{S\cap R\ne\varnothing}$. With $v=h(1)-h(0)$, the table of §4.4 is exactly

$$
(m-2r)u_{ABCD}+r(u_{ABC}+u_{ABD})+l_m v-e,
$$

where $e$ is zero except for $\Delta+1$ on $CD$ and $\Delta$ on the triples and full set. Divide by $m$ and add independent shares with coefficients $2r/m$ on $u_{ABCD}$ and $1-r/m$ on each of $u_{ABC},u_{ABD}$. These coefficients are nonnegative. The result is an almost entropic point

$$
h(t_m)-e/m,\qquad t_m=(\log m)/m.
$$

The large common components have canceled exactly. By §4.2,

$$
D(t_m)\le K_0(1+\Delta)/m
=O\left(t_m/\sqrt{\log(1/t_m)}\right).
$$

The successive odd $m$ give decreasing $t_m$ at large $m$ with ratios tending to one. Convexity of $D$ and $D(0)=0$ make $D(t)/t$ nondecreasing. This extends the bound to every sufficiently small positive $t$ and finishes the estimates of §4.

### Why a finite polynomial description fails

Write $z=D(t)/t$. It tends to zero more slowly than every positive power of $t$. In any nonzero polynomial evaluated at $(t,D(t))$, replace the second argument by $tz$. Among the terms take the lowest power of $t$ and then the lowest power of $z$ at that degree. This single term dominates all others for sufficiently small $t>0$. Thus the polynomial cannot vanish there.

If a finite Boolean combination of polynomial conditions defined the graph, every point on it would have to lie on the zero set of some nonzero defining polynomial. Otherwise all signs would be locally constant and the graph would contain an open disk. The preceding argument rules this out. Subtracting the affine part of the price preserves this conclusion.

*Notes.* This establishes a result for one scalar rate function on a fixed mixture line. Non-semialgebraicity of the entire four-variable cone by itself would not imply this statement.

<!-- page -->

<!-- part III   /   APPROXIMATE REALIZABILITY -->

## 5. A fixed success gap at weight three

The sparse construction in §§8–9.2 of *Composition and the entropy cone* tests equations between unknown binary linear operators. It uses a unit triangular matrix with at most three ones per row and column. We prove a stability statement for those same matrices.

**Theorem.** Let $N$ be the lower bound per instance from that construction. If the equations have no solution on $G=\mathbb F_2^n$, the fraction of inputs answered correctly at any one forced message is at most

$$
(1-2^{-15})\,2^{-Nn}.
$$

The gap is independent of the word length, number of operators and number of equations. The argument uses the way the matrix implements its dependencies.

### Passing to three free words

Each signal has one occurrence per defining dependency. An occurrence is a path of private words. Fresh check readers request differences between neighbors. Fixing the message and all private check words fixes these differences on successes. Unary rules link the occurrences of a signal cyclically, so any occurrence determines all the others there.

For a dependency with several inputs, successive partial sums end at its target occurrence. The difference at each step is computed by a reader holding a copy of just one input, up to a fixed offset. Thus the target occurrence is a sum in $G$ of separate functions of the listed inputs.

All noncheck words on successes are determined by three roots $X,Y,Z$, each taking values in $G$. Indeed the dependencies generate the signals from these roots, and then every partial sum is fixed. There are $N+3$ noncheck words. Consequently a violation of the theorem gives a check slice realizing a set $\Gamma$ of root triples of density greater than $1-\epsilon$, with $\epsilon=2^{-15}$.

All dependencies hold on this same set. We can relabel any signal by a permutation. Extend partially defined functions arbitrarily whenever we evaluate them outside the set.

<!-- page -->

## 5.1. Recovering two binary sums

Among the reference signals are $U,V,W$. In each of the four triples

$$
XYU,\qquad XZV,\qquad YZW,\qquad UVW
$$

any two signals determine the third. Take the defining occurrences for $U$ from $X,Y$ and for $V$ from $X,Z$. By §5 they have the form

$$
U=f(x)+g(y),\qquad V=a(x)+b(z).
$$

Each unary map agrees with some permutation except on a fraction at most $\epsilon$ of its arguments. For example, fix $y,z$ with more than a $1-\epsilon$ fraction of $x$ present. On this set $f$ is injective by recovery of $X$ from $U,Y$. Extend that injection to a permutation. Use the corresponding slices for the other maps.

Relabel the roots and discard the four exceptional sets. On a set of density greater than $1-5\epsilon$ we now have $U=x+y$ and $V=a(x)+z$ with $a$ a permutation.

### Testing translations

For any fixed $u$ write $D_u a(x)=a(x+u)+a(x)$. Compare

$$
(x,y,z),\qquad (x+u,y+u,z+D_u a(x)).
$$

They give the same $U,V$, hence the same $W$. Repeat with another $x'$ and the same $y,z$. The original two $W$ values agree because $Y,Z$ determine them. Thus the shifted ones agree as well. Recovering the shifted $Z$ from $W$ and $y+u$ gives $D_u a(x)=D_u a(x')$.

For independent uniform $x,x',y,z$ each of the four triples is uniform. Thus for each $u$ the equality holds with probability greater than $1-20\epsilon$. The most common derivative value $Hu$ has at least this probability since a collision probability is at most the largest atom. For any $u,v$, the three differences along $x,x+u,x+u+v$ can simultaneously take their most common values, as $60\epsilon<1$. Adding gives $H(u+v)=Hu+Hv$. No nonzero shift of a permutation has derivative zero, so $H$ is invertible.

<!-- page -->

## 5.2. The third sum

Averaging over $x,u$ and then fixing a good $x$ shows that $a$ agrees with $Hy+c$ at more than a $1-20\epsilon$ fraction of arguments $y$. Relabel $Z$ by $H^{-1}$ and $V$ by subtracting $c$ and applying $H^{-1}$. Thus on a set of density greater than $1-\alpha$, with $\alpha=25\epsilon$, we have

$$
U=x+y,\qquad V=x+z.
$$

We will repeatedly use the following observation. Suppose $P,Q$ are independent given $w$, and agree on an event of probability at least $1-\eta$. Take a most frequent conditional value $p(w)$ of $P$. Then $\Pr[P\ne p(w)]\le\eta$, because conditional agreement is bounded by the largest conditional atom of $P$. In particular on the given event the probability mass lost by requiring both values to equal $p(w)$ is at most $\eta$.

### Recovering the alphabet

Write $w=y+z$, $u=x+y$. Under the uniform law on all triples, $w,u,y$ are independent uniform words. On the retained set, $W$ is determined both by $(y,y+w)$ and by $(u,u+w)$. The observation gives a function $p$ such that $W=p(w)$ on a subset of density greater than $1-2\alpha$.

Fix a $y$ whose section in this subset has density greater than $1-2\alpha$. For more than that fraction of $w$ there is some $u$ witnessing membership. On these $w$ the function $p$ is injective because $W,y$ recover $z$. Extend the partial injection to a permutation. It differs from $p$ on at most a $2\alpha$ fraction of $w$.

Relabel $W$ by the inverse permutation. We have obtained a common set $\Omega$ of density greater than $1-\delta$, with $\delta=4\alpha=100\epsilon$, on which

$$
U=x+y,\qquad V=x+z,\qquad W=y+z.
$$

The seventh reference signal is unnecessary for this estimate. The sums of unary functions in §5 supplied the binary operation directly.

<!-- page -->

## 6. One linear operator per symbol

For each operator symbol retain four of its signals, written $A(x,y),B(z,y),C(x,z),D(y,z)$. Each allows recovery of its first input given the second. On $\Omega$ the pair $A,B$ determines $x+z$, the pair $C,D$ determines $x+y$, and $A$ is determined by $C,y+z$.

Choose $y_0$ whose section has density greater than $1-\delta$. Relabel $A,B$ so their values there are $x,z$, respectively. The reverse dependencies make these partial relabelings injective. Thus the decoder for $x+z$ adds its inputs except on at most a $\delta$ fraction of all input pairs.

On every other $y$ section the map $(x,z)\mapsto(A,B)$ is injective on the retained pairs. Consequently outside at most $2\delta$ of the full cube we have $A+x=B+z$. Apply the observation of §5.2 conditional on $y$. On $\Omega$ except for mass at most $3\delta$, both equal a common shift $f(y)$. Here and below all losses are measured on the full cube. The same argument gives $C+x=D+y=g(z)$ on $\Omega$ except for mass at most $3\delta$.

### Repairing the shifts

For a decoder $J$ we have $J(x+g(z),y+z)=x+f(y)$ except on mass at most $7\delta$. The word $x+g(z)$ is independent of $y,z$. Fix a good value for it to obtain

$$
K(y+z)=f(y)+g(z)
$$

with failure probability at most $7\delta$. Comparing $(y+u,z)$ and $(y,z+u)$, the independent derivatives $D_u f(y)$ and $D_u g(z)$ agree with probability at least $1-14\delta$. They have the same majority value $Hu$, each with probability at least $1-14\delta$. Indeed each largest atom has at least this mass and different majorities would preclude the stated agreement. As $42\delta<1$, the three-difference argument of §5.1 makes $H$ linear.

<!-- page -->

## 6.1. Testing every equation

Averaging the derivative identities as in §5.2 makes $f,g$ agree with $Hy+c$ and $Hz+c'$ respectively except on fractions at most $14\delta$. Remove the constants by relabeling the four signals. Thus on $\Omega$ each signal individually loses mass at most $17\delta$ when replaced by its corresponding formula

$$
x+Hy,\qquad z+Hy,\qquad x+Hz,\qquad y+Hz.
$$

The identity operator already has these forms by §5.2.

### A signal with two definitions

Write $A_H,C_K$ for signals of two operator symbols. A gate signal $P$ is determined both by $A_H,Z$ and by $C_K,Y$, and allows recovery of $X$ given $Y,Z$. Use the two displayed formulas in its definitions. Both decoders still give the actual $P$ on a set of density at least $1-\eta$, where $\eta=35\delta$.

Put $m=x+Hy+Kz$. Then $m,y,z$ are independent uniform words. The two decoder outputs are functions of $(m,z)$ and $(m,y)$ respectively. By §5.2 both equal some $p(m)$ on a subset of density at least $1-2\eta$. Fixing a good pair $y,z$ there shows that $p$ is injective on at least a $1-2\eta$ fraction of $m$, by recovery of $X$. Extend that injection to a permutation and relabel $P$. On a subset of $\Omega$ of density at least $1-4\eta$ we have

$$
P=x+Hy+Kz.
$$

### Why the losses stay bounded

One further signal replacement costs at most $17\delta$. Altogether $4\eta+17\delta=157\delta<1/2$. Each calculation uses only the reference sums, the signals of its own symbols and its own gate signal. We never substitute one gate's approximate answer into the next. Every intermediate operator has its own symbol, recovered directly from the reference sums by §6.

<!-- page -->

## 6.2. A wrong equation loses half the inputs

Use uniform independent $x,y,z$ throughout. By §6.1 each test below predicts the indicated linear form with probability strictly greater than half.

**Addition.** To test $L=H+K$, the gate must be determined by $A_L,Y+Z$. After replacement the decoder gets $x+Ly,y+z$ and has to predict

$$
x+Hy+Kz=(x+Ly)+K(y+z)+(H+K+L)y.
$$

The word $y$ is independent of the two inputs. If the last operator is nonzero its value is uniform on at least two possibilities. No decoder can reach the required probability.

**Composition.** To test $K=HJ$, the decoder gets $X,D_J$. Its prediction must agree with

$$
x+Hy+Kz=x+H(y+Jz)+(K+HJ)z.
$$

Now $z$ is independent of $x,y+Jz$, so $K=HJ$.

**Vanishing.** A final check requires $A_E$ to be determined by $X$. Predicting $x+Ey$ from $x$ succeeds on at most half the inputs unless $E=0$.

All tests therefore hold for the very same operators recovered in §6. This proves the theorem of §5.

### An operational consequence

At a length with no solution, even $2^{Nn}$ message values together cover at most a fraction $1-2^{-15}$ of the inputs. In the other direction a solution gives certain success at that length by the linear construction of *Composition and the entropy cone*. Thus distinguishing eventual perfect success from a uniform positive failure probability is undecidable for that paper's family at the supplied rate.

For its example with $N=5467$ and no positive solution length, partition a batch into common groups of size at most $w$. At any fixed message the group success probabilities multiply, even when the sender uses the entire batch. Each group contributes a factor at most $1-2^{-15}$ beyond the basic counting bound. Exact recovery therefore costs at least $5467-\log_2(1-2^{-15})/w$ bits per instance.

<!-- page -->

<!-- part IV   /   MEMORY AND TIME -->

## 7. What survives a deadline?

A directed cycle of $k\ge2$ readers carries $N$ independent bit requests. A job of type $i$ contributes a bit known to reader $i+1$ and wanted by reader $i$, with indices cyclic. In the elementary tasks of *Composition and the entropy cone*, this is the extra bit needed after subtracting the known diagonal. All other private inputs can be fixed.

Each bit reaches its owner and the sender on its release tick. It must be decoded by the end of a specified tick at or after release. Within each type the jobs can be ordered so releases and deadlines are both nondecreasing. The schedule is public. The sender broadcasts bits causally, with packet lengths prescribed by the schedule. Everyone may retain the public transcript. Readers retain their private histories. Between ticks $t$ and $t+1$ the sender may retain only $M_t$ further bits, with $M_t$ a nonnegative integer. The goal is exact decoding on every input with the fewest broadcast bits.

### A graph of prefixes

For type $i$ make a vertex $(i,j)$ for each prefix length $0\le j\le n_i$. Identify all empty prefixes as $s$ and all complete prefixes as $q$. Use length one forward along each chain and zero backward. Write $r_i(t)$ for the number of type $i$ jobs released by $t$.

For job $(i,j)$ due at $d$, add a zero-length arc from $(i-1,r_{i-1}(d))$ to $(i,j)$. At every cut $t$ join all current prefixes $(i,r_i(t))$ in both directions with length $M_t$.

**Theorem.** The minimum broadcast length is

$$
N-\operatorname{dist}(s,q).
$$

This is a directed shortest path. It covers unequal job counts and changing memory budgets. If a type is absent, $s=q$ and all $N$ bits are necessary. The construction uses at most one broadcast bit per arrival. Thus one bit per tick suffices when there is a single arrival per tick.

<!-- page -->

## 7.1. A memory cut by splicing

Fix any complete public transcript that occurs. At $(i,j)$ put $p_{ij}$ equal to the logarithm of the number of possible values of that prefix over all inputs giving this transcript.

Every full word of a type determines all the others. Knowing it, follow the cycle using each successive reader's decoding rule. Thus all complete prefixes have the same value, the log size of the transcript class. Empty prefixes have value zero. An extra binary coordinate increases a prefix log size by between zero and one. The zero arcs for deadlines also hold. All jobs through $(i,j)$ were due by the deadline of job $j$, so the predecessor's word released by then and the transcript determine the entire requested prefix.

### Why sender memory enters

Take two inputs in this class that agree on the type $i$ prefix released by $t$ and give the same sender state after tick $t$. Splice the past of the first input to the future of the second.

The old public histories agree, as do the sender states, so the spliced input gives the same full transcript. Its entire type $i$ word equals the second input's. Since this word determines everything in the class, their pasts agree too. Exactness on the spliced input is crucial here.

Consequently the number of possible pasts is at most $2^{M_t}$ times the number of possible current prefixes on any one chain. In particular,

$$
p_{j,r_j(t)}\le p_{i,r_i(t)}+M_t
$$

for every pair. These are exactly the remaining graph inequalities. A path adds up its lengths to bound the endpoint difference. Every transcript thus covers at most $2^{\operatorname{dist}(s,q)}$ inputs. Counting all $2^N$ inputs gives the lower bound.

This proof permits arbitrary nonlinear state updates. It also explains why public history can be free in the memory model. Within a transcript class that history is the same for every input.

<!-- page -->

## 7.2. Turning distances into a code

Label each prefix by its shortest distance from $s$. These integers increase by zero or one along a chain. Select each job at which the label increases and give it the new label as its rank. Every rank through $\operatorname{dist}(s,q)$ occurs once in every type.

Send unselected bits directly. In each rank group store the first arriving bit as a reference. For every later arrival in that group send its XOR with the reference. Use a fixed public tie order. The deadline arc guarantees that the predecessor bit of the same rank has arrived by the requested deadline. The reader knows that predecessor bit. Both its difference and the requested bit's difference from the reference are then public, taking the reference's own difference to be zero. This decodes the answer with one saved bit per rank.

### Exactly how much must be stored?

Let $p_i$ denote the current distance label of chain $i$ after tick $t$. Each chain has seen exactly the first $p_i$ selected ranks. The groups already started but unfinished are precisely those with ranks

$$
\min_i p_i < j\le\max_i p_i .
$$

One reference bit per such group fits in $M_t$ by the memory arcs. Its location and retirement time depend only on the schedule. This proves the upper bound, charging for the sender's data retained across ticks.

### A resource curve

For constant memory $M$, the saving has the form

$$
S(M)=\min_P \{a_P+b_P M\},
$$

where $P$ ranges over simple paths from $s$ to $q$. Here $a_P$ counts forward unit arcs and $b_P$ memory arcs. The saving is nondecreasing with diminishing increments at integer budgets. Any shortest path certifies an upper bound, while the distance labels certify attainment. Thus the sender's state can be priced even when many different sets of rank groups would be optimal.

<!-- page -->

## 8. Order can erase all the savings

Suppose one job arrives per tick and each deadline is $L$ ticks after release. Write $M$ for constant memory. For consecutive blocks of types $1,\ldots,k$, the saving is

$$
\min\left\{M,\ \min_i n_i,\
\left(L-\sum_{i=2}^{k-1} n_i\right)_+\right\}.
$$

Indeed, in a solution with $m$ rank groups all are active after the first block. In rank $j$ the type 1 bit arrives by $n_1-m+j$, but the type $k$ bit arrives no earlier than $\sum_{i<k} n_i+j$. The deadline gives the third bound. Conversely use the last $m$ positions of the first block, the first $m$ of the last, and any $m$ in order in each intervening block. All other predecessors arrive early enough.

### One tick of slack

Now set $L=1$ and $M\ge1$, in any order. A rank group must consist of $k$ consecutive arrivals in reverse cyclic order. From its earliest type $i$, the predecessor $i-1$ must come on the very next tick. Repeat until the cycle closes. Conversely every such block works. Thus the saving is the largest number of disjoint such blocks, found by repeatedly taking the first to finish. Exchanging the first block of any maximum packing for this one preserves all later choices.

For $k\ge3$, repeating $1,2,\ldots,k$ never saves a bit at this deadline. Repeating $k,k-1,\ldots,1$ saves one per round. The mixtures and memory are identical.

For independent uniform types the long-run saving per tick is

$$
\frac{k-1}{k^k-1}.
$$

After the first arrival, the indicators of a correct next type are independent Bernoulli trials of probability $1/k$, since this conditional probability is constant given the past. The mean wait for $k-1$ successive successes is $k+\cdots+k^{k-1}$ by restarting at each failure. Including the first arrival gives the reciprocal rate by the law of large numbers on successive waiting times.

<!-- page -->

## 8.1. The boundary of advance knowledge

At slack one, announce types only on arrival. Allow a final tick for flushing. Packet lengths may depend on announced types and the end marker, never on bit values. The sender can still attain the optimum.

Keep a candidate reverse run. Hold its first bit and transmit the later differences as in §7.2. On completion retire the reference. If a run breaks, broadcast the old reference that tick and begin a fresh run with the new arrival. Flush an unfinished run on the final tick. A broken transition cannot lie inside any usable block, so this implements the earliest-finish packing.

Each continuing transition meets the preceding job's deadline by the difference rule. A completed run's last reader knows the reference. At a break or flush every unresolved bit becomes explicit on time. There is at most one public bit per tick and one stored data bit. The public history gives the run length and type.

### Two ticks change the answer

On a four-cycle take $M=1$ and $L=2$. Consider

$$
(1,2,4,3,3)\qquad\text{and}\qquad(1,2,3,1,4).
$$

Each has price four with advance knowledge. Choose positions $1,2,3,4$ in the first stream and $2,3,4,5$ in the second. Type 2 occurs only once, so no transcript can cover more than two inputs.

Suppose an online rule attains both prices. Every full transcript class must contain exactly two inputs. Fix any realized transcript through tick two. It allows at most two data prefixes. Otherwise two would share a sender state. Appending the same suffix to both would give the same complete transcript and same type 4 word, forcing identical prefixes.

In either stream the two members of any full class differ on the unique type 2 bit. Thus both possible prefixes have to occur together. In the first stream they must differ on the sole type 1 bit too. In the second, that first bit is due on tick three, before reader 1 receives any type 4 bit. Its value is fixed by the public transcript. These requirements contradict each other.

<!-- page -->

## 8.2. Advance knowledge can halve the storage bill

Use the same two five-tick schedules, now with $m$ simultaneous bits of the announced type at each tick. Retain slack two. There is no separate bound on packet size. The sender has $M$ data bits of storage between ticks. It knows the two possible schedules, which coincide until the third tick.

Relative to sending $5m$ bits, the maximum savings are

$$
S_{\rm known}=\min(m,M),\qquad
S_{\rm online}=\min(m,\lfloor M/2\rfloor),
$$

where the online saving is guaranteed on both branches.

### Two charges to the same memory

Use fair independent data. Write $U,V$ for the first two words and $P$ for the public transcript through tick two. Together with the sender state, $P$ determines $U,V$ by the common-suffix argument in §8.1. Thus $H(U,V\mid P)\le M$.

On the first branch the full transcript $F$ and $U$ determine all the data. On the second the full transcript $G$ and $V$ do so, and $G$ alone determines $U$ by its deadline. Hence the sum of the two savings is at most

$$
H(U\mid F)+H(V\mid G)
\le H(U\mid P)+H(V\mid U,P)\le M .
$$

Indeed each transcript costs at least its entropy. The law of $U,V,P$ is common to both branches. Each saving is also at most $m$.

### Attainment

With advance knowledge use the four positions specified in §8.1 on $\min(m,M)$ coordinates. One reference per coordinate suffices. The upper bounds $m$ and $M$ still hold on each branch by the same single-branch argument.

Without advance knowledge retain both $U$ and $V$ on $\min(m,\lfloor M/2\rfloor)$ coordinates. At tick three choose the appropriate four positions. Send all differences due so far and any omitted early bit directly. No deadline has passed. Finish as usual, transmitting every unprotected coordinate directly throughout.

<!-- page -->

<!-- part V   /   THE COST OF FINITE OBSERVATIONS -->

## 9. A finite observer cannot follow the curve

The task order of Part I counts distinct labels. The memory of Part IV counts bits that persist between ticks. Here the resource is a third one, the number of individual instances a reader can group together. A single sender still sees every input and can encode across all groups.

Fix the two batches of §4. Allow any common partition into groups of at most $w$ elementary tasks, chosen before the data arrive. A reader can use the global broadcast but only private words in the group containing the requested bit. Write $D_w(t)$ for the resulting limiting excess above $2359+1427t$ per batch.

**Theorem.** For integers $w\ge1$ and $0<t\le1$,

$$
\boxed{D_w(t)\ge\frac{t}{60+96(6w+3)}.}
$$

In particular $D_w(t)/D(t)$ diverges as $t$ decreases to zero for every fixed $w$. To stay within any fixed factor of the optimal **excess** requires

$$
w=\Omega\left(\sqrt{\log(1/t)}\right).
$$

The distinction between total cost and excess matters. The baseline is strictly positive at $t=0$. No divergence of the ratio of total costs follows.

### What a partition can do

At one forced message the maximum consistent count multiplies across groups, since all functions are now separate. For a given partition the translation bound of §3 still applies with that product, using the entire input length in the logarithmic overhead.

There are only finitely many nonempty group vectors $m$ with $|m|\le w$. The maximum saving per unit of scale is exactly

$$
\gamma_w(c)=
\max\left\{\sum_m x_m\log C(m): x_m\ge0,\quad
\sum_m x_m m=c\right\}.
$$

Indeed, any partition supplies feasible frequencies for its scaled counts. Conversely round group counts down and cover leftover instances singly at bounded total cost. Equivalently use compactness of the bounded feasible frequencies for the limiting converse. This finite linear program alone shows piecewise linearity for fixed $w$. We next quantify the error.

<!-- page -->

## 9.1. A discrete information inequality

For any four variables obtained as functions of a uniform choice among $M\le 2^w$ points, the notation of §4.3 satisfies

$$
J\le (6w+3)G .
$$

If $G=0$, take $k$ to infinity in the exponential inequalities. Otherwise some conditional mutual information in $G$ is positive. Condition on a witnessing value of the third variable, with $m$ sampled points. A joint table entry differs from the product of its marginals by at least $1/m^2$, since all probabilities are integer multiples of $1/m$. Its divergence from that product in bits is at least $1/(2m^4)$ by Pinsker's inequality. The conditioning value weighs at least $1/M$. Hence $G\ge 2^{-5w-1}$.

Taking $k=6w+2$ in §4.3, the term $F/(2^k-1)$ is at most $w/(2^k-1)\le G$. Each normalized coefficient of $G_C,G_D$ is at most $k$. This proves the stated bound.

### How this controls a global broadcast

For each group take the uniform law on its largest consistent set. Multiply each entropy profile by the group's optimal frequency in §9 and sum. This gives an almost entropic profile on all the graph edges with the right capacity bounds and total entropy $\gamma_w(c)$. Every dependency remains exact. Its four distinguished variables $V_A,V_B,V_C,V_D$ therefore have profile $v$ within $6D_w(t)$ of $h(t)$ by §4.2.

The discrete inequality holds for $v$ by linearity, even though the joint alphabet of the entire computation may be enormous. Put $d=6D_w(t)$. The entropy coefficients now give

$$
t-10d\le J(v)\le(6w+3)G(v)\le(6w+3)16d.
$$

This proves §9. The restriction comes entirely from the grouping of private inputs. It survives arbitrary nonlinear computation and a common broadcast.

*Notes.* The coefficient is conservative. The growth result is a necessary condition on $w$. Matching constructions with bounded group sizes are open.

<!-- page -->

## 10. Turning a rate into a test of an inequality

A natural question runs in the direction opposite to §4. Given a proposed linear information inequality, can one evaluate it by asking a family of computational questions?

Let $\ell$ be any linear functional of four joint entropies. Normalize monotone profiles by $h(\varnothing)=0$ and $h(ABCD)=1$. Write $P$ for this compact polytope and $L_\ell$ for the sum of absolute coefficients of $\ell$. Let $\delta(h)=b(c(h))-|c(h)|+L(h)$ be the observable excess in §4.2.

**Exact penalty theorem.** The worst violation of $\ell(h)\ge0$, with negative values of the objective allowed, satisfies

$$
\max_{h\in P\cap\mathcal E_4}[-\ell(h)]
=\max_{h\in P}\big[-\ell(h)-12 L_\ell\delta(h)\big].
$$

For a proof, §4.2 recovers an almost entropic $v$ within $6\delta(h)$ of $h$. If its total is positive, divide by the total. This changes each coordinate by at most the absolute difference of the total from one, again at most $6\delta(h)$. If its total is zero, $6\delta(h)\ge1$ and any normalized entropic vector works. Thus one can always find an admissible profile within $12\delta(h)$. Apply the Lipschitz bound for $\ell$. The reverse inequality follows by taking admissible profiles themselves.

### What this gives and what it does not

A strict negative inequality value can be witnessed with a strict margin by a rational test point in the penalized problem, by continuity. Conversely an excess known to within $\epsilon$ contributes at most $12L_\ell\epsilon$ uncertainty to that objective. This translates uniform rate accuracy into accuracy of a worst violation.

The statement is a variational identity. It supplies neither a finite general algorithm for the limiting rates nor a stopping rule for certifying exact validity near zero. It uses one fixed graph whose edge counts change with the test point. Other reductions encode an entropy objective in the graph itself [6].

<!-- page -->

<!-- part VI   /   PHYSICAL COMMUNICATION -->

## 11. How far is it worth moving a bit?

Two readers want each other's data. One knows all the bits of list $A$ and needs $B$, the other knows $B$ and needs $A$. These are the two edge types on a directed two-cycle in §3. Each bit is initially present at one encoder site as well as at its side-information reader. Readers are passive. They cannot send their data back to the encoders.

Any site may post a public bit at price $\lambda>0$, visible to both readers and all other sites. Private transmissions on a finite undirected network cost $c_e\ge0$ per bit crossing edge $e$. Both directions cost the same. Sites can compute arbitrary functions of locally available bits. We use a finite fixed schedule of bit slots with specified senders and recipients. Data-dependent silence, timing and speaker choices carry no free information. There is no deadline yet.

### Transport theorem

Let $a_v,b_v$ count the two sorts of bits at site $v$. Label individual bits $i\in A,j\in B$ and write $d(i,j)$ for the shortest private path cost between their sites, possibly infinite. The exact cost over all protocols is

$$
\boxed{\lambda(|A|+|B|)-
\max_{\text{partial matchings }M}\sum_{(i,j)\in M}(\lambda-d(i,j)).}
$$

For each matched pair move one bit along a cheapest path to the other, then post the XOR. Post each unmatched bit directly. This proves achievability. The converse will cover arbitrary interactive coding.

<!-- figure transport -->

*Figure 2.* With public price five, the outer gap of six is too expensive for the two remaining bits. The first pair costs six in total and the two singletons cost ten. Section 11.1 gives a certificate of optimality.

*Notes.* We measure a resource in specified units. Choosing private costs proportional to length yields a bit-distance model related to [7]. This is a statement about communication under explicit costs, without a conversion to joules.

<!-- page -->

## 11.1. Why no nonlinear protocol improves it

Write $P$ for the number of public bits and $q_e$ for the private bit counts. For every subset $S$ of sites,

$$
P+\sum_{e\in\partial S}q_e
\ \ge\ \sum_{v\in S}a_v+\sum_{v\notin S}b_v .
$$

Fix all data except the $A$ bits inside and the $B$ bits outside. Fix the public transcript and the private messages across the cut. The compatible assignments form a Cartesian product of a set of inside choices and a set of outside choices. Indeed each side can simulate itself using those fixed messages and check its own transmissions. For exact decoding each factor has size at most one. Otherwise one reader with identical side information and public transcript would need to give two different answers. Count the transcripts.

### Integrating the cuts

Choose prices $0\le p_v\le\lambda$ with $|p_u-p_v|\le c_{uv}$ on each edge. Integrate the cut inequality for $S=\{v:p_v>s\}$ over $0\le s\le\lambda$. The result is

$$
\lambda P+\sum_e c_e q_e
\ge \sum_v\big[p_v a_v+(\lambda-p_v)b_v\big].
$$

Maximizing the right side gives the cost of the matching protocol. To see this put $x_v=p_v-\lambda/2$. The variable part maximizes $\sum_v x_v(a_v-b_v)$ subject to $|x_v|\le\lambda/2$ and the edge bounds. It is the potential dual of minimum-cost flow with net supplies $a_v-b_v$ and an extra balancing vertex connected to every site at cost $\lambda/2$ both ways. Fix its potential at zero.

An integral optimal flow exists by integrality of network flow. Decompose it into paths, matching local opposite bits for free. Sending unmatched units through the extra vertex costs $\lambda/2$ apiece. Adding back the constant $\lambda(|A|+|B|)/2$ gives exactly the formula of §11. This also covers unequal list sizes.

*Notes.* In Figure 2 the site positions are $0,1,4,10$, with $A$ at $0,4$ and $B$ at $1,10$. Potentials $5,4,5,0$ give $5+1+5+5=16$.

<!-- page -->

## 11.2. Recovering geometry from behavior

One pair of bits at sites $u,v$ costs

$$
C_\lambda(u,v)=\lambda+\min\{d(u,v),\lambda\}.
$$

Thus the pair experiment measures a truncated metric. At any fixed public price, two labeled networks agree on every task in §11 if and only if they have the same truncated distances. Necessity uses single pairs, and sufficiency uses the matching formula. Varying $\lambda$ recovers every finite shortest-path distance, with zero-distance sites indistinguishable. Internal network topologies realizing the same metric need not be unique.

### An exact distance between machines

Let $d_1,d_2$ be two network metrics on the same sites, each truncated at $\lambda$. For each nonempty pair of lists, charge the absolute difference in optimal costs per input bit. Then

$$
\sup_{A,B}
\frac{|C_1(A,B)-C_2(A,B)|}{|A|+|B|}
=\tfrac12\max_{u,v}|d_1(u,v)-d_2(u,v)|.
$$

Use the same matching on the other network. It has at most half as many pairs as bits. Reverse the comparison and take a pair with largest discrepancy for equality. In particular a uniform error $\epsilon$ in every pair cost induces error at most $\epsilon/2$ per bit in all larger experiments when the estimates are used in the matching rule.

### A connection with optimal transport

For equal masses $|A|=|B|=m$, complete the matching using the truncated distance on every pair. If $\mu,\nu$ are the normalized empirical location measures then

$$
C_\lambda(A,B)=m\lambda+m W_1^{\,d\wedge\lambda}(\mu,\nu).
$$

The equality uses the optimal coupling formulation of the first Wasserstein distance. Finite equal weights permit a permutation optimum by matching integrality. For unequal masses the extra vertex of §11.1 implements a version of transport with deletion and creation costs [8].

> The metric here is determined by operational queries. The assumptions of the experiment decide precisely which geometric distinctions are visible.

<!-- page -->

## 12. When time changes the transport law

Now represent sites at specific times by a finite directed acyclic graph. Private transmissions and storage use directed edges with specified nonnegative prices per bit. Edges may carry arbitrarily many bits, paid individually. Free waiting can be represented by zero-cost edges. A bit is released at its source vertex. All public bits posted in a fixed topological schedule are available to later vertices. Both readers decode by the end.

For opposite bits $i,j$ let $d_{ij}$ be the cheapest sum of directed path costs to a common meeting vertex, infinity if there is none. Write $R(c)$ for the cheapest pairing strategy at private prices $c$ as in §11, using $d_{ij}$. This strategy transports both bits to a meeting point before posting their XOR.

**Theorem.** If a protocol uses $P$ public bits and pays private cost $W$, then

$$
\lambda P+2W\ge R(c),\qquad
R(c/2)\le\mathrm{OPT}(c)\le R(c).
$$

In particular the minimum public bit count is the same with or without coding on the private edges. At that minimum public count, the private cost of the best pairing is at most twice the optimum. The factor two is sharp.

### A dual certificate for pairing

By bipartite matching duality the value $R(c)$ maximizes

$$
\sum_{i\in A}p_i+\sum_{j\in B}(\lambda-p_j),
\qquad 0\le p_i,p_j\le\lambda,\quad p_i-p_j\le d_{ij}.
$$

Indeed the matching gains $\lambda-d_{ij}$ have a fractional vertex-cover dual with nonnegative payments summing to at least each gain. Payments can be capped at $\lambda$. Substitute $\lambda-p_i$ and $p_j$ and subtract from the uncoded price. Bits are indexed separately even if released at the same site.

These potentials concern origins. To obtain a communication lower bound they must be propagated through the time graph.

<!-- page -->

## 12.1. A cut for each price threshold

Let $d(i,v)$ be directed cost to reach $v$ from the origin of bit $i$. At every vertex put

$$
a(v)=\max\{0,\max_{i\in A}(p_i-d(i,v))\},\qquad
b(v)=\min\{\lambda,\min_{j\in B}(p_j+d(j,v))\}.
$$

Since $v$ is a candidate meeting point, $a(v)\le b(v)$. For a fixed threshold $0<s<\lambda$ mark vertices with $s<a(v)$ red and those with $s>b(v)$ blue. These sets are disjoint. Cut every private transmission leaving either marked region for a vertex outside that region.

Fix all input bits except $A$ bits with $p_i>s$ and $B$ bits with $p_j<s$. Their sources are respectively red and blue. Fix all public and cut messages. Each vertex's remaining computation depends on at most one of the two variable input lists. Indeed influence from a red origin cannot leave red on an uncut path, and likewise for blue. This argument follows the topological order even with public feedback. The same Cartesian product argument as in §11.1 gives a lower bound on the number of fixed transcript bits by the number of variable inputs.

### Integrating both frontiers

On an edge $u\to v$, thresholds charging a red exit have length $(a(u)-a(v))_+\le c_{uv}$. Blue exits have length $(b(v)-b(u))_+\le c_{uv}$. Integrating therefore gives $\lambda P+2W$ at least the dual objective of §12. Halving the prices gives the stated sandwich.

For the public minimum send $\lambda$ to infinity. The pairing cost eventually equals $\lambda P_0+W_0$, where $P_0$ is the total bit count less the largest number of pairs that can meet, and $W_0$ is the least cost of routing that many pairs. For any fixed protocol this forces $P\ge P_0$, and if equal, $2W\ge W_0$.

*Notes.* A public schedule is fixed independently of bit values. The proof would have to charge for data encoded into the choice of wire or speaker if such a choice were allowed to convey information.

<!-- page -->

## 12.2. A tight four-bit example

At the first tick a center holds $a_0,b_0$. A directed link to a fork costs one per bit. Two free links run from the fork to distinct leaves. At the last tick the left leaf gets $a_1$ and the right leaf gets $b_1$. The leaves cannot send privately to one another. The two passive readers know $a_0,a_1$ and $b_0,b_1$ respectively and want the other list.

<!-- figure fork -->

*Figure 3.* One bit crosses the paid link. Both leaf encoders use it. Public posts go to both readers. The late inputs exclude a meeting of the two leaf bits.

Two public bits are necessary since each reader lacks two independent inputs. With that budget a pairing protocol must match $a_0$ with $b_1$ and $b_0$ with $a_1$. Sending both center bits over the bottleneck costs two.

Instead send $w=a_0+b_0$ over the paid link and copy it to both leaves. Post $a_1+w$ and $b_1+w$. Each reader knows its own leaf bit, obtains $w$, and then recovers both missing bits. Thus the minimum private bill at two public bits is one by §12.

### Why this belongs with the other results

Public prices, deadlines and physical layout define a set of admissible interactions. In the static undirected case pair tests characterize all costs. In the time graph, the same individual meeting costs can miss collective coding opportunities. For instance replace the paid bottleneck by two separate unit-cost private links, one from the center to each leaf, with no shared fork. Pair costs stay the same. A protocol with only one private bit could use only one branch. The untouched branch prevents exact recovery at public length two, as shown next.

<!-- page -->

## 12.3. Same pair costs, different joint costs

To prove the last claim suppose the right leaf gets no private message. Under the common model, the center and left leaf may exchange any number of private messages among themselves. No private transmission can depend on $b_1$, the late right input, before the public posts.

At public length two every public transcript has exactly four inputs giving it. This follows from the converse at either reader. Given the transcript, either complete list determines both, so a class has at most four elements and every class must attain that bound. Thus all four values of the $B$ list occur at each transcript, including both values of $b_1$.

On the other hand, after fixing the transcript, the compatible values of $b_1$ and those of $(a_0,a_1,b_0)$ form a Cartesian product. Each side can simulate its private actions with the fixed public history and there is no private link carrying information between them. In such a product only one value of $b_1$ is possible, since the reader with $a_0,a_1$ must recover $b_1$. This contradicts the full class size. The same proof applies on the other branch.

Consequently the two disjoint links require two private bits when the public bill is minimal. They achieve this by the crossed pairing. The fork needs only one. Any isolated opposite pair has exactly the same budget tradeoff in the two networks. In either case two public posts always suffice. With one post, an opposite pair at the center costs zero privately, a center and a leaf cost one, and the two late leaves cannot meet. Necessity for the center and leaf follows by the same product argument in the absence of a paid transmission.

> A two-point experiment can recover the meeting distances while missing the resource that matters in a larger experiment, namely the ability to reuse a single intermediate result along two routes.

*Notes.* The discrete costs are chosen to isolate the effect. There are no measured energy, chip area or thermal claims. The time graph is a causal model of information flow with priced links.

<!-- page -->

<!-- part VII   /   IDENTIFICATION AND OPEN PROBLEMS -->

## 13. What can one experiment predict?

Let $\mathcal X$ be a finite set of possible systems. Rows of a matrix $F$ record the prices of permitted tests on those systems. A row $g$ records a new price we wish to predict. In this section only, consider probability laws on the systems and observations of **mean prices**. Draw the system first, run its experiment and average afterward.

How much can two laws disagree on $g$ if every measured mean differs by at most $\epsilon$? Exactly

$$
\begin{aligned}
&\max_{\substack{p,q\in\Delta(\mathcal X)\\\|F(p-q)\|_\infty\le\epsilon}}
g(p-q)\\
&\qquad=\min_{u,a}\left[
2\|g-a\mathbf1-u^\top F\|_\infty+\epsilon\|u\|_1\right].
\end{aligned}
$$

Indeed the possible differences $z=p-q$ are precisely the vectors of sum zero and sum norm at most two. Use the positive and negative parts, then add identical remaining mass. Dualizing the two-sided bounds on $Fz$ costs $\epsilon\|u\|_1$ and the zero-sum constraint introduces $a$. Maximizing the remaining linear form on the radius-two sum ball gives twice its largest absolute coefficient. Finite linear programming duality gives equality.

### Interpretation

At zero error, identification of a new mean price for every law is exactly affine dependence on the old measurements. With noisy observations the coefficients matter. Large cancellations can produce a good exact formula that is expensive to estimate.

In Part I the possible systems can be individual columns, with a law giving their frequencies. Multiset composition adds across columns, which makes this observation model exact. The polynomial approximation of §2.1 is a sharper evaluation for that case. Bernstein's classical theorem [1] implies $E_t\sim\beta/t$ with $\beta$ about $0.28017$. The number of probes and the order of the probes are distinct resources.

*Notes.* Equivalence of two specified machines requires only equality of their observed values. The affine criterion addresses the stronger requirement of prediction for all probability laws on machines.

<!-- page -->

## 13.1. Which geometry does a cost measure?

### A distance between systems

For a class $\mathcal T$ of experiments with positive scales $s(T)$, the quantity

$$
d_{\mathcal T}(A,B)=\sup_{T\in\mathcal T}
\frac{|C_A(T)-C_B(T)|}{s(T)}
$$

is a possibly infinite pseudometric. The triangle inequality follows experiment by experiment. Identifying systems with distance zero gives a metric, allowing infinite distances. Enlarging the class increases the distance or leaves it fixed. Those elementary observations alone tell us very little about how to find a distinguishing experiment.

The preceding results give three different ways to compute or bound that distance.

| Systems | Scale | Operational characterization |
|---|---|---|
| Five-reader blocks | One block and one instance | Uniform approximation controls hidden gaps |
| Interaction graphs | One active bit | Hausdorff distance of valid entropy weights |
| Static networks | One input bit | Half the largest truncated distance discrepancy |

### Where further information enters

Pair tests identify a static communication metric completely under the assumptions of §11. With time-dependent availability, pair tests can still measure meeting costs, but they miss the possibility that two computations use the same link to deliver one useful bit to both. In §12.2 it is precisely this shared use that halves the bill.

In a different direction, observing all asymptotic mixtures leaves finite costs unresolved. Part III turns the missing bit from our previous note into a uniform separation in success probability. Repeating the task always makes the extra cost per instance small, but it need never make the probability of failure small at the exact limiting budget.

### What is genuinely common

In all three settings a claim about unseen behavior requires a theorem connecting the chosen measurements to the allowed compositions. The graph duality, the reconstruction rule and the cut argument supply different such theorems. A common definition of distance does not establish that their underlying models can simulate one another.

<!-- page -->

## 14. Problems that now look tractable

### 1   /   Close the logarithmic gap

For the two fixed batches of §4, determine the order of $D(t)$. The exponential inequalities charge $t/\log(1/t)$. The progression-free construction pays at most a constant times $t/\sqrt{\log(1/t)}$. One route to a better upper bound is a distribution with a smaller deficit after removing the shared bits. A better lower bound requires controlling all admissible distributions. The arithmetic construction need not be optimal.

### 2   /   Identify a timed network

Single-pair experiments fail in §12.3. Is there any fixed number of simultaneous pairs sufficient to predict minimum private cost at the minimum public budget on a restricted class of directed time graphs? Start with trees whose edges point away from a common origin. The first fork already requires two pairs. A positive result should specify which experiments reconstruct the useful sharing of paths.

### 3   /   Turn grouping into persistent memory

The proof of §9 uses a product of consistent sets across groups. A single persistent private bit breaks that product. Find a replacement bound when each reader passes a state of $s$ bits across common group boundaries. Allow the public sender to see the entire batch. The splicing proof in §7.1 suggests conditioning on states at a cut. Charging for all such states independently may exceed the entire excess one is trying to explain.

### 4   /   Make the stability constant sharp

The weight-three proof extracts one operator at a time using a common reference alphabet. Its estimates allow a gap of $2^{-15}$. Determine the largest possible success probability at the limiting budget in the explicit 9,111-reader example. The one-extra-bit code gives at least half under uniform inputs by retaining the better half of its public messages. The converse here leaves a large interval.

### 5   /   Smaller separating examples

How many readers are necessary for a nonalgebraic cost curve on a line of elementary task mixtures? The construction uses 102. A smaller example might follow by merging entropy tests while preserving the two distance bounds of §4.2.

<!-- page -->

## 15. Sources and prior results

[1] Richard S. Varga and Amos J. Carpenter, On the Bernstein Conjecture in Approximation Theory. The opening discussion gives the classical approximation asymptotic used in §13.

[2] Søren Riis, Graph Entropy, Network Coding and Guessing Games. The fixed-message sets in §3 use the guessing-game correspondence.

[3] Terence Chan and Alex Grant, Dualities Between Entropy Functions and Network Codes. Their entropy tests are the starting point of the graph in §4.1. The specific graph and distance comparison are carried forward from our preceding note.

[4] Randall Dougherty, Chris Freiling and Kenneth Zeger, Non-Shannon Information Inequalities in Four Random Variables, Theorem 10. We use the exponential family in the equivalent form displayed in [5].

[5] László Csirmaz, From Ruzsa–Szemerédi graphs to non-semialgebraicity of the entropy region, December 2026 preprint. See Theorem 2 and the distribution and counts in §5. Our line construction uses these counts. The proof here does not take non-semialgebraicity of the entropy region as a premise.

[6] Joshua Nunley, Polynomial-size index graphs for entropy objectives, December 2026 posting. Related objective encoding, cited for comparison. The site marks it primarily AI-generated. No argument here relies on its correctness.

[7] Pulkit Grover, Information-Friction and its implications on minimum energy required for communication. Background on bit-distance costs. Our models do not infer energy directly.

[8] Benedetto Piccoli and Francesco Rossi, On properties of the Generalized Wasserstein distance. Background on transport with mass adjustment.

*Notes.* The sparse realization and the undecidability input used in Part III are given in §§7–11 of the preceding note, included in the archive. No priority claim is intended. The mathematical arguments have not been certified in a proof assistant.

<!-- page -->

## 15.1. Reproducibility and limits

The archive contains the editable text, PDF, typesetting sources, verification programs and input data. Each finite check tests a specific part of a proof.

### Equivalence and geometry

The five-reader checks include 3,136 raw inputs and 80,608 pair conflicts. The split tests include 10,330 column multisets. The adaptive solver reconstructed 490 lists using 4,380 answers perturbed by 0.249 bit per instance. Six finite grids have rational approximation certificates.

The four-reader classification checks all 4,096 labeled patterns and rules out 1,195 normalized pairs at equal linear prices. The endpoint file lists all 870 edge labels and their two counts. The code checks both counts, the feedback expression and the inequality scores at 141 rational mixtures. It enumerates every outcome of five small progression-free examples, including all 15 nonempty entropy projections. These small examples check the support calculation, without estimating the asymptotic curve.

### Stability and scheduling

The sparse scripts check the intended subspace against all 9,111 rows through length ten and verify the larger pair from the preceding paper. The general stability argument applies to arbitrary local functions. The rational checks verify its numerical error budgets.

For streaming, the checks compare the prefix graph with direct enumeration on 60,102 schedules and test 6,678 online runs, 1,000 instances with changing memory, and 3,852 consecutive-block cases. The general storage separation of §8.2 is proved by entropy bounds.

### Physical communication

The matching and potential formulas agree for 320 random metrics and the illustrated example. The time-graph test compares 180 matching optima and checks edge charges on 71,755 feasible price vectors. Among 4,096 Boolean circuits of the specific three-gate shape in §12.2, eight succeed, all equivalent to XOR up to complements. The universal converse comes from cuts and applies to a larger class of protocols.

*Notes.* These calculations check reproducibility. The new results await independent review. Every code path for the mathematical checks uses standard Python. Rebuilding the typeset note has additional dependencies listed in the archive.
