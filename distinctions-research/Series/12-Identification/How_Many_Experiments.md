<!-- part IDENTIFICATION    /    QUERY COMPLEXITY -->

# How many experiments are enough?

**An observer can measure the optimal price of any mixture. How many measurements let the observer predict every future price?** A test that identifies one hidden interaction can be almost useless for finding another. We separate three resources, the order of a test, the number of tests, and the accuracy of each answer.

Let $U$ be a hidden $m$ by $K$ sign table. Each column is one five-reader block from *Finding a distinguishing experiment*, §1. For row probabilities $p$ the answer in bits per instance is

$$
C_U(p)=\frac{5K}2+\frac12\sum_{u\in U}|p\cdot u| .
$$

Order counts names with positive probability. A panel is fixed before any responses. An adaptive strategy can choose the next test from the previous responses. Identification means determining all prices, so column order and reversal are immaterial.

### Two regimes

**Exact recovery.** Put $d=1+\lfloor\log_2 K\rfloor$. At the minimum universal order and fixed $K$, a panel needs $\Theta_K(m^d)$ experiments. Adaptive identification is possible with $K(m-1)$, and $O(K^2m)$ suffice in logarithmically many rounds. Exactly $K$ rounds are necessary and sufficient for deterministic linear cost at fixed width and bounded order. Sections 3.3–3.6 give matching exponents for every intermediate round count. These upper bounds tolerate errors less than $1/4$ bit per instance.

**Uniform approximation.** Divide prices by $K$ and allow arbitrary width. For target error $\delta$, the optimal fixed panel size at perfect precision is $m^{\Theta(1/\delta)}$ in the large-name regime. With adversarial noise a small fixed fraction of $\delta$ the exponent becomes $\Theta(1/\delta^2)$. We give the intervening law and an adaptive lower bound.

*Notes.* The width and noise conventions change at §4. Large-name conditions are stated explicitly. A panel has to work for every system of the specified width. The lower bounds on approximate panels allow the design to depend on width.

<!-- page -->

## 1. Reading sign products through a price

Orient every column to start with a positive sign at name 1, the anchor. For a subset $S$ of the other names put $\chi_S(u)=\prod_{i\in S}u_i$ and $M_S=\sum_{u\in U}\chi_S(u)$. Test $S$ with equal weights, adding the anchor precisely when $|S|$ is odd. An empty set needs no test. Denote the resulting even set by $R$ and its size by $r$.

Expand the one-column price on $R$ in orthogonal sign products. Only even products occur, by reversal symmetry. After evaluating the anchor at one, the full product gives $M_S$. Every other term is indexed by a strict subset of $S$. The magnitude of the full coefficient is

$$
2^{1-r}{r-2\choose r/2-1}/r .
$$

Indeed, the alternating sum of the one-column savings $\min(j,r-j)/r$ over patterns with $j$ negative signs has absolute value twice the binomial coefficient divided by $r$, by Pascal's rule. The constant part vanishes.

### Rounding the top moment

The sum of all even products on $R$ equals $2^{r-1}$ on a constant pattern and zero elsewhere. Thus known lower terms determine $M_S$ modulo $2^{r-1}$. Consecutive candidate prices differ by at least half a bit. An error strictly below $1/4$ leaves a unique choice. This works on any family of subsets closed under deletion, processed in order of increasing size.

Finally moments through degree $d$ determine the entire oriented multiset. If two such lists differ, consider a smallest restriction where their counts differ. On $h$ names the differences must be an integer multiple of full parity since deletion of any one name makes them vanish. Each list contains at least $2^{h-1}$ columns, hence $h\le d$. The full moment on that restriction differs.

<!-- page -->

## 2. The cost of a fixed panel

Assume $m\ge d+1$. Set $t=2\lceil d/2\rceil$. The upper construction from §1 uses at most $t$ names. This order is necessary. On $t$ names take respectively all positive and all negative parity splits up to reversal, using $2^{t-2}\le K$ columns per side. Make every extra name a copy of one of these names, and pad both tables by identical columns. Every smaller test sees a proper restriction after duplicates collapse. The full uniform test sees the parity difference.

**Theorem 1.** For tests of order at most $t$, the minimum fixed panel size $q$ obeys

$$
\frac{\binom md}{\binom td}\le q\le\sum_{i=1}^d\binom{m-1}i .
$$

The lower bound holds at perfect precision with arbitrary proportions. The upper bound holds with the errors of §1. For even $d$ the leading constant agrees as $m$ grows at fixed width.

**Proof.** The upper panel measures all nonanchor moments through degree $d$. For each hidden $d$-set $S$ take all sign patterns there of one parity versus the other, with all outside signs positive. Pad both equally from $2^{d-1}$ to $K$. Any query missing a member of $S$ gives identical prices. The lists are inequivalent since an outside name fixes orientation. One test covers at most $\binom td$ possible sets. This argument also lower bounds the number of tests of order $b\ge t$ upon replacing $t$ by $b$ in the denominator.

### Width eight

For $K=8$ the minimum order is four. At $m=100$ the lower bound is $3,921,225$ measurements, while the sequential upper bound is $792$. The comparison fixes the maximum number of names in a test. The lower argument allows an arbitrary number of instances of those names.

<!-- page -->

## 3. Sequential reconstruction and its running time

Suppose the patterns on the names processed so far form a known support $P$ with known counts. On $P$ greedily retain independent vectors $\chi_S$ in increasing degree and then lexicographic order, using nonanchor variables. The retained family $\mathcal B$ is a basis since products of the indicators $(1\pm u_i)/2$ isolate individual patterns.

It is closed under deletion. If $T\subset S$ was rejected, multiply its expansion in earlier vectors by $\chi_{S\setminus T}$. Any overlap cancels a pair and lowers the degree. Otherwise lexicographic precedence is preserved at equal degree. Thus $S$ would be rejected too. Every retained set therefore has size at most $\lfloor\log_2 |P|\rfloor$.

### A polynomial implementation

Start at the empty set and place single-variable extensions of each accepted set in a priority queue, eliminating duplicates. No accepted set is skipped by closure under deletion. Rejected candidates need no extension. The queue considers at most $1+m|P|$ candidates. Rational elimination is polynomial since all evaluation matrices consist of signs. Computing all coefficients of a test by enumeration takes polynomial time too, since $2^t\le4K$.

For a new variable $x$, measure the moments of $S\cup\{x\}$ for $S\in\mathcal B$. Proper subsets are either known from $P$ or computed earlier. Inverting the basis gives the signed sum of $u_x$ at each old pattern. Adding and subtracting this from the old count, then halving, determines the two new counts. This proves the $K(m-1)$ bound of *What interactions reveal*, §2.2, with polynomial reconstruction time.

For a lower bound there are $\binom{K+2^{m-1}-1}K$ inequivalent multisets. Equal-weight subset queries have at most $3Kt+1$ answers each by integrality of total cost. Taking the logarithm of the count in this base lower bounds deterministic depth. With fixed positive error allowance $\eta$ one can round arbitrary answers to a grid of spacing $2\eta$, giving the same argument with $2+\lceil K/(2\eta)\rceil$ instead.

<!-- page -->

## 3.1. Parallel reconstruction

**Theorem 2.** At most $mK^2$ tests in $1+\lceil\log_2(m-1)\rceil$ rounds suffice at the same order and precision, for $m\ge2$. Computation is polynomial in the explicit table size.

Organize the nonanchor names as leaves of a balanced binary tree. Recover singleton counts simultaneously with the anchor. At an internal node, let $\mathcal B_L,\mathcal B_R$ be the bases on the two known child supports. Query the sets

$$
S\cup T,\quad S\in\mathcal B_L,\quad T\in\mathcal B_R,\quad
|S|+|T|\le d ,
$$

omitting empty and previously answered tests. All these queries depend only on the children. The family is closed under deletion, so §1 applies. It has size at most $K^2$. Internal nodes at one height work simultaneously.

### Why truncation does not lose information

An arbitrary product on one child can be expanded on its basis using degrees no greater than its own. This follows from greedy selection and can be implemented by solving on the retained basis. Thus every requested moment through degree $d$ at the parent is a linear combination of the measured moments. One expands the left and right parts separately and multiplies. This identity holds on the Cartesian product of the child supports, so it holds on the unknown joint support.

Now run the sequential reconstruction of §3 locally, supplying these combinations instead of calling the laboratory. It asks for polynomially many moments, all through degree $d$. This recovers the exact joint list and closes the induction. There are $m-1$ leaves and $m-2$ internal nodes, using at most $(m-1)+(m-2)K^2$ tests.

For fixed $K$ this attains linear query count in logarithmically many rounds. For fixed width, §3.2 improves this to a constant number of rounds.

<!-- page -->

## 3.2. The exact round threshold for linear cost

**Theorem 3.** Fix $K\ge2$ and an order cap $b\ge t$. With both fixed as $m$ grows, the least number of rounds permitting deterministic identification with $O_K(m)$ tests is exactly $K$. The upper bound uses at most $K(m-1)$ tests at order $t$ and tolerates the errors of §1. The lower bound allows perfect precision and arbitrary proportions.

### Recover only a row basis

Write $v_i$ for the sign vector at name $i$. A uniform pair test costs

$$
5K/2+(K+\langle v_i,v_j\rangle)/4.
$$

The dot product changes in steps of two, so rounding is exact. Start with the anchor as first pivot and test it against every other row. For $j$ independent pivots we now know their Gram matrix $G$ and each row's vector $g$ of dot products against them. Its squared distance from their span is

$$
K-g^\top G^{-1}g.
$$

Select any row with positive residual as next pivot. In one round read its dot products with all remaining rows and simultaneously run §3's extension tests for this new pivot against the previously reconstructed pivots. This yields the pivots jointly in one column order and orientation. When every residual vanishes, each row is the combination with coefficients $G^{-1}g$. These relations survive any common signed permutation of columns. All computations are polynomial.

### Charging each test once

With $j\ge1$ previous pivots, the constant and $j-1$ singleton products are independent by the row rank, so all belong to the greedy basis. Their extension tests are the $j$ already measured pairs. At final rank $\rho$ we spend $\rho$ rounds and at most

$$
\sum_{j=0}^{\rho-1}(m-1-j)+\sum_{j=1}^{\rho-1}(K-j)
=\rho(m-1)+(\rho-1)(K-\rho)\le K(m-1)
$$

tests, since $\rho\le\min(m,K)$.

<!-- page -->

## 3.3. What fewer rounds cannot see

Fix $1\le r<K$ rounds and a worst-case budget $T$. Take any integer $h\ge2$ for which $L=2^{h-2}$ satisfies $(r+1)L\le K$. We prove

$$
T=\Omega_{K,b,r}\big(m^{\alpha_r(h)}\big),
\qquad \alpha_r(h)=\frac{1}{1-(1-1/h)/2^{r-1}}.
$$

For $r=1$ the covering argument of §2 suffices. Otherwise start with all rows free. In each of the first $r-1$ rounds make a graph on the $s$ free rows, joining two whenever they occur together in any current test. Keep an independent set free and freeze all other rows. One can keep at least

$$
s^2/(s+2T\binom b2)
$$

rows. Take all vertices preceding their neighbors in a uniform random order. This independent set has expected size $\sum_v 1/(1+\deg v)$. Apply Cauchy–Schwarz using at most $T\binom b2$ edges. In round one ensure at least one row freezes, losing at most a factor two.

### Consistency of the answers

Freeze to all positive in round one. In every later preliminary round freeze to a common row negative on a fresh block of $L$ columns and positive elsewhere. Every still free row must eventually have $L$ negative entries among the unused columns and be positive elsewhere.

Each current test contains at most one still free row. The unused columns are identical on all frozen rows. Thus any choice for that free row gives the same answer by a permutation of the unused columns. Continuing this way respects each earlier restriction. The graph in any round may depend on the preceding answers.

Writing $s_*$ for the final free count and iterating the bound with denominator enlarged to $m+2T\binom b2$ gives

$$
s_*\ge c_r\,m^{2^{r-1}}/(m+2T\binom b2)^{2^{r-1}-1}.
$$

<!-- page -->

## 3.4. The exact exponent at every round count

After the preliminary rounds there are at least $3L$ columns left when $r\ge2$. For any $h$ free rows put all patterns of one parity on $2L=2^{h-1}$ unused columns, versus all patterns of the other parity. Each selected row has exactly $L$ negatives. Put the negatives of every other free row on a separate block of $L$ columns. Fill all remaining free entries positively.

These completions satisfy all past restrictions. Every test missing a selected row has the same answer in both completions by parity cancellation. The two tables are inequivalent since the all-positive frozen row fixes orientation. Hence the last panel must cover every $h$-set of free rows, giving $T\binom bh\ge\binom{s_*}h$. In particular $s_*=O_{K,b}(1+T^{1/h})$. Substituting in §3.3 first rules out $T=O(m)$, then gives the claimed exponent. Taking $h=2$ always works for $r<K$, proving Theorem 3.

### The matching statement

**Theorem 4.** Fix $K\ge2$, $1\le r<K$ and order cap $b\ge t$, all independent of $m$. Let $h$ be the largest integer satisfying $(r+1)2^{h-2}\le K$. The optimal worst-case deterministic test count in $r$ rounds is

$$
\boxed{\Theta_{K,b,r}(m^{\,\alpha_r(h)}),\qquad
\alpha_r(h)=\frac{2^{r-1}h}{1+(2^{r-1}-1)h}.}
$$

The lower bound is §3.3 and the argument above. The upper bound will use only order $t$, with quarter-bit tolerance as before. The constants may be large in $K$.

| Width | One round | Two rounds | Three rounds | Four rounds |
|---|---:|---:|---:|---:|
| 4 | $3$ | $4/3$ | $8/7$ | $1$ |
| 6 | $3$ | $3/2$ | $8/7$ | $16/15$ |
| 8 | $4$ | $3/2$ | $6/5$ | $16/15$ |

*Notes.* Entries are exponents. When $r=1$ we have $h=d$ and recover §2. At $r\ge K$ Theorem 3 gives linear cost. At least $m/b$ tests are needed on the all-positive transcript since an untouched name can change.

<!-- page -->

## 3.5. Learning a partition while reducing the rows

Maintain an active set of names and a list of distinguished rows called pivots, initially just the anchor. Never discard a pivot. The pivots partition the $K$ columns into cells according to their signs. Those cells need not yet be known at the start of a round.

In each of the first $r-1$ rounds perform two batches of tests simultaneously.

**Learn conditional counts.** For every active nonpivot $x$, measure all moments through degree $d$ on the current pivots together with $x$, using the tests of §1. Include the pivot-only tests as well. Section 1 identifies the full restricted table. In particular, within each cell we now know how many signs of $x$ are positive and how many are negative. The number of pivots stays bounded in terms of $K$, so this takes $O_K(m)$ tests in the round.

**Compress the active rows.** In groups of active nonpivots measure every pair within each group. The Gram matrix determines a row basis and exact expansion coefficients for every discarded row. Retain those bases. In addition, within each current cell choose one active nonpivot having at least $q=2^{h-1}$ of each sign there, if one exists. Retain and promote that row even if the basis step would have discarded it. Promote all such choices together after receiving the round's replies.

At most $K$ rows are promoted per round, and in fact every round with a promotion strictly refines the partition. The information needed for a choice comes from the current responses. Its effect on the joint pivot patterns is learned next round. All measured sets were selected before those responses.

### Final round

For every subset of at most $h$ remaining nonpivots, query the moments through degree $d$ on that subset together with all pivots. This recovers each such joint restriction. Even a large number of pivots costs no extra order, since only moments through degree $d$ are queried. It increases the constant in the number of tests.

<!-- page -->

## 3.6. Why the last panel suffices

Suppose two remaining lists agree on the final restrictions and differ in some final pivot cell. Choose a smallest set of nonpivots on which counts in that cell differ. Its size $l$ exceeds $h$. The difference is an integer multiple of parity by minimality. The cell therefore contains at least $2^{l-1}\ge2q$ columns, and each selected row has at least $2^{l-2}\ge q$ entries of each sign within it.

Trace that cell back through the preliminary rounds in the actual table. Any one selected row was an active nonpivot throughout. In each ancestor cell it witnessed a split with at least $q$ entries on each side. Thus the rule promoted some row splitting that ancestor in this way. Regardless of which child leads to the final cell, at least $q$ columns were left behind. Counting the disjoint losses gives

$$
K\ge (r-1)q+2q=(r+1)2^{h-1},
$$

contrary to maximality of $h$. The final restricted data uniquely determine the surviving table. For fixed $K$, enumerate the possible ordered $K$-column rows one name at a time, retaining only extensions consistent with the final restrictions on that prefix and the recorded preliminary conditional counts. The same parity argument gives uniqueness up to column permutation at every prefix. Expand discarded rows in reverse order.

### Balancing the work

Put $\alpha=\alpha_r(h)$. With $s$ active names, take groups of size up to $\lceil m^\alpha/s\rceil$, filling all but the last. This costs $O(m^\alpha)$ and leaves $O_K(1+s^2/m^\alpha)$ names including promotions. After $r-1$ rounds the count is $O_{K,r}(m^{2^{r-1}-(2^{r-1}-1)\alpha})=O_{K,r}(m^{\alpha/h})$. The final panel costs $O_{K,r}(m^\alpha)$. This proves Theorem 4.

<!-- page -->


## 4. One panel for every future mixture

From here on let $c_U=C_U/K$. Define $Q(m,\delta,\eta)$ as the supremum over $K$ of the fewest fixed queries needed at known $K$ to return a function within $\delta$ of $c_U$ everywhere, for every table and errors of absolute value at most $\eta$. Tests may have arbitrary real proportions. Computation after the tests is unrestricted.

**Theorem 5.** Use natural logs. For sufficiently small $\delta>0$ and $0\le\eta\le c\delta$ with a sufficiently small absolute $c$, put

$$
D=\frac1\delta+\frac1{\delta^2(1+\log(\delta/\eta))},
$$

taking the second term as zero at $\eta=0$. For absolute constants in the exponents,

$$
\boxed{Q(m,\delta,\eta)=m^{\Theta(D)}.}
$$

At zero noise we require $m\ge\delta^{-C}$. For positive noise $m\ge\eta^{-C}$ suffices. Here $C$ is an absolute constant. The upper bound holds for all $m\ge2$. In particular the theorem does not assert a uniform lower bound when the number of available names is small compared with the resolution.

### How many powers of the number of names?

| Noise in bits per block | Exponent up to constant factors |
|---|---:|
| $0$ or $\exp(-1/\delta)$ | $\delta^{-1}$ |
| $\exp(-1/\sqrt\delta)$ | $\delta^{-3/2}$ |
| $\delta^2$ | $\delta^{-2}/\log(1/\delta)$ |
| $c\delta$ | $\delta^{-2}$ |

Two proofs are required. With noise we hide a difficult problem among names receiving too little weight. With perfect precision even an arbitrarily small weight may matter. A dimension argument then rules out small panels.

<!-- page -->

## 4.1. From resolution to order

We use the precision theorem of *The price of precision*, §§2–5. For two finite tables of equal shape with prices within $\epsilon$ on all tests of order at most $n$, the largest possible discrepancy on any test, taking the supremum over shapes, satisfies

$$
R_n(\epsilon)\asymp\max\left\{\epsilon,\frac1n,
\frac1{\sqrt{n(1+\log^+(1/(\epsilon\sqrt n)))}}\right\}.
$$

Here $n\ge2$, $0<\epsilon\le1/2$, and $\log^+ x=\max(0,\log x)$. At zero it is the best uniform polynomial approximation error for $|x|$ on $[-1,1]$, of order $1/n$. The upper proof only requires tests on at most $2n$ instances, including repetitions. These are imported estimates. The accompanying source archive includes the earlier proof.

### Inverting the estimate

Take $n=\lceil AD\rceil$ for a large constant $A$. Equivalently one can use the constructive bound $C_1/l+C_1\epsilon\exp(C_1 l^2/n)$ from that proof for odd $l\le n/32$. Choose $l$ just above $4C_1/\delta$, increase $A$ until $C_1 l^2/n\le (1+\log(\delta/\eta))/2$ for positive noise, then decrease $c$ so the second term with $\epsilon=2\eta$ is at most $\delta/2$. Query all words up to length $2n$. Any consistent table answers all future questions within $\delta$. This proves the upper bound.

Conversely, for a small fixed $a>0$ and $n=\lfloor aD\rfloor$ the lower estimate gives $R_n(\eta)>6\delta$. Indeed if the first term of $D$ dominates, use $1/n$. Otherwise, writing $L=1+\log(\delta/\eta)$, we have $a/(2\delta^2 L)\le n\le 2a/(\delta^2 L)$. The logarithmic factor is at most $L+\tfrac12\log(2L/a)$. The product with $n$ is $O(a(1+|\log a|)/\delta^2)$.

<!-- page -->

## 4.2. The noisy lower bound

Take $\eta>0$ and two lists realizing a gap above $6\delta$ with discrepancy at most $\eta$ on every order-$n$ test as above. Sample $h=\lceil\delta^{-2}\rceil$ names with replacement from the witnessing mixture. Expected change in each normalized price is at most $1/(2\sqrt h)$ by the variance of a sign mean. Some sample therefore keeps a gap above $4\delta$. Restrict both lists to those $h$ positions, allowing repeated names. All small tests still agree to within $\eta$.

Hide the $h$ positions on a uniformly chosen $h$-set $S$ of $m$ names. Every outside name duplicates a single fixed position of the restricted lists. The large gap remains. Consider any proposed test and its $B=\lceil4h/\eta\rceil$ heaviest names. If fewer than $n$ of them meet $S$, move all mass on the remaining hidden positions to the fixed duplicate.

### What can a test see?

The moved mass is at most $h/B$ since every omitted weight is at most $1/B$. Each normalized price changes by at most that mass. The resulting test involves at most $n$ distinct original positions including the duplicate. Hence the two true answers differ by at most $\eta+2h/B\le 2\eta$. A common reply is possible.

The probability that at least $n$ heavy names meet $S$ is at most

$$
{B\choose n}\frac{(h)_n}{(m)_n}
\le\left(\frac{Bh}{m}\right)^n ,
$$

where parentheses denote falling factorials. If fewer than $(m/(Bh))^n$ tests are planned, some placement admits common replies everywhere. No predictor can be within $\delta$ of both tables on the hidden test. As $Bh$ is polynomial in $1/\eta$, this proves the asserted exponent for sufficiently large $m$.

*Notes.* This proof needs one difficult pair at one width. The width is fixed before the panel is chosen. It does not restrict the number of instances or the numerical precision used to specify weights.

<!-- page -->

## 4.3. Exact prices and finite tables

We adapt Sherstov's pattern matrix method [1]. Two issues arise here. A table represents a rational distribution with denominator $K$, and a single exact real price can encode multiple rational sums. We address both first.

Suppose $q$ probes suffice for every $K$. Take widths $K=j!$. For each query $p$, record the signs $\sigma(u)$ of $p\cdot u$ on the entire sign cube, with ties decided positively. There are finitely many records, so on an infinite subsequence all $q$ records are fixed, even if the query weights vary.

Let $V$ be the span of the constant and the $mq$ functions $\sigma(u)u_i$ from these records. A difference of probability measures annihilating $V$ gives identical panel responses at every width on this subsequence. For every target $p'$,

$$
\operatorname{dist}_\infty(f_{p'},V)\le 2\delta,
\qquad f_{p'}(u)=|p'\cdot u|.
$$

Indeed if the distance were larger, finite linear programming duality would give a signed measure of sum norm one annihilating $V$ with pairing above $2\delta$. It can be chosen rational since the constraints and their vertices are rational. The positive and negative parts have mass $1/2$. Doubling each gives rational column laws whose normalized price gap exceeds $2\delta$. Their denominators divide every sufficiently large factorial. This contradicts simultaneous prediction.

### The matrix we must approximate

Use $2bM\le m$ names in $b$ blocks of $M$ pairs. Restrict columns to opposite signs in each pair, encoded by independent signs $x_{ij}$. Any unused names have fixed signs. A target chooses uniformly one name per block, specified by indices $s\in[M]^b$ and signs $v\in\{\pm1\}^b$. Its value is

$$
F(s,v,x)=f(v_1x_{1s_1},\ldots,v_bx_{bs_b}),\qquad
f(y)=\left|\sum y_i\right|/b.
$$

Thus $F$ has an entrywise $2\delta$ approximation of rank at most $1+mq$.

<!-- page -->

## 4.4. A rank bound with sign choices

Choose $r=\lfloor a/\delta\rfloor$ for a small absolute $a$. By the Bernstein estimate and duality, there are two laws on $[-1,1]$ matching through degree $r$ whose expectations of absolute value differ by more than $12\delta$. For a finite version use a fine grid and the linear program of §4.3 with polynomials as the subspace. Grid errors approach the continuous error by compactness of coefficients, bounded by evaluation at $r+1$ fixed grid points.

Under either law sample a bias and then $b=\lceil\delta^{-2}\rceil$ independent signs of that conditional mean. The resulting expectations of $f$ differ by more than $10\delta$ by variance. Let $\psi$ be half the signed density difference against uniform signs, oriented positively. Then $\mathbb E|\psi|\le1$, $\mathbb E f\psi>5\delta$, and $\widehat\psi(S)=0$ for $|S|\le r$ by matching moments.

### The role of the paired names

Replace $f$ in $F$ by $\psi$ to get $Z$. Use uniform probability measures on rows and columns. As an operator from column to row functions, $Z$ has norm at most $M^{-(r+1)/2}$. To see this, expand in sign products indexed by $S$, and group terms by $j=s|_S$. Each has column function $\prod_{i\in S}x_{ij_i}$ and row function

$$
\widehat\psi(S)\,\chi_S(v)\,\mathbf1_{\{s|_S=j\}}.
$$

Column functions are orthonormal. Row functions are orthogonal by the signs $v$ or disjoint supports. Their norms are at most $M^{-|S|/2}$ since $|\widehat\psi(S)|\le1$. This proves the norm bound.

An approximant $B$ as in §4.3 has $\langle B,Z\rangle>3\delta$ and mean square at most four. Expanding $B$ into singular vectors and applying Cauchy–Schwarz gives $3\delta<2\sqrt{1+mq}\,M^{-(r+1)/2}$. With $M=\lfloor m/(2b)\rfloor$ and $m\ge\delta^{-C}$ this implies $q\ge m^{\Omega(1/\delta)}$.

<!-- page -->

## 5. A lower bound against adaptive observers

Let $r\ge2$ be even and $r\le m$. Compare the uniform column law with uniform signs conditioned on positive parity on a hidden $r$-set $S$. Their normalized prices differ by $\widehat f_p(S)/2$, where $f_p(u)=|p\cdot u|$. For the uniform test on $S$ the magnitude is

$$
a_r=\frac{\binom{r-2}{r/2-1}}{r\,2^{r-1}}
=\Theta(r^{-3/2}).
$$

For every test, even with unrestricted proportions, Parseval gives $\sum_S\widehat f_p(S)^2\le1$. Therefore only $1/\eta^2$ or fewer hidden sets can have price change greater than $\eta/2$.

**Theorem 6.** For $0<\eta\le a_r/8$, uniform prediction within $a_r/4$ under noise $\eta$ requires at least $\eta^2\binom mr/3$ tests even with adaptation, randomization and success probability $2/3$. Some common width $K=O(\eta^{-2}\log(2m))$ suffices for the lower bound.

**Proof.** Use §5.1 to replace each law by a table with all errors at most $\eta/4$. Answer the null run with the ideal uniform law. On each alternative give that same answer whenever the ideal change is at most $\eta/2$, and otherwise the actual price. All responses are legal. The two actual tables remain separated by more than $a_r/2$ somewhere.

Couple the runs by identical randomness. With probability at least $1/3$ both predictions are correct, hence their transcripts differ. On the null path a query must have exceeded the ideal threshold for that $S$. Sum these probabilities over $S$ and use the Parseval bound.

Taking $r$ of order $\delta^{-2/3}$ and $\eta$ a sufficiently small fixed fraction of $\delta$ gives a lower bound $m^{\Omega(\delta^{-2/3})}$ for $m\ge\delta^{-C}$. This exponent is smaller than the fixed-panel exponent. The proof does not establish a separation at this accuracy.

<!-- page -->

## 5.1. Why few columns suffice

For any law on columns let $U_i$ be $K$ independent draws and $e_i$ independent random signs. Introducing an independent second sample for the mean, interchanging paired draws at random, and applying the triangle inequality gives

$$
\mathbb E\sup_p\left|\frac1K\sum_i f_p(U_i)-\mathbb E f_p(U)\right|
\le\frac2K\mathbb E\sup_p\left|\sum_i e_i f_p(U_i)\right|.
$$

Bound the right supremum by the sum of the positive and negative suprema with zero adjoined. Each has the same expectation. In one coordinate, with other terms fixed at $b_p$ and $t_p=p\cdot U_i$, the expected supremum over that sign equals

$$
\tfrac12\sup_{p,q}(b_p+b_q+|t_p|-|t_q|).
$$

This can only increase when the last two terms become $|t_p-t_q|$. By symmetry in $p,q$ the absolute value may then be removed. This replaces one absolute-value feature by its linear argument. Iterating leaves at most the expected maximum over $m$ absolute signed sums, bounded by $\sqrt{2K\log(2m)}$ by the exponential moment bound $(\cosh t)^K\le e^{Kt^2/2}$.

The normalized price has the additional factor $1/2$. Taking $K\ge128\log(2m)/\eta^2$ suffices by averaging. The table can be chosen separately for each law since only the width must agree.

### Two different lower-bound mechanisms

The fixed-panel proof used a common low-dimensional space. Adaptive probes need only work on the remaining candidates. The last proof instead uses a common transcript around a single reference distribution, as in statistical query lower bounds [2]. Finding the sharp adaptive exponent at constant relative precision remains open.

*Notes.* [1] Sherstov, The Pattern Matrix Method. [2] Feldman, A General Characterization of the Statistical Query Complexity. All uses of the earlier precision theorem are confined to §4 and its subsections.
