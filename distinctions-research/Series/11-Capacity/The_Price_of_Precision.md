<!-- part APPROXIMATION THEORY    /    MEASUREMENT -->

# The price of precision

**How accurately must we measure small workloads to predict the cost of a larger one?** In a family of binary broadcast tasks, obtaining the full benefit of large experiments requires exponentially fine measurements.

A system is a finite list of named binary strings, each with the same number of columns. Section 1 implements this system with a communication problem. A test assigns nonnegative weights summing to one to the names. The order is the number receiving positive weight. We observe the minimum cost per column per instance.

Suppose two systems of the same shape give prices within $\epsilon$ on every test of order at most $n$. Let $R_n(\epsilon)$ be the supremum discrepancy on an unrestricted test, over all finite sizes. Measurement errors bounded by $\eta$ can hide discrepancies up to $\epsilon=2\eta$.

### The precision theorem

For $n\ge2$ and $0<\epsilon\le 1/2$, put $L=1+\max\{0,\log(1/(\epsilon\sqrt n))\}$. Logs in this note are natural. With absolute comparison constants,

$$
\boxed{R_n(\epsilon)\asymp
\max\left\{\epsilon,\ \frac1n,\ \frac1{\sqrt{nL}}\right\}.}
$$

At zero error the exact answer is the best degree-$n$ uniform approximation error to $|x|$ on $[-1,1]$. The issue here is how errors grow when we implement an approximation using actual prices.

| Allowed discrepancy | Hidden disagreement, up to constants |
|---|---|
| $n^{-1/3}$ | $n^{-1/3}$ |
| $n^{-1}$ | $1/\sqrt{n\log n}$ |
| $\exp(-\sqrt n)$ | $n^{-3/4}$ |
| $\exp(-n)$ | $1/n$ |

*Notes.* No limit on the number of tests is imposed. This theorem concerns precision normalized by system width. An absolute error guarantee independent of width poses a different question.

<!-- page -->

## 1. The price being measured

Five readers own one binary input each, named $a,b,c,z,d$. Each knows its own inputs across all instances in the workload. A sender sees everything. Let $s=b+c+z$ with binary addition. The respective answers in an instance of type zero or one are

$$
(a+b,c,b,z,d+s),\qquad(a+b+z,c,b,z,d+s).
$$

Every answer must be exact. With $p,q$ copies, the fewest public bits are $3(p+q)-\min(p,q)$. Send every $s$, the $b$ bits of type zero and the $c$ bits of type one. Pair the remaining two lists as far as possible, sending one sum per pair and each leftover bit. Readers two and three know opposite sides of a pair. For reader one, $b+z=s+c$.

Conversely fix the message. Specify all $a,d$ and the shorter remaining list. The answers of readers one and five determine the first three transmitted lists. Now either $b$ or $c$ is entirely known, giving the other by its owner's decoder, then $z$ follows. Counting assignments gives the lower bound, even for nonlinear codes.

### Parallel columns

Use a disjoint five-reader block for each column of a binary list. A task name selects a row, giving one type per block. The fixed-message counts multiply and the separate codes concatenate. Let $U$ be a uniformly chosen column with entries in $\{1,-1\}$ encoding zero and one. The normalized price at row proportions $p$ is

$$
C(p)=\frac52+\frac12\mathbb E|p\cdot U|.
$$

Rational weights describe finite workloads. Continuity allows all real proportions. This is the family in §1 of *What interactions reveal*.

A single column cannot have fractional multiplicity. Since the theorem ranges over all list sizes, we may approximate a distribution on finitely many columns by its rational frequencies. When a positive discrepancy constraint is tight we first dilute the difference by giving both systems a small common component.

<!-- page -->

## 2. An exact reduction to one variable

Let $\mu,\nu$ be probability laws on $[-1,1]$ and $\sigma=(\mu-\nu)/2$. For a nonnegative weight vector $w$ of length $n$ summing to one, let

$$
g_w(x)=\mathbb E\left|\sum_i w_i Z_i\right|,
$$

where the $Z_i$ are independent signs of mean $x$. Zero weights are allowed. Then

$$
R_n(\epsilon)=
\sup\left\{\int |x|\,d\sigma:
\left|\int g_w\,d\sigma\right|\le\epsilon\ \text{for every }w\right\}.
$$

Fix the large test $p$. Draw $n$ names independently with probabilities $p$ and assign them the weights $w$, adding weights on repetitions. This is always an allowed small test. Given the column $U$, the sampled signs are independent with mean $p\cdot U$. Average over the draws. The laws of $p\cdot U$ in the two systems satisfy the constraints.

Conversely draw $x$ from each system's law, then generate a column of $m$ independent signs of that mean. Any test on distinct rows has exactly the prescribed expectation. On the equal-weight test on all $m$ names the discrepancy tends to the objective, since the mean absolute sampling error is at most $1/\sqrt m$. For $\epsilon>0$ use §1 to pass to actual lists, uniformly over the tests because the payoffs are bounded.

### Exact observations

All $g_w$ are even polynomials of degree at most $n$. Equal-weight tests on each even number $r\le n$ have nonzero leading coefficient. Indeed the alternating binomial sum for $|\sum Z_i|$ has magnitude $4\binom{r-2}{r/2-1}$ by Pascal's rule. Together with constants these span the even polynomials. Duality between uniform approximation and signed measures of mass zero and total variation at most one gives the exact claim on page one.

*Notes.* At zero error use nested finite rational grids in the dual moment problem. Rational optimizers give rational column laws exactly. Grid errors approach the continuous one by bounding coefficients at a fixed set of distinct grid points and taking a convergent subsequence as the grids become dense.

<!-- page -->

## 3. What small experiments cannot resolve

The lower bound $\epsilon$ follows by mixing a common component into a pair of lists with prices differing by $1/2$ on two names. The bound of order $1/n$ follows from the exact case and Bernstein's theorem on approximation of $|x|$ [1]. We prove the remaining term.

Write $p=(1+x)/2$. The Bernstein coefficients $b_j$ of $g_w$ in degree $n$ are its conditional averages given exactly $j$ positive signs,

$$
g_w(x)=\sum_{j=0}^n b_j\binom nj p^j(1-p)^{n-j}.
$$

They are convex as a sequence. Indeed the set function $|2\sum_{i\in S}w_i-1|$ has increasing increments under inclusion, since the weights are nonnegative. Averaging its two-element differences over a uniform set of size $j$ and two distinct unused indices gives $b_{j+2}-2b_{j+1}+b_j\ge0$. Adding one random index changes the value by at most twice its weight, so $|b_{j+1}-b_j|\le2/n$ and the sum of second differences is at most $4/n$.

### A uniform bound on complex disks

For complex $|x|\le1/2$, differentiating twice gives

$$
|g_w''(x)|\le C\sqrt n\,\exp(Cn|x|^2).
$$

Indeed the second derivative is $n(n-1)/4$ times the degree-$(n-2)$ Bernstein sum with the second differences as coefficients. Each basis term is bounded by $(|p|+|1-p|)^{n-2}$ times a binomial probability with parameter $|p|/(|p|+|1-p|)$ bounded away from zero and one. The probability is at most $C/\sqrt n$ by Stirling's bounds. The prefactor is at most $\exp(Cn|x|^2)$ by Cauchy–Schwarz.

The curvature bound, uniform even for probes with a dominant weight, is why the noise scale involves $\epsilon\sqrt n$. A bound on the size of the polynomial alone would lose this factor.

<!-- page -->

## 3.1. Two nearly indistinguishable laws

For an integer $2\le r\le n$ choose $h=c\sqrt{r/n}$ with $c$ a sufficiently small absolute constant. On the disk of radius $2h$ the bound of §3 and evenness give

$$
|g_w(x)-g_w(0)|\le C h^2\sqrt n\,e^{4Cnh^2}.
$$

Cauchy's coefficient bound and the geometric series imply that the Taylor polynomial through degree $r$ approximates every such $g_w$ on $[-h,h]$ with error at most

$$
C h^2\sqrt n\,e^{4Cnh^2}2^{-r}
\le C_1 n^{-1/2}e^{-c_1r}.
$$

Take a signed measure from the degree-$r$ uniform approximation dual for $|x|$ on this smaller interval. It annihilates that Taylor polynomial for every $w$. It has total variation at most one and total mass zero, so is half a difference of probabilities. The hidden discrepancy is at least $c_2 h/r$ by scaling Bernstein's theorem. The observed discrepancy is at most the preceding error.

If $\epsilon\sqrt n\le1$, choose $r$ to be a sufficiently large constant times $L$, rounded up. When this exceeds $n$, the zero-noise lower bound suffices up to a constant. When $\epsilon\sqrt n>1$ the bound $\epsilon$ already suffices. This proves the lower half of the theorem.

### A first upper bound

Equal weights on $n$ sampled names estimate $|x|$ with bias at most $1/\sqrt n$. This gives $R_n(\epsilon)\le\epsilon+1/\sqrt n$. It is sharp up to constants when $\epsilon$ is at least the sampling scale. To improve it we will use signed linear combinations of deliberately unequal tests.

*Notes.* There is a related problem in statistics, estimating a population of coin biases from repeated tosses [2]. Here the observations are bounded-error prices, so a polynomial estimator must be synthesized from the allowed absolute-value tests.

<!-- page -->

## 4. Realizing controlled polynomial estimates

Take $n$ even. At the end an odd budget may use $n-1$ instead. Work in degree-$n$ Bernstein coefficients on the grid $y_j=2j/n-1$, and put $u=|y_j|$. Use a test assigning each draw weight $1/n$, adding $a$ to the first and dividing all weights by $1+a$. Its coefficient at $j$ is

$$
\frac{(1+u)|u+a|+(1-u)|u-a|}{2(1+a)}
=u+\frac{(1-u)(a-u)_+}{1+a}.
$$

Indeed the first sign agrees with the majority with probability $(1+u)/2$. Thus a test with one heavier draw implements a simple piecewise polynomial in the coefficient index.

### A family of useful coefficient lists

We can realize the list $\max(u,a)$ for any grid knot $0\le a<1$ by signed combinations of these tests with sum of absolute coefficients at most $C/(1-a)$. Subtract the equal-weight list $u$. On the nonnegative grid we must realize

$$
f(u)=\frac{(a-u)_+}{1-u}
$$

by tents $(v-u)_+$, defining $f(1)=0$. The linear interpolant has slope zero after $a$. Its successive slope jumps are exactly the required tent coefficients. Up to $a$ the derivative is $-(1-a)/(1-u)^2$ and then jumps to zero. The sum of absolute slope jumps is at most $2/(1-a)$ since the interval slopes average that derivative. Each tent requires the difference of two tests multiplied by $1+v$. This proves the bound.

If an even polynomial $P$ has $P(1)=P'(1)=1$, interpolate its Bernstein coefficients in $u$. The last segment is $u$ by the endpoint derivative identity. The list is $u$ plus a sum of $(a-u)_+$ with weights equal to the interior slope jumps. We next build $P$ for which these jumps remain affordable even after division by $1-a$.

<!-- page -->

## 4.1. Concentrating the curvature

Let $d$ be odd, $1\le d\le n/32$. Take the Chebyshev polynomial $T_d$ defined by $T_d(\cos v)=\cos(dv)$. Set

$$
P''(x)=(1-x^2)Q(x),\qquad
Q(x)=c_d\left(\frac{T_d(x)}{x}\right)^4.
$$

Choose $c_d$ so that $\int_0^1 P''=1$. Set $P'(0)=0$ and $P(1)=1$. Then $P$ is even of degree at most $4d$ and $P'(1)=1$. Since $|T_d(x)|=|\sin(d\arcsin x)|$ on the interval, the quotient is bounded by $\min(d,1/|x|)$ and has magnitude at least $d/2$ for $|x|\le1/(4d)$. Integration gives

$$
c_d\asymp d^{-3},\qquad
\|P-|x|\|_\infty\le\int_0^1 xP''(x)\,dx\le C/d .
$$

### A localized coefficient estimate

Put $m=n-4$ and denote the degree-$m$ Bernstein coefficients of $Q$ by $q_j$. We claim

$$
|q_j|\le
\frac{Cd\,e^{Cd^2/m}}{(1+d|2j/m-1|)^4}.
$$

The endpoints follow directly. For $0<j<m$, $q_j\binom mj$ is the coefficient of $z^j$ in

$$
(1+z)^m Q\left(\frac{z-1}{z+1}\right).
$$

Extract it by integration on $z=\rho e^{i\theta}$ where $\rho=j/(m-j)$. With $p=j/m$, put $v=2\sqrt{p(1-p)}|\sin(\theta/2)|$ and $b=\operatorname{arctanh}v$. Then $|1+z|/(1+\rho)=\sqrt{1-v^2}=1/\cosh b$.

*Notes.* The factor $1-x^2$ will pay for the amplification at the endpoints in §4. Only estimates near the middle of the grid need to retain the full size of the curvature.

<!-- page -->

## 4.2. The cost of cancellation

Write $\xi=(z-1)/(z+1)$. We have $|\xi|\ge|2p-1|$ and $|\xi-1|+|\xi+1|=2\cosh b$, so $\xi=\cos(\phi+ib)$ for some real $\phi$, up to conjugation. Thus $|T_d(\xi)|\le e^{db}$ and $|T_d(\xi)/\xi|\le d e^{db}$ by the finite geometric sum for $\sin(dv)/\sin v$ with complex argument. The single possible pole of the substitution has measure zero.

After extracting the claimed spatial factor, the angular integrand is bounded by a constant times

$$
\frac{e^{4db}}{\cosh^m b}
\le e^{Cd^2/m}\exp(-m v^2/4).
$$

For this inequality maximize $4db-(m/2)\log\cosh b$ at $\tanh b=8d/m$. The remaining half power gives the Gaussian bound. Its angular average is $O((mp(1-p))^{-1/2})$ since $|\sin(\theta/2)|\ge|\theta|/\pi$ on the integration arc. This cancels the factor $(1+\rho)^m/(\rho^j\binom mj)$ from coefficient extraction by Stirling's bounds, proving §4.1.

### The slope jumps

The sum of $|q_j|$ is therefore at most $C n e^{Cd^2/n}$ by comparison with an integral. If $b_j$ are the degree-$n$ coefficients of $P$, the slope jump at $y_j$ is

$$
\frac n2(b_{j+1}-2b_j+b_{j-1})
=\frac{2}{n-1}
\frac{4(j-1)(n-1-j)}{(n-2)(n-3)}q_{j-2}.
$$

This follows by differentiating twice and multiplying the basis for $Q$ by $4p(1-p)$, now $p=(1+x)/2$. Out-of-range terms are zero. The fraction is at most $C(1-|y_j|)$. By §4 we can implement $P$ at total absolute coefficient cost at most $Ce^{Cd^2/n}$.

<!-- page -->

## 5. The experimental tradeoff

All proposed tests in §4 use at most $n$ draws. Returning to §2 gives

$$
R_n(\epsilon)\le C/d+C\epsilon e^{Cd^2/n}.
$$

If $\epsilon\sqrt n\ge1$, use §3.1. Otherwise take an odd $d$ comparable to $c\min(n,\sqrt{nL})$ for sufficiently small fixed $c$. Finitely many small orders can be absorbed in the constants. Then $Cd^2/n\le L/2$ and $\epsilon e^{L/2}\le C/\sqrt{nL}$. This proves the precision theorem.

### How much does a limited set of proportions cost?

The upper proof only needs a finite set of proportions before sampling names. The parameter $a$ ranges over nonnegative grid points below one. Each such test can be implemented by a workload of fewer than $2n$ instances since $na$ is integral. Repeated draws of one name simply add their multiplicities. For odd $n$ take the preceding even order. The lower proof permits arbitrary proportions, so this restriction retains the optimal order of accuracy.

There is also a finite simulation of the averaging step. For one specified target mixture and fixed systems, sampling $M$ independent workloads per test replaces each exact average with error at most $\tau$ simultaneously with probability $1-\alpha$ if $M\ge \log(4n/\alpha)/(2\tau^2)$ by Hoeffding's inequality and a union bound. Prices lie in an interval of length at most one. In a signed combination, both measurement and sampling error are multiplied by at most its absolute coefficient sum.

### Further questions

Is the leading constant in the intermediate regime determined by an extremal entire function, as in exact approximation? Which noise levels allow near-optimal prediction of all targets from a small common collection of experiments? The simulation above targets one mixture at a time.

*Notes.* [1] Varga and Carpenter, On the Bernstein Conjecture in Approximation Theory. [2] Vinayak et al., Maximum Likelihood Estimation for Learning Populations of Parameters. The second reference is methodological context.

<!-- page -->

## 6. Exact values for two and three draws

For every $\epsilon$ in $[0,1/2]$,

$$
R_2(\epsilon)=R_3(\epsilon)=
\begin{cases}
1/8+2\epsilon & 0\le\epsilon\le1/16,\\
\sqrt\epsilon & 1/16\le\epsilon\le1/4,\\
1/2 & 1/4\le\epsilon\le1/2.
\end{cases}
$$

For at most three draws $g_w$ is an even quadratic taking value one at the endpoints. Its constant coefficient is at least $1/2$ by convexity in the weights and symmetry, since equal weights minimize the value at zero and give $1/2$ for two or three draws. The coefficient of $x^2$ is between zero and half. Thus the entire observational constraint amounts to a difference of second moments at most $4\epsilon$.

Write $v$ for the second moment under the law with larger expected absolute value. Its expected absolute value is at most $\sqrt v$ and the other's is at least $(v-4\epsilon)_+$. Both equalities hold when the first absolute value is constant and the second supported on zero and one with the required mean. Maximize their difference divided by two over $0\le v\le1$ to get the display.

### How much numerical cancellation is involved?

The verification script implements §§4–4.2 with exact rational coefficients. Even for degrees outside our sufficient asymptotic range, the algebraic identities still apply whenever $4d\le n$. At $d=9$ the polynomial bias is about $0.07233$ for each row below.

| Draws | Sum of absolute test coefficients |
|---|---:|
| 48 | 1,160.20 |
| 96 | 3.38 |
| 192 | 1.14 |
| 288 | 1.04 |

Extra draws can make the same approximation far less sensitive to observation errors. These numbers describe the particular construction. They need not be the smallest possible amplification at those sizes.
