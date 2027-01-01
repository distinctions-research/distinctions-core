# How quickly can a forgotten distinction come back?

*An extrapolation theorem for active observers · mathematical draft*

An observer can ask a question, inspect the answer, choose another question and let the interaction change the object. Can the possible responses to **short, prearranged** experiments bound what a long, adaptive interrogation could reveal?

Yes, under a finite-dimensional condition on the predictions themselves. There is also a robust version when that condition holds approximately. The two sources of error have different time exponents.

## 1. Objects defined entirely by predictions

Let $A$ be a finite set of actions and $O$ a finite set of possible recorded outcomes. A row $p$ specifies the probabilities of all finite action–outcome strings, with actions chosen externally. It has $p(\varnothing)=1$, nonnegative entries and the consistency condition $\sum_o p(w a o)=p(w)$. Include in $\mathcal P$ every available row and every row reached by conditioning after a possible interaction. In particular, when $p(ao)>0$,

$$
p_{ao}(w)=p(ao\,w)/p(ao)\in\mathcal P.
$$

We need a common interface and a stable rule for extending histories. A changing apparatus can be included in the row. No assignment of microscopic states, real coordinates for hidden causes, or underlying Markov model is assumed. Numerical response probabilities and sequential composition are assumptions.

A test is a bounded function of the starting row. A signed decision pays either $+1$ or $-1$ after observing a transcript. Its mean is a function $f$ on $\mathcal P$. Write $\|f\|=\sup_{p\in\mathcal P}|f(p)|$. Every such function has norm at most one. The first-step operators are linear on functions, even though conditioning itself divides by a probability,

$$
(L_{a,o}f)(p)=p(ao)f(p_{ao}),
$$

with value zero on impossible branches. A decision tree starts with an action and continues independently after each outcome. Its function is $\sum_o L_{a,o}f_o$. It can stop early with either constant sign. The only analytic inequality about the dynamics we will use is

$$
\left\|\sum_o L_{a,o}g_o\right\|\le \max_o\|g_o\|. \tag{1}
$$

This holds because each row forms a probability-weighted average. The decision to intervene can depend on the recorded history. The comparison uses the **same** policy for both initial objects.

A particularly simple fixed experiment preselects all its actions and gives each possible outcome at each position a sign. The final answer is the product of the signs. Its mean is a **product test** $B_1\cdots B_h\mathbf1$, where

$$
B=\sum_o\sigma_oL_{a,o},\quad \sigma_o\in\{-1,1\}.
$$

Every $B$ is a contraction. Include the empty product. Let $\mathcal B_h$ contain the product tests of length at most $h$. These are ordinary binary events by converting a mean $f$ into the probability $(1+f)/2$.

For rows $p,q$ write $D_H(p,q)$ for the maximum total variation distance of their transcript distributions under any adaptive policy of at most $H$ interactions. Equivalently $2D_H=\sup_f |f(p)-f(q)|$ over the signed decisions at that depth. Use $F_h$ for the corresponding fixed action programs, still allowing every joint transcript event. In particular, every product test of depth at most $h$ differs by at most $2F_h$.

The **predictive rank** is the dimension of the span of the functions $p\mapsto p(w)$ as $w$ runs through all words, including the constant empty word. This is the rank of a table with starting rows on one side and future experiments on the other. The product tests span the same space, since a single-outcome indicator is a linear combination of sign functions and conversely. Exact finite-rank descriptions are a central idea of predictive state representations.

## 2. The main bound

Fix an integer $r\ge1$. Define a short-test approximation error

$$
w_r=\inf_{\dim W\le r}\ \max_{b\in\mathcal B_r}\operatorname{dist}_\infty(b,W).
$$

Here $W$ is a real linear space of bounded functions on all of $\mathcal P$. It need not be invariant under any action. This is a uniform width in signed units. **The rows include all possible conditioned continuations.** Fitting a low rank to a few initial histories does not certify this condition.

With $H\ge0$, put

$$
A_r(H)=2\cdot 10^{r-1}\binom{H+r-1}{r-1},\qquad
B_r(H)=2\cdot20^r\binom{H+r-1}{r}.
$$

The constants are conservative. We care primarily about the exponents at fixed rank.

**Theorem 1.** Every signed adaptive response of depth at most $H$ is within $B_r(H)w_r$ in sup norm of a linear combination of product tests of lengths at most $r-1$ with sum of absolute coefficients at most $A_r(H)$. Consequently

$$
\boxed{D_H(p,q)\le\min\{1,\ A_r(H)F_{r-1}(p,q)+B_r(H)w_r\}.} \tag{2}
$$

The fixed-program term can even be replaced by the maximum gap in the probabilities of the product tests alone. If the predictive rank is at most $r$, $w_r=0$. Both powers $H^{r-1}$ on short-test disagreement and $H^r$ on omitted structure are necessary uniformly over the respective families. Section 6 gives the examples.

**What exactly is being compared?** For a given system the coefficients may depend on the long experiment and the known response law. They work simultaneously for every starting object and hence for every mixture of starting objects. They can be signed, so evaluating the affine formula on estimated probabilities is an inference procedure. It need not simulate the adaptive event on a single specimen.

## 3. The proof

### 3.1 Build a basis with a scale for each direction

Start with $u_1=\mathbf1$, $s_1=1$ and set $S_j=\operatorname{span}(u_1,\ldots,u_j)$, $S_0=\{0\}$. At stage $j$ form

$$
s_{j+1}=\max_{i\le j,\,B} s_i\operatorname{dist}(B u_i,S_j).
$$

If the maximum is zero, $S_j$ is invariant under every $B$ and hence every $L_{a,o}$ by taking differences of two sign choices. All future decisions then lie in $S_j$. Otherwise take a maximizing $i,B$, choose a nearest $y\in S_j$ to $B u_i$, and let

$$
s_{j+1}u_{j+1}=s_i(Bu_i-y).
$$

Nearest elements exist by finite dimensionality. We have $\|u_{j+1}\|=\operatorname{dist}(u_{j+1},S_j)=1$. The scales are nonincreasing. Old distances only decrease when the space grows, and the newest candidate has norm at most one before scaling. We need at most $r+1$ directions.

If $y=\sum_{i=1}^j c_i u_i$, then

$$
|c_i|\le 2^{j-i}\operatorname{dist}(y,S_{i-1}). \tag{3}
$$

Indeed the last coefficient has magnitude exactly $\operatorname{dist}(y,S_{j-1})$. Removing it increases the distance to any earlier space by at most a factor of two. Continue downward.

**Claim.** The scaled direction $s_j u_j$ is a signed linear combination of product tests of length at most $j-1$ with coefficient mass at most $5^{j-1}$.

For the induction, the $y$ in the construction obeys

$$
\operatorname{dist}(y,S_{l-1})\le 2\operatorname{dist}(Bu_i,S_{l-1})\le 2s_l/s_i
$$

for $l\le j$. The last bound follows from the maximization defining $s_l$ if $l>i$, and contraction and monotonicity if $l\le i$. By (3), the coefficient of $s_lu_l$ in $s_i y$ has magnitude at most $2^{j-l+1}$. Acting by $B$ prefixes a single fixed signed test to every existing word. The new mass is bounded by

$$
5^{j-1}+\sum_{l=1}^j2^{j-l+1}5^{l-1}\le 5^j.
$$

The empty word establishes the base. ∎

### 3.2 Branches do not each pay the whole error

Let $D_j^*(t)$ be the supremum over depth-at-most-$t$ signed adaptive decisions of their distance to $S_j$. Thus $D_0^*(t)=1$ and $D_j^*(0)=0$ for $j\ge1$. Define, for positive scales,

$$
E_j(t)=\frac{D_j^*(t)}{2^j s_{j+1}}.
$$

We show

$$
E_j(t+1)\le E_j(t)+\sum_{l=0}^{j-1}E_l(t),\qquad E_0(t)=1. \tag{4}
$$

Take an adaptive decision $\sum_o L_{a,o} f_o$. For each branch choose $y_o=\sum_{i\le j}c_{oi}u_i$ nearest to $f_o$ in $S_j$. The residual contributions together have norm at most $D_j^*(t)$ by (1). By (3),

$$
|c_{oi}|\le 2^{j-i+1}D_{i-1}^*(t).
$$

For a fixed $i$ the coefficient vector $(c_{oi})_o$ belongs to the cube with this radius. Every point in a cube is a convex combination of its signed corners. Thus

$$
\operatorname{dist}\left(\sum_o c_{oi}L_{a,o}u_i,S_j\right)
\le 2^{j-i+1}D_{i-1}^*(t)\frac{s_{j+1}}{s_i}.
$$

Add over $i$ and divide by $2^j s_{j+1}$ to obtain (4). Neither the number of leaves nor the alphabet size enters the inequality.

Repeated summation, or the hockey-stick binomial identity, gives for $j\ge1$

$$
E_j(H)\le \binom{H+j-1}{j},\qquad
\sum_{j=0}^{m-1}E_j(H)\le\binom{H+m-1}{m-1}. \tag{5}
$$

At $H=0$ the first bound is zero. This step is the origin of polynomial growth.

### 3.3 From short approximate rank to a bound on the first omitted direction

Suppose $s_{r+1}>0$ and fix $\epsilon>w_r$. For each $i\le r+1$ the first claim puts $s_i u_i$ within $5^{i-1}\epsilon$ of the same $r$-dimensional approximating space. Dividing by $s_i$ gives vectors $v_i$ in that space within $5^r\epsilon/s_{r+1}$ of $u_i$. Pick a dependence $\sum_i a_i v_i=0$ with $\sum_i|a_i|=1$. Equation (3) implies

$$
1\le(2^{r+1}-1)\left\|\sum_i a_i u_i\right\|
\le(2^{r+1}-1)\frac{5^r\epsilon}{s_{r+1}}.
$$

Taking $\epsilon\downarrow w_r$ bounds $s_{r+1}$. Equation (5) now gives

$$
D_r^*(H)\le2^r s_{r+1}\binom{H+r-1}{r}\le B_r(H)w_r.
$$

In particular $w_r=0$ forces exact closure by dimension $r$. If the construction stopped sooner the residual is already zero.

### 3.4 Finish with the actual short experiments

Let $m$ be the lesser of $r$ and the dimension at which the construction stopped. For a signed decision $f$ at depth $H$ choose a nearest $y=\sum_{i\le m}c_i u_i$ in $S_m$. By (3) and the nearest-point inequality,

$$
|c_i|/s_i\le 2^{m-i+1}D_{i-1}^*(H)/s_i=2^m E_{i-1}(H).
$$

Expand the scaled directions by Section 3.1. The sum of absolute coefficients is at most $2^m5^{m-1}\sum_{i=1}^m E_{i-1}(H)\le A_r(H)$. The residual has just been bounded. Subtract two evaluations and divide by two to convert to total variation. This proves (2). ∎

**A practical refinement.** The proof works directly with $2^r s_{r+1}\binom{H+r-1}{r}$ in place of $B_r(H)w_r$. The next unused pivot can be more informative than the worst-case width bound. For an explicit finite state table that is closed under continuation up to mixtures, the required sup distances reduce to small linear programs on those states. Enumerating all sign choices may still be expensive.

## 4. One bank of experiments for all future observers

When the predictive rank is exactly $r$, choose $r-1$ actual short product tests whose images modulo constants maximize the absolute determinant in a fixed basis of that quotient. Such a choice exists because the preceding argument gives spanning by depth $r-1$, and there are finitely many choices. Replacing any one column shows that every other short product test has coefficients of magnitude at most one in this basis, plus a free constant. This is the standard maximum-volume basis argument.

**Corollary.** There is a fixed list of $r-1$ prearranged binary experiments, each of length at most $r-1$, whose success probabilities determine every finite adaptive event probability by an affine formula. At horizon $H$ its coefficient mass can be bounded by $(r-1)A_r(H)$. If the measured probabilities are wrong by at most $\eta$, the resulting absolute error is at most $(r-1)A_r(H)\eta$, with clipping to the probability range permitted. The bound is uniform over the model class after selecting each model's own bank.

For a fixed known system the mass is also bounded uniformly in $H$ by some system-dependent number. The inverse coordinate map on the finite-dimensional quotient is bounded and every decision is bounded. Very poorly conditioned systems can make that number arbitrarily large.

For all mixtures the count $r-1$ is minimal among scalar probability probes. There exist $r$ affinely independent normalized response rows. A smaller number of affine measurements on their simplex has a nonzero kernel along the simplex, giving distinct mixtures with identical measurements. Some response separates them by independence.

Even at approximate rank the same **number** of probes suffices with a residual. In the greedy construction replace $s_i u_i$ for $i\ge2$ by its signed combination divided by $5^{i-1}$. A randomized choice of a short program, with signs reversed for negative coefficients and a fair coin for unused mass, realizes that signed mean. The coefficients in Section 3.4 give a decoder of mass at most $A_r(H)$ for these at most $r-1$ randomized probes plus the known constant. Its residual in probability units is at most $B_r(H)w_r/2$. This version uses randomization before interacting with the object.

## 5. Changing the time scale

Let the rank be at most $r\ge2$ and $L\ge H\ge r-1$. Group $b=\lfloor H/(r-1)\rfloor$ elementary steps into one intervention. Such an intervention chooses a whole within-block policy, and its outcome is the recorded block. The resulting rows have rank at most $r$ since every fixed block event is a sum of original path coordinates. One may pad stopped runs by silent identity steps without increasing rank. A fixed list of $r-1$ block interventions is permitted by an adaptive observer with $H$ elementary steps. Therefore

$$
D_L\le A_r(\lceil L/b\rceil)D_H\le C_r(L/H)^{r-1}D_H.
$$

The reference observer on the right can adapt *within* each block. Treating each block as a fixed elementary action word would not justify this argument.

## 6. Sharp examples and an infinite-time warning

Consider $k$ successive silent stages followed by one inert state. There is only one action. At each stage advance with probability $p>0$, otherwise stay put. Emit zero except on the last advance, which emits one and enters the inert state. Compare starting at the first stage with starting inert. The entire transcript differs exactly when the special marker appears,

$$
D_H=F_H=\Pr\{\operatorname{Binomial}(H,p)\ge k\}.
$$

The $k+1$ starting rows have rank $k+1$. The first possible marker times are $1,\ldots,k$ on the transient rows, giving a triangular evaluation matrix with positive diagonal after the inert row is subtracted. Conditioning stays in their convex hull, so there is no larger rank.

**Exact rank.** Take $k=r-1$. At the critical short horizon $F_k=p^k$. As $p\downarrow0$ with $H\ge k$ fixed,

$$
D_H/F_k\longrightarrow\binom Hk.
$$

An exponent below $r-1$ cannot hold uniformly in the systems. At $H<k$ the distance is zero. At infinite time it is one for every $p>0$. Exact equality through the critical horizon implies equality forever, but there is no uniform infinite-time continuity bound over systems at that rank.

**Approximate rank.** Take $k=r$. Here $F_{r-1}=0$. Through depth $r$ the first-stage row and the inert row differ only on the all-success event, of probability $p^r$. Replace the first-stage responses by the inert responses in the short columns, extending affinely over mixtures. This gives an $r$-dimensional approximation with $w_r\le2p^r$. Meanwhile $D_H/p^r\to\binom Hr$. Thus one fewer modeled direction costs one additional power of time in the worst case. The width assumption is about a short window, not a small distance between the two full processes.

**A useful scale.** With four stages, $p=0.01$, through the first three interactions the two objects agree. At four, the gap is $10^{-8}$. By 400 it exceeds 0.56. One can implement the interaction with a single fixed readout repeated on the same object. No sophisticated intervention policy is required to see the obstruction.
