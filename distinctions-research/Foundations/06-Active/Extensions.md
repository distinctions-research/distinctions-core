# Three consequences of the horizon bound

Use the notation of [Horizon.md](Horizon.md). The examples below concern different limits. In each one the experimenter compares two preparations of the same causal system.

## 1. Choosing a completely new abstraction does not fix the exponent

For a collection $\mathcal C$ of functions on the starting objects, write $\operatorname{width}_r(\mathcal C)$ for the least worst-case sup error of a common linear space of dimension at most $r$. Let $\mathcal T_H$ contain all signed decisions of depth at most $H$. The proof of Theorem 1 gives

$$
\operatorname{width}_r(\mathcal T_H)\le
\min\left(1,2\cdot20^r\binom{H+r-1}{r}w_r\right).
$$

It exhibits the space $S_r$ itself, or a smaller invariant space if the selection terminates early.

**Sharpness.** At every fixed $r$ and all $H\ge r$, the supremum of $\operatorname{width}_r(\mathcal T_H)$ over systems with $w_r\le\epsilon$, $0<\epsilon\le1$, is bounded above and below by positive constants depending only on $r$ times

$$
\min(1,H^r\epsilon).
$$

This holds even if the long-horizon approximating space may be chosen from scratch. A single available action suffices for the lower bound.

*Proof.* Use the chain with $r$ silent successes in Section 6 of the main chapter and include all mixtures of its $r+1$ states. Number its states by remaining successes $k=1,\ldots,r$, with zero the inert state. Let $h=\lfloor H/r\rfloor\ge1$ and choose

$$
p=\min\{(\epsilon/2)^{1/r},1/(2h)\},\qquad q=1-p.
$$

Then $w_r\le2p^r\le\epsilon$ by identifying the last and inert rows in the short tests. The event that a marker has appeared by time $jh$ for $1\le j\le r$ has evaluation matrix on the transient starting states

$$
T_{jk}=\Pr(\mathrm{Binomial}(jh,p)\ge k).
$$

On the inert state all these events have probability zero. We claim the determinant is

$$
\det T=q^{(h-1)r(r-1)/2}(hp)^{r(r-1)/2}(1-q^h)^r. \tag{1}
$$

Replace columns $k<r$ by consecutive tail differences to get the mass at $k$. Add those masses back to the last column to turn it into the tail at one. Divide row $j$ by $q^{jh}$. The columns now are $\binom{jh}{k}(p/q)^k$ for $1\le k<r$ and $q^{-jh}-1$. Add row $j=0$ and a leading column of ones. The new first row is one followed by zeros, preserving this determinant. Replace row values at $0,\ldots,r$ by successive forward differences at zero. This operation has determinant one. The first $r$ columns are polynomials of degrees $0,\ldots,r-1$, giving triangular diagonal $1,(hp/q)^1,\ldots,(hp/q)^{r-1}$. The final difference is $(q^{-h}-1)^r$. Restore the row factors to get (1).

Divide column $k$ of $T$ by $(hp)^k$. Every entry is at most $r^k/k!$ by the factorial moment bound on the binomial tail. By (1) the new determinant is

$$
q^{(h-1)r(r-1)/2}\left(\frac{1-q^h}{hp}\right)^r.
$$

It is bounded away from zero at fixed $r$, since $hp\le1/2$, $\log(1-p)\ge-2p$ and $(1-e^{-hp})/(hp)\ge1/2$. Hence the inverse entries of the scaled matrix are bounded in terms of $r$ alone, by cofactors. Undo the scaling. The inverse of $T$ has norm at most $C_r(hp)^{-r}$. Appending the inert column and a constant row, then turning each event into its signed version, changes this bound by at most another constant depending on $r$.

Any approximation of these $r+1$ signed rows on the $r+1$ starting states by a common $r$-space is singular as a matrix. If the matrix perturbation has norm less than the inverse reciprocal it remains invertible, by the geometric series. Thus the maximum entry error must be at least $c_r(hp)^r$. Since $h\ge H/(2r)$ and $p$ was chosen above, this is the claimed lower bound. ∎

This establishes a worst-case law for the **best** low-dimensional description at the later horizon. In contrast, a single witness pair alone could be separated by one carefully chosen new test.

## 2. How long is the observer allowed to live?

Let the number of available actions $T$ be a nonnegative integer drawn independently of the experiment. The realized deadline is visible to the observer and may be announced before actions begin. Compare joint laws including the deadline. Let $k=r-1\ge1$. Define $M_r(\delta)$ as the largest achievable adaptive distance over all systems of rank at most $r$ and starting pairs with $F_k\le\delta$. Here and below “largest” allows a supremum.

**Theorem.** For $0\le\delta\le1$ there are constants depending only on $r$ such that

$$
c_r\,\mathbb E\min(1,\delta T^k)
\le M_r(\delta)\le
C_r\,\mathbb E\min(1,\delta T^k).
$$

In particular a uniform linear bound at small $\delta$ is possible **if and only if** $\mathbb E T^{r-1}<\infty$.

*Proof.* Conditional on $T=t$ choose the best policy. The mass on each deadline is common to the preparations. Hence their best joint distance is $\mathbb E D_T$. Apply Theorem 1 for $t\ge1$ and use $D_0=0$.

For the lower bound use the $k$-success chain with $p=(\delta/(1+k))^{1/k}$ for $\delta>0$. Compare the inert start to a mixture with weight $p^{k-1}/2$ at one remaining success and the balance at $k$ remaining. The actual short probability is then at most $p^k+k p^k/2\le\delta$. At times $1\le t<k$ it is at least $p^k/2$, sufficient with a constant depending on $k$. At $t\ge k$ divide the first $k\lfloor t/k\rfloor$ trials into $k$ equal blocks. The probability of a success in every block is at least

$$
(1-e^{-p\lfloor t/k\rfloor})^k\ge c_k\min(1,p^k t^k).
$$

The initial weight at $k$ remaining is at least half. The same single machine thus works simultaneously at all deadlines. Averaging proves the result, and $\delta=0$ follows from exact closure. Divide by $\delta$ and take $\delta\downarrow0$ by monotone convergence to get the moment criterion. ∎

If $\Pr(T\ge t)$ is bounded above and below by positive multiples of $t^{-\alpha}$ for large $t$, the three rates as $\delta\downarrow0$ are

| Tail exponent | Worst-case distance up to constants |
|---|---|
| $\alpha>k$ | $\delta$ |
| $\alpha=k$ | $\delta\log(1/\delta)$ |
| $0<\alpha<k$ | $\delta^{\alpha/k}$ |

To see this, sum the increments of $\min(1,\delta t^k)$ times $\Pr(T\ge t)$ up to $t\simeq\delta^{-1/k}$. Below the cutoff these increments are comparable to $\delta t^{k-1}$. The last partial increment cannot change the order. In particular a finite **mean** duration alone need not give linear stability once $r>2$.

**What about a deadline the observer chooses?** Conditioning on that deadline can itself reveal information. The argument by independent mixing is invalid in general. [Stopping.md](Stopping.md) proves a sharp result under a mean-cost constraint and exhibits two observers with the same distribution of run lengths and radically different success rates.

## 3. Does the full exponent occur in a quantum system?

A quantum instrument on a complex $d$-level system assigns completely positive branch maps that sum to a trace-preserving evolution for each action. Predictions are real linear functionals of a Hermitian density matrix, so the predictive rank is at most $d^2$. All histories are included, with a fresh normalized state after each observed outcome of positive probability. This model allows classical feedback. A coherent external memory must be counted as part of the evolving system.

The general upper exponent is therefore $d^2-1$. One might expect quantum positivity to prevent all those directions from concealing a delayed distinction. The following example attains the exponent using **one fixed two-outcome instrument**. We assume the ordinary quantum probability rule throughout this example.

**Construction for every $d\ge2$.** Choose an invertible matrix $V$ whose columns have nonzero mutual inner products, for example $I+\mathbf1\mathbf1^\top$. Pick nonzero complex $\lambda_i$ such that all $d^2$ ordered products $\bar\lambda_i\lambda_j$ are distinct. One explicit choice for $j=0,\ldots,d-1$ is

$$
\lambda_j=2^{-2^j}\exp(\mathrm i\,j/(d+1)),
$$

where $\mathrm i=\sqrt{-1}$ and $j$ is the index. The magnitudes determine the unordered pair by binary representation, and nonreal opposite phases distinguish its two orders for unequal indices. Let $L$ be a positive scalar multiple of $V\operatorname{diag}(\lambda_i)V^{-1}$ with $\|L\|_{\rm op}<1$. Put

$$
A(X)=LXL^*,\qquad G_j=(L^*)^j L^j.
$$

The $G_0,\ldots,G_{d^2-1}$ are linearly independent. In $V^*G_j V$ the $(i,l)$ entry is $(V^*V)_{il}$ times the $j$th power of the corresponding scaled product. No coefficient is zero. A polynomial of degree less than $d^2$ vanishing at all these distinct products is zero. This proves independence over the complex numbers and in particular over the reals.

Set $k=d^2-1$ and take a nonzero Hermitian difference $X$ trace-orthogonal to $G_0,\ldots,G_{k-1}$. Then $\operatorname{tr}X=0$ and $a=\operatorname{tr}(XG_k)\ne0$. Rescale so $X=\rho-\sigma$ for density matrices, for example by normalizing its positive and negative parts by their common trace. Small perturbations of the maximally mixed state also work.

With a fixed reset density matrix $\tau$ and $0<p<1$, take outcome maps

$$
M_0(Z)=(1-p)Z+pLZL^*,\qquad
M_1(Z)=p\,\operatorname{tr}((I-L^*L)Z)\tau.
$$

These are completely positive. The second is a positive measurement followed by preparation, and the traces sum to $\operatorname{tr}Z$. The first marker resets the internal state, making the conditional law of all later outputs independent of the start. Thus the entire transcript distance equals the variation distance between first-marker times, including no marker by $H$.

The gap of no-marker probabilities at time $t$ is

$$
s_t=\sum_{j=0}^t\binom tj (1-p)^{t-j}p^j\operatorname{tr}(XG_j).
$$

It vanishes through $k-1$. At $t=k$ the exact distance is $|a|p^k$. At each fixed $t\ge k$, $s_t=a\binom tk p^k+O_t(p^{k+1})$. The gaps for a first marker at $t$ are $s_{t-1}-s_t$ and have the same leading sign for $k\le t\le H$. Consequently

$$
\lim_{p\downarrow0}\frac{D_H}{F_k}=\binom Hk,\qquad H\ge k.
$$

The rank is exactly $d^2$ when all preparations are available, since the no-marker effects for $0\le t\le k$ form a triangular transform of the independent $G_j$ with nonzero diagonal. This proves sharpness in an actual quantum instrument model. It is a statement about distinguishability of preparations under restricted interactions. Allowing arbitrary state tomography at the outset would change the question.

For a qubit the example in [checks.py](checks.py) uses

$$
L=\frac14\begin{pmatrix}1&1+\mathrm i\\0&2\mathrm i\end{pmatrix},\qquad
X=\frac1{32}\begin{pmatrix}4&-5+15\mathrm i\\-5-15\mathrm i&-4\end{pmatrix},
\quad \rho=(I+X)/2,\quad \sigma=(I-X)/2.
$$

Indeed $\|L\|_{\rm op}\le\sqrt7/4<1$ and $X^2=(266/1024)I$, so both preparations are valid. The first four values of $\operatorname{tr}(XG_j)$ are $0,0,0,-21/8192$. The first possible gap is at the third interaction and $D_8/D_3\to56$ as $p\downarrow0$. The script checks first-marker laws with exact fractions. No physical experiment has been performed.
