# What pairs miss, and when four objects suffice

An object is represented by its answers to binary questions. Choose one question at random, yielding its sign column $z\in\{-1,1\}^n$ on the $n$ objects. A column and its global negative induce the same cut, so merge them. Repeated identical cuts combine their masses. The available vocabulary is the positive support of this law. Access costs are one per available cut. The statistics below intentionally ignore question names, multiplicities except through weights, and answer orientation.

## 1. The hierarchy

Define $A(S)$ as the chance that all objects in a nonempty set $S$ give the same answer. Order $d$ data means all such values for $|S|\le d$. Pairwise distances are $1-A(\{i,j\})$. Expanding the two possible unanimous answers gives

$$A(S)=2^{1-|S|}\sum_{T\subseteq S,\ |T|\ {\rm even}}\mathbb E\prod_{i\in T}z_i.$$

Consequently all even moments up to $d$ are recovered by successive subtraction. **No odd order adds information** for this particular unoriented binary statistic. Three-object agreement is already fixed by pairs. Four is the first new order. To recover oriented monomials choose a reference object and flip every column to be positive there. Products of an odd number of oriented signs correspond to even products including that reference.

## 2. How badly can pairs fail?

Take one target and 201 rivals. A question leaves $U$ rivals agreeing with the target. Conditional on $U$, choose a uniformly random subset of that size. All other rivals disagree with the target.

| Question law | First outcome | Second outcome |
|---|---|---|
| A | $U=0$ with probability $99/101$ | $U=100$ with probability $2/101$ |
| B | $U=1$ with probability $20000/20099$ | $U=200$ with probability $99/20099$ |

These are weighted distributions over named cuts, with no constant cut. Both have mean $200/101$ and second moment $20000/101$. A specified rival survives with probability $\mathbb E U/201$, two specified rivals jointly survive with probability $\mathbb E[U(U-1)]/(201\cdot200)$. This fixes every pairwise distance, including those between rivals. All rows within each system are distinguishable. After any number of independent draws the first two moments of the surviving count agree for each chosen target, by taking powers of those single-draw survival probabilities.

**Yet one question identifies the designated target with probability $99/101$ versus zero.** The target is fixed before the random draw. This is not an average over target identities or a statement about adversarial queries.

The gap is sharp. Let $N$ be the maximum surviving count, here 200. The quadratic $g(u)=(u-1)(N-u)$ equals $-N$ at zero and lies between zero and $H=\lfloor(N-1)^2/4\rfloor$ on integers 1 through $N$. For any two laws with common first two moments and completion probabilities $p_A\ge p_B$,

$$-Np_B\le\mathbb E g(U)\le-Np_A+H(1-p_A).$$

Therefore $p_A-p_B\le H/(N+H)$. Our example attains it. This construction is an extremal argument, with a very large vocabulary. For fixed even $d$, an analogous gap tending to one is obtained by using the nodes $0,1,b,2b,\ldots,db$ with $db+1$ rivals. Split the signed weights $1/\prod_{j\ne i}(u_i-u_j)$ into positive and negative parts, normalizing each by its total mass. Lagrange interpolation shows the sums against powers through degree $d$ vanish. The absolute ratio of the weight at 1 to the weight at 0 tends to one and each other ratio tends to zero as $b$ grows. The uniform subset construction therefore matches moments through order $d$ but separates completion.

### The analogous gap for deliberate questions

Fix even $d\ge2$. Let $N=2^r$ core objects have binary addresses with $K=N/2>d$. Add one marker object. For each bit's set $S$ of $K$ positive addresses, build two equally weighted multisets of cuts. Attach the marker to every positive side. Besides a single shared marker-only cut, use the following for each bit.

* Easy side uses $S$ once and each odd-sized $B\subseteq S$, $|B|<d$, with multiplicity $c_{|B|}$.
* Hard side uses each even-sized $B\subseteq S$, including the empty set, $|B|\le d$, with multiplicity $c_{|B|}$.
* Here $c_b=\binom{K-b-1}{d-b}$. Merge repeated cuts, retaining total probability.

For any $T\subseteq S$ of size $t\le d$,

$$\sum_{B\supseteq T,\ B\subseteq S,\ |B|\le d}(-1)^{|B|}c_{|B|}=1.$$

To see this, expand $(-1)^b c_b=\sum_{j=b}^d(-1)^{j-b}\binom{K-b}{j-b}$ by the alternating binomial identity. Swap sums over $B$ and its supersets of size $j$. Only the superset equal to $T$ survives. Thus the two systems match every incidence moment through $d$, including total multiplicity. The fixed marker does not change this. The sign expansion gives equal agreement through $d+1$.

The easy system asks for the marker and then the address, optimally using $r+1$ queries since there are $2^r+1$ objects. On the all-zero address branch the hard system removes at most $d$ core candidates per query. It needs at least $\lceil(N-1)/d\rceil$ queries. The first new information at order $d+2$ can be seen by asking whether $d+1$ fixed core objects in one $S$ simultaneously disagree with the zero address. Only the easy law permits it. By expansion this event is determined at order $d+2$.

## 3. A positive reconstruction result

### Four-way information recovers independent questions

Assume a teacher uses linearly independent sign columns $z_1,\ldots,z_s$, with probabilities $p_i>0$. Pick linear functions $c_i$ dual to these columns. Orient by the reference object. We can impose $\sum_i c_i(z)=1$ on all oriented columns by taking the last form to be the reference coordinate minus the sum of the others.

For an arbitrary student column define

$$F(z)=\sum_i c_i(z)^2\,d_H(z,z_i),\qquad d_H(z,z_i)=\frac{n-z^\top z_i}{2}.$$

The function is zero on all teacher columns. It is strictly positive on every other oriented sign column, since at least one coefficient is nonzero. Its expectation needs only degree three after orientation, hence order four before orientation.

Let $Q$ be a student's law, $m_i=\mathbb E_Q c_i(z)^2$, and $P$ the teacher law. On every off-target column the Hamming distance to $z_i$ is at least one. Thus

$$
0\le m_i-Q(z_i)\le\mathbb E_Q c_i(z)^2d_H(z,z_i),
\quad
\mathrm{TV}(P,Q)\le\sum_i(p_i-m_i)_++\mathbb E_Q F.
$$

Matching pairwise distances gives $m_i=p_i$. Matching fourth-order data also gives $\mathbb E_QF=0$. Hence the entire weighted cut law agrees even against an alternative with unrestricted support. The result is about exact moments. For empirical estimates the dual coefficients can be poorly conditioned. A tiny total variation discrepancy can hide a rare decisive query. If all positive weights are at least $\tau$ in both laws, a bound strictly below $\tau$ gives identical support.

### Detecting sufficiency without knowing the teacher

After orienting, use monomials of degree at most $t$ as features. Let $r_t$ be the rank of their moment Gram matrix. It equals the dimension of their functions on the support. If $r_t=r_{t+1}$, multiplying by any coordinate stays within this span. Starting with one gives all monomials and therefore all functions on the support, since products of literal bit indicators isolate points. Thus $r_t$ equals the support size. All this is detectable from order $2t+2$ data.

Take an independent basis $b$ of those monomials. In that basis multiplication by coordinate $i$ has matrix $G^{-1}H_i$ with $G=\mathbb E[bb^\top]$ and $H_i=\mathbb E[z_i bb^\top]$. These commuting operators have joint eigenvalues equal to the support sign strings. The masses follow from $\mathbb E b$. In particular a rank plateau at $r_1=r_2$ certifies sufficiency of four-way data. This is the finite Boolean version of the flat moment idea.

**Uniform support guarantee.** When each law has at most $s$ cuts, even order $d$ with $2^d>s$ suffices regardless of linear dependence. The signed difference annihilates monomials through $d$ on oriented columns. Any nonzero such difference has at least $2^d$ atoms of each sign. Induct from zero total mass by splitting on any varying coordinate. Both slices are nonzero and annihilate through $d-1$ by multiplying by the corresponding coordinate indicator. Parity-even and parity-odd laws on $d+1$ bits attain the threshold. An extra fixed bit opposite the reference avoids constant questions.

## 4. A learning dynamics theorem

Let $e$ be the residual on the objects. At each step sample one sign feature independently and update its linear coefficient by a squared-loss gradient step. With scaling absorbed into $\eta\ne0$,

$$e'=(I-\eta zz^\top)e.$$

The expected residual follows $I-\eta K$, where $K=\mathbb E zz^\top$. The second moment $C=\mathbb E ee^\top$ follows

$$C'=C-\eta(KC+CK)+\eta^2\mathbb E_z[zz^\top Czz^\top].$$

The last term uses four entries of a sampled feature. More generally, order $2q$ agreement data suffice for all moments through $q$ of every linear readout of the residual, for every step and initial vector. Expand the expected tensor power of the update. Independence makes the recursion exact.

The converse holds for unrestricted probes. To recover an even moment on $2j\le2q$ distinct objects, split them into disjoint $j$-sets $A,B$. Support $h$ on $A$ and $e$ on $B$. The coefficient of $\prod_{i\in A}h_i\prod_{i\in B}e_i$ in $\mathbb E(h^\top e')^j$ is $(-\eta)^j(j!)^2\mathbb E\prod_{i\in A\cup B}z_i$. Thus the family of all one-step readout moments through order $q$ recovers the order-$2q$ data. The parity laws on $2q$ signs agree below that order and give a difference $2(-\eta)^q(q!)^2$ for all-ones probes on the two halves. A fixed reference and an opposite marker may be appended, with probes zero there.

The theorem concerns random feature coordinates. Sampling **examples** with a fixed linear model and ordinary scalar SGD preserves coupled prediction trajectories when the row Gram is unchanged. Selecting a neuron, masking features or applying a coordinate-dependent optimizer changes the model of interaction.

### Controlled example with an identical mean loss curve

Take $n=4^m$ rows, a balanced sign target $y$, and orthonormal feature bases given by the Walsh matrix multiplied rowwise by $y$, or by $y$ times the sign $(-1)^{a\cdot b}$ for the two halves $a,b$ of the row address. Normalize columns by $\sqrt n$. In the first basis the target lives on one coordinate. In the second its squared energy is evenly distributed. Sum over $b$ in the Walsh transform to get magnitude $2^m$ at every frequency. The code verifies both bases and excludes constant questions in the tested instances.

Start at zero. Each step chooses a coordinate uniformly with replacement and fits it exactly. Let $w_j$ be the fraction of target energy in coordinate $j$ and $L_k$ the remaining fraction after $k$ steps. Then $L_k=\sum_j w_j\,\mathbf1\{j\text{ unseen}\}$. Put $a=(1-1/n)^k$, $b=(1-2/n)^k$. Direct expansion gives

$$\mathbb E L_k=a,\qquad \operatorname{Var}L_k=(a-b)\sum_j w_j^2+b-a^2.$$

The concentration term is a fourth-order statistic. At $n=k=64$, both expected losses are 0.364987. Exact completion probabilities are $1-(63/64)^{64}=0.635013$ and $64!/64^{64}\approx3.22\times10^{-27}$. In 20,000 paired histories the observed completion rates were 63.525% and zero. The program simulates sampled coordinate sets, cross-checking 24 paired histories by direct weight updates. These are intentionally constructed training problems. For the real-data test see [Digits.md](Digits.md).

Related mathematics includes approximate degree and indistinguishable distributions and Boolean trades. The claims above are given with arguments and without a priority claim.
