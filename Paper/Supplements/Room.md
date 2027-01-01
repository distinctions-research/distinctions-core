# How much room does a disordered medium have?

Technical supplement · 31 December 2026

One new bit that four separated readers can each recover perfectly costs four bits of available space. With occasional individual errors, that price falls. The reduced price is attainable even when **every vector** of a specified initial subspace must work. For a **joint** guarantee on every vector, even a 49% chance of a wrong binary report somewhere saves exactly zero space.

The distinction matters for a proposed arrow that works from every state. A finite device can pass a test on almost its entire ensemble and fail completely on the corresponding demand for every state.

## 1. What must survive a write?

Let the protected tests be all effects of the algebra
$$
 \mathcal A=\bigoplus_j \mathcal B(L_j)\otimes I_{M_j},\qquad
 \mathcal H=\bigoplus_j L_j\otimes M_j .
$$
They include the classical sector and the full quantum data in $L_j$. Space $M_j$ has dimension $m_j$. In sector $j$ its incoming state can be **any** vector of a specified subspace $C_j$ of dimension $1\le r_j\le m_j$. The promise of a proper subspace is a physical resource. Mixtures, coherent superpositions and entanglement with a reference are allowed.

An independent classical symbol $x$ has $q\ge2$ possible values. A reversible write applies $U_x$ to the medium while retaining $x$ at the source. No other register takes away information. Readers get no source access. A write preserves the old tests on the entire medium exactly when $U_x^\dagger A U_x=A$ for all $A\in\mathcal A$. Commuting first with the sector projections and then with all logical matrix units gives
$$
 U_x=\bigoplus_j I_{L_j}\otimes V_{jx}.
$$
Thus the useful room is in the multiplicity spaces $M_j$. For the upper bounds below it even suffices to preserve the tests on promised inputs. Fix a sector and any pure logical state $u$. Its certain test $|u\rangle\langle u|\otimes I$ confines the output to the same copy of $M_j$. The restriction of each write to $u\otimes C_j$ is an isometry there.

Work in one sector and omit $j$. Where a reader can condition on the sector, take the least favorable sector for universal guarantees. Separate readers below have designated tensor factors within a sector. Giving them the sector for free can only strengthen a converse.

## 2. The price of separate access

Write $M=\bigotimes_{i=1}^b M_i$ with dimensions $m_i$ and $m=\prod_i m_i$. Reader $i$ uses a local measurement with effects $E_{i,x}$ summing to identity over $x$. The measurements use no communication, common random seed or shared auxiliary state. Errors can be completely correlated. Use base-two logarithms. Define
$$
 D_q(e)=\log q-h_2(e)-e\log(q-1)
 \quad (0\le e\le1-1/q),
$$
where $h_2$ is binary entropy. Set $D_q(e)=0$ above this range.

**Theorem 1.** For an input state $\omega$ on $M$, let $e_i$ be reader $i$'s mean error over uniform $x$. Then
$$
 \boxed{\log m-S(\omega)\ \ge\ \sum_i D_q(e_i).}
$$
In particular, if each reader has error at most $e$ on every symbol and every promised input,
$$
 \log(m/r)\ge bD_q(e).
$$
For a fixed $q$ and equal local dimensions $m_i=qc$, the largest possible $r$ satisfies
$$
 \lim_{b\to\infty}\frac{\log r}{b}=\log(qc)-D_q(e).
$$

**Proof of necessity.** Let $\rho_x=V_x\omega V_x^\dagger$, and abbreviate the uniform average over $x$ by an overbar. For arbitrary $s_i\ge0$ use $K_x=\sum_i s_i E_{i,x}$, with identities on the other sites understood. In its eigenbasis the diagonal of $\rho_x$ has Shannon entropy at least $S(\omega)$ by concavity, since the change from its eigenvalues is doubly stochastic. The scalar log-sum inequality therefore gives
$$
 S(\omega)+\operatorname{tr}(\rho_x K_x)\le\log\operatorname{tr}2^{K_x}.
$$
The trace on the right factors. For an effect $E$, convexity gives $2^{sE}\le I+(2^s-1)E$. Average the logs, use their concavity and $\overline{E_{i,x}}=I/q$. This yields
$$
 \log m-S(\omega)\ge
 \sum_i\left[s_i(1-e_i)-\log(1+(2^{s_i}-1)/q)\right].
$$
Optimize separately at $2^{s_i}=(q-1)(1-e_i)/e_i$ when this is at least one, taking the limit for zero error. Use $s_i=0$ otherwise. For the subspace bound choose $\omega=I_C/r$, the normalized projection.

**Attainment with no random seed.** For $e\le1-1/q$ put $k=\lfloor be\rfloor$. Each local space contains a $q$-letter coordinate and a $c$-dimensional factor. For message $x$ collect all words differing from the constant word $x^b$ at exactly $k$ positions. Partition them into orbits under cyclic rotation. For each orbit take its normalized equal superposition, and tensor the span of these vectors with all $b$ remaining factors. This output subspace has dimension at least
$$
 \frac{c^b}{b}\binom bk(q-1)^k.
$$
Its dimension is the same for every $x$. Map $C$ onto it by a unitary chosen for $x$. Each reader simply reads its letter. For a single orbit the wrong-letter probability at each site is $k/b$ by rotation. Wrong-letter projectors have zero matrix elements between distinct orbits because their supports are disjoint. Their compressions to the subspace are exactly $(k/b)I$ even on coherent superpositions. Stirling's formula gives the claimed exponent. At or above random-guess error, a uniform guessing measurement allows $r=m$.

This construction protects the logical tests. It need not preserve coherence in the disposable space after a reader actually measures. It guarantees local reliability. For $k>0$ it guarantees that **someone gets the answer wrong** every time all the letters are read.

### What if everyone must succeed together?

If for every $x$ the probability of joint success on $I_C/r$ is at least $1-\eta$, then
$$
 r(1-\eta)\le\min_x\prod_i\operatorname{tr} E_{i,x}\le m/q^b .
$$
Indeed the output has operator norm $1/r$ and the joint effect is the tensor product. Bound the minimum by the geometric mean over $x$, then use the arithmetic mean separately at each site. Thus fixed $\eta<1$ saves at most $-\log(1-\eta)$ bits in total. At $m_i=qc$ the exact cost for perfect joint success is attained with $r=c^b$ by the constant words.

**Exact finite answer for biased material.** Suppose $q$ divides every $m_i$ and $\omega$ is a fixed mixture with eigenvalues $\lambda_1\ge\dots\ge\lambda_m$. Optimize the minimum, over symbols, of the probability that all readers succeed. Then
$$
 p_{\rm joint}=\sum_{j=1}^{m/q^b}\lambda_j.
$$
Indeed some joint effect has trace at most $m/q^b$ by the geometric mean argument. Its diagonal in the corresponding output eigenbasis consists of weights in $[0,1]$ with at most that sum. Assigning all available weight to the largest eigenvalues is optimal. Conversely partition each reader into $q$ equal blocks. For symbol $x$, send the top $m/q^b$ eigenvectors into the product of blocks labeled $x$ and complete the unitary. Local block measurements attain the bound for every symbol.

Consider $n$ independent binary cells of bias $0<p<1/2$ divided equally among $b$ readers, with $q=2^k$ and $bk\le n$. If $L$ is the self-information $-\log\Pr(W)$ of an incoming string $W$, then for any $a>0$,
$$
 \Pr(L\le n-bk)\le p_{\rm joint}\le
 \Pr(L\le n-bk+a)+2^{-a}.
$$
At most $2^{n-bk}$ strings pass the lower threshold. Strings above the upper threshold contribute at most $2^{-a}$ inside any set that size. The per-cell variance of $L$ is $V=p(1-p)\log^2[(1-p)/p]$. Thus at fixed $b$, by the central limit theorem with $a=n^{1/4}$,
$$
 bk=n[1-h_2(p)]-z\sqrt{nV}+o(\sqrt n)
 \quad\Longrightarrow\quad p_{\rm joint}\longrightarrow\Phi(z)
$$
for the standard normal distribution function $\Phi$. Rates $bk/n$ bounded strictly below or above $1-h_2(p)$ give limits one or zero, respectively, by the law of large numbers. Every finite input has full support. A demand on every input vector would instead admit no reliable binary write. This comparison concerns an externally varied symbol and collective encodings. It bounds a different task from reading an endogenous fluctuation in Medium.md.

For arbitrary dimensions the exact largest rank for zero error is
$$
 \max_{a_{i,x}\in\mathbb Z_{\ge0},\ \sum_x a_{i,x}\le m_i}
 \ \min_x \prod_i a_{i,x}.
$$
The eigenvalue-one spaces of distinct effects at one reader are orthogonal. Every output for $x$ must lie in the product of the corresponding spaces. Conversely allocate those orthogonal blocks, then move $C$ into each prescribed product. For two three-dimensional readers and a binary choice, assigning block sizes $(1,2)$ and $(2,1)$ accommodates rank two.

**Sharp threshold for universal joint service.** If every symbol and every promised vector gives joint success strictly greater than $1-1/q$, a perfect write is possible in the same dimensions, with a possibly different encoding and measurement. This saves exactly zero space. The threshold cannot be lowered in general.

Indeed take the minimum joint success $p$ by compactness. For each $x$, the product effect has at least $r$ eigenvalues at least $p$, by compression to the output subspace. Each such eigenvalue is a product of local eigenvalues in $[0,1]$. If $a_{i,x}$ counts local eigenvalues at least $p$, this implies $r\le\prod_i a_{i,x}$.

At site $i$ denote the associated spectral projections by $Q_x$. We have $p\sum_x Q_x\le I$. If their combined bases were linearly dependent, we could find one nonzero vector in each of some $h\le q$ ranges, summing to zero. Their span has dimension at most $h-1$. The trace of the sum of projections compressed to that span is at least $h$, forcing
$$
 \left\|\sum_x Q_x\right\|\ge h/(h-1)\ge q/(q-1)>1/p .
$$
This contradiction proves $\sum_x a_{i,x}\le m_i$ and hence perfect feasibility by the integer formula. At equality, take one reader of dimension $q-1$ with the simplex encoding of Section 3, any number of other readers with perfect $q$-letter registers and $r=1$. The first reader precludes perfect service.

### Robustness to small losses of old data

Fix the certain old test $P$ from Section 1. Suppose its failure probability is at most $\delta<1$ for every $x$ on $|u\rangle\langle u|\otimes I_C/r$. Assume local read effects commute with $P$ and restrict there to the designated local measurements. For the converse alone, condition each output on $P$. Its norm is at most $1/[r(1-\delta)]$, so its entropy is at least $\log[r(1-\delta)]$. Its mean errors are at most $e_i/(1-\delta)$ since the error and $P$ commute. The same proof gives
$$
 \log(m/r)\ge\sum_i D_q(e_i/(1-\delta))+\log(1-\delta).
$$
Conditioning here is a bound on the original experiment. It supplies no physical reset.

For the stronger guarantee on every vector, suppose old-test failure is at most $\delta$ and joint read failure at most $\eta$ on every symbol and every promised vector. Then perfect feasibility in $M$ follows whenever $\eta<(1-\delta)/q$. Indeed, projecting the encoded subspace onto $P$ is injective since $\delta<1$. Each unit vector of the projected $r$-space is a normalized projection of some encoded vector. Its joint error is at most $\eta/(1-\delta)$, so the sharp threshold applies. To meet the boundary, augment the $q-1$ dimensional simplex example by a flagged $q$-dimensional space where the symbol is read perfectly. Encode a superposition with weights $1-\delta$ and $\delta$ in the original and flagged spaces and measure block diagonally. The certain old sector test fails with probability $\delta$ and the error is exactly $(1-\delta)/q$.

## 3. How good is almost every state?

Consider one reader with the whole multiplicity space. The following finite comparison exposes a gap even with all measurements allowed.

**Theorem 2.** Write $m=aq+t$, $0\le t<q$. For a known input mixture with descending eigenvalues $\lambda_1,\dots,\lambda_m$, the best mean success over uniform $x$ is
$$
 p_{\rm mix}=\sum_{i=1}^a\lambda_i+\frac tq\lambda_{a+1}.
$$
For the worst symbol and worst vector of $C$ the optimum is instead
$$
 p_{\rm all}=\frac1{\min_{Q_1,\dots,Q_q}\|\sum_x Q_x\|},
$$
where the $Q_x$ range over rank-$r$ orthogonal projections in dimension $m$ with no requirement of mutual orthogonality. In particular
$$
 p_{\rm all}=1\ \ (m\ge qr),\qquad
 p_{\rm all}=\frac{q-1}q\ \ ((q-1)r\le m<qr).
$$

**Proof.** Expand the mixture as $\sum_k(\lambda_k-\lambda_{k+1})\Pi_k$ in nested rank-$k$ projections, with $\lambda_{m+1}=0$. The summed success on the unnormalized $\Pi_k$ is bounded by both $qk$ and $m$ since each rotated projection is at most identity. Summing the minima proves the first bound. To attain it, allocate $q$ orthogonal blocks of size $a$. For symbol $x$ place the top $a$ eigenvectors in block $x$. If $t>0$, put eigenvector $a+1$ in the residual space along $v_x$, the normalized first $t$ entries of column $x$ of the $q$-point Fourier matrix. Use the block projector plus $(t/q)|v_x\rangle\langle v_x|$ as the effect for $x$. The effects sum to identity by Fourier row orthogonality.

For universal success $p$, the compression of effect $E_x$ to the encoded $r$-space must be at least $pI$. Its $r$th largest eigenvalue is at least $p$ by the min-max principle. Hence $E_x\ge pQ_x$ on a top spectral projection and $p\sum Q_x\le I$. Conversely, encode into the ranges of any optimizing projections and add the positive remainder $I-p\sum Q_x$ equally to the effects $pQ_x$.

If $qr>m$, the combined bases are linearly dependent, giving the lower bound $q/(q-1)$ on the norm by the trace argument in Section 2. For $m\ge(q-1)r$, take the $q$ unit vectors of a regular simplex in dimension $q-1$, tensor their lines with an $r$-space, and embed. Their projectors sum to $q/(q-1)$ times the projection onto the used space, attaining the bound in the stated interval. When $qr\le m$ choose disjoint ranges.

For $q=2$ and $m=2r-1$, the uniform mixture on $C$ gives $p_{\rm mix}=1-1/(2r)$ while $p_{\rm all}=1/2$. One missing dimension can separate near certainty from a coin toss. At full disorder $I/m$ both optima equal $1/q$.

## 4. Reversibility and the physical bill

The subspace moves above admit a static implementation. For each $x$ choose principal orthonormal bases $u_i$ and $v_i$ in the input and target spaces with $\langle u_i,v_j\rangle=s_i\delta_{ij}$ and $0\le s_i\le1$ by singular value decomposition. Reflect in the orthogonal complement of the span of the nonzero $u_i-v_i$. These differences are orthogonal and the reflection $R_x$ sends every $u_i$ to $v_i$. With $\hbar=1$ use
$$
 H=\frac{\pi}{2\tau}\sum_x |x\rangle\langle x|\otimes (I-R_x).
$$
Identity on old data is understood. At either $+\tau$ or $-\tau$ this acts by the same controlled reflection. The orbit construction admits real matrices for a real input space. Energy under this Hamiltonian is conserved. The construction allows collective interactions and prescribes a read time. It establishes a storage limit without a claim about the time local interactions need to attain it.

A simple example shows where apparently disordered material can hide room. Keep a uniformly distributed classical sector $j$ and $b$ cells initially equal to $j$, all with alphabet size $q$. Every cell is individually maximally mixed. In each sector the allowed joint rank is one. Given $x$, the commuting local permutations $y_i\mapsto x+j-y_i\pmod q$ write $x$ into all cells, retaining $j$. Each permutation is a reflection and the corresponding Hamiltonians can be summed. This is a star with shared controls. The equality of each old cell with $j$ was available to spend. Protect those equalities too and the allowed output is fixed for each $j$, leaving no readable new symbol.

For a single sector realized on $n$ cells of dimension $d$, the bill is
$$
 n\log d\ \ge\ \log\dim L+\log r+\sum_i D_q(e_i)
$$
for the uniform subspace input. With a growing alphabet of independently possible histories this forces growth in accessible dimension, unless another term can pay. The counting does not decide whether more sites are recruited, correlations are spent, constraints are relaxed or the demand fails. It implies neither creation of physical sites nor a preferred time direction.

The accompanying room.py checks the finite constructions, spectral bounds and examples. The limiting arguments are analytic.
