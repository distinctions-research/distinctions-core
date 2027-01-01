# The first transition at high multiplicity in fixed dimension

*Research draft for the Distinctions project, 16 December 2026. Proposed analytic proof. No claim of priority or machine verification.*

## What the threshold means

A set of $N$ items shares $d$ coordinates. Each item has a reader that returns one on its own item. Charge the $p$th power of the modulus of every response, counting ordered pairs. For small $p$, reusing an orthogonal basis as evenly as possible minimizes the charge. At larger $p$, some configuration can do better. How close to two is the last exponent for which repetition remains optimal?

Fix an integer $d\ge2$, work over $\mathbb R$ or $\mathbb C$, and write
$$
N=qd+r,\qquad q\ge1,\qquad 0<r<d.
$$
Consider two classes of $N\times N$ matrices.

- **Gram matrices.** $A_{ij}=\langle v_i,v_j\rangle$ for unit vectors in $d$ dimensions. In complex coordinates the inner product is conjugate linear in its first argument.
- **Rank-constrained matrices.** $A_{ii}=1$ and $\operatorname{rank} A\le d$. A factorization $A=X^*Y$ allows separate readers and items, the columns of $X$ and $Y$. No symmetry or individual length constraint is imposed.

For either class let
$$
E_p(A)=\sum_{i,j=1}^N |A_{ij}|^p,
\qquad B=(d-r)q^2+r(q+1)^2.
$$
Taking $q$ copies of each of $d-r$ orthogonal directions and $q+1$ copies of each remaining direction gives $E_p=B$ for every $p>0$. Removing the diagonal subtracts $N$ from both sides of every comparison. Let $p^*$ be the largest positive exponent for which the minimum equals $B$, defined separately in each class and field.

**Theorem.** For each fixed $d$, in both classes and over either field,
$$
\boxed{\displaystyle \lim_{q\to\infty} q(2-p^*)=\frac{1}{2\ln 2}.}
$$
The remainder $r$ may vary within $1,\ldots,d-1$. Equivalently, $N(2-p^*)\to d/(2\ln 2)$. In particular, for fixed $\beta>0$ and all sufficiently large $q$,

- if $\beta>1/(2\ln 2)$, repetition minimizes at $p=2-\beta/q$,
- if $\beta<1/(2\ln 2)$, a planar change to two of the repeated directions strictly improves the cost there.

The result concerns the leading term. It leaves open the comparison at the boundary value of $\beta$, the exact threshold at finite multiplicity and the shape of the first competitor in higher dimension. It gives no uniformity as $d$ grows. When $r=0$, repetition minimizes through $p=2$, so the displayed rate does not apply.

The central observation is that almost orthogonal clusters still have an integer constraint. Assign each vector to a random basis direction, using its squared coordinates as probabilities. The sum of the variances of the resulting counts bounds the possible gain over integer multiplicities. The entropy cost of the same uncertainty limits how early that gain can matter.

## 1. Existence of the threshold and a common competitor

The Gram class is compact and all its entries have modulus at most one. For the larger class, each $E_p$ attains a minimum because the constraints are closed and the sublevel sets are bounded. We use the following reduction from section 01 of the campaign manuscript *When does it pay to repeat a direction?*

**Bound on a minimizing matrix.** Scale row $i$ by $e^t$ and column $i$ by $e^{-t}$. At a minimum the derivative at zero vanishes, so the row and column sums of $p$th powers of moduli agree at $i$. Write $s_i$ for this common sum. For $i\ne j$ and $a=|A_{ij}|^p>0$, replace column $i$ by column $j$ divided by $A_{ij}$. This preserves the diagonal and cannot increase rank, so $s_i\le s_j/a$. Replacing row $j$ by row $i$ divided by the same entry gives $s_j\le s_i/a$. Hence $a\le1$. This argument works over either field even for $p<1$, since each scaled modulus power is a constant times an exponential.

Thus the minimum in either class is nonincreasing in $p$. Indeed one can evaluate a minimizer at a larger exponent. The set of exponents giving minimum $B$ is relatively closed in $(0,\infty)$ by pointwise continuity of every competitor's cost.

For completeness it contains $p=1$. Work at a rank-constrained minimizer for that exponent, and let $P$ project orthogonally onto its column space. Put $s_i=\sum_j |A_{ji}|=a+u$ with $a$ integral and $0\le u<1$. Since each modulus is at most one,
$$
1\le P_{ii}\sum_j |A_{ji}|^2\le P_{ii}(a+u^2).
$$
The first inequality is Cauchy–Schwarz on $Pe_i,Ae_i$. For the second, transferring mass between two fractional moduli toward zero and one increases the sum of squares. Now
$$
P_{ii}\ge\frac{1}{a+u^2}\ge\frac{2q+1-s_i}{q(q+1)}.
$$
Outside $[q,q+1]$ use $1/s_i$ and $(s_i-q)(s_i-q-1)\ge0$. Inside the interval the comparison reduces to $u(1-u)(q-u)\ge0$, with the right endpoint direct. Summing gives $E_1\ge(2q+1)N-q(q+1)d=B$, as required.

For a strict improvement, choose a pair of axes carrying $q$ and $q+1$ copies. In their plane replace the $2q+1$ vectors by one copy of $(1,0)$ and $q$ copies of each of
$$
(b,\pm\sqrt{1-b^2}),\qquad c=\frac{1}{2q},\qquad b=\sqrt{\frac{1-c}{2}}.
$$
All responses to untouched axes stay zero. The absolute inner product across the two groups is $c$, and each group has absolute inner product $b$ with the singleton. The changed energy minus the original is
$$
2q^2 c^p+4q\left(\frac{1-c}{2}\right)^{p/2}-2q.
$$
It is $-1/2$ at $p=2$, so the interval of optimality is $(0,p^*]$ with $1\le p^*<2$. At $p=2-\beta/q$ the first term is $1/2+o(1)$ and the second is $2q-1+\beta\ln2+o(1)$. This proves the strict improvement for $\beta<1/(2\ln2)$. The construction uses only real Gram matrices. A strict improvement at this exponent means $q(2-p^*)>\beta$, which gives the lower limit bound as $\beta$ approaches $1/(2\ln2)$ from below.

## 2. An integer bound and an entropy bound

For the reverse direction fix $\beta>1/(2\ln2)$ and suppose, along some sequence $q\to\infty$, that a minimizing matrix $A$ strictly improves on $B$ at $p=2-\beta/q$. All estimates below are along this sequence. Constants may depend on $d$ and $\beta$. All matrix norms with subscript $F$ are Frobenius norms.

Set
$$
h(z)=-z\ln z,\quad h(0)=0,\quad
H(A)=\sum_{i,j}h(|A_{ij}|^2),\qquad
\Delta_A=B-\|A\|_F^2.
$$
By the modulus bound, every term in $H(A)$ is nonnegative. The tangent inequality $z^{1-\beta/(2q)}\ge z+(\beta/(2q))h(z)$ gives
$$
0<\Delta_A,\qquad H(A)<\frac{2q}{\beta}\Delta_A. \tag{1}
$$

First read the proof for Gram matrices by setting $G=A$. For the larger class we will use a Gram matrix $G$ of $N$ unit vectors $v_i$ in $d$ dimensions such that
$$
\Delta_G=B-\|G\|_F^2\ge\Delta_A,\qquad
\|A-G\|_F^2\le2(\Delta_G-\Delta_A). \tag{2}
$$
The construction and the two entropy comparisons required for this extension appear in section 4.

For $T=\sum_i v_i v_i^*$ we have $\|G\|_F^2=\operatorname{tr}T^2$. Since $B=N^2/d+r(1-r/d)$ and $\operatorname{tr}T=N$,
$$
0<\Delta_G=r(1-r/d)-\|T-(N/d)\mathrm{Id}_d\|_F^2\le d/4. \tag{3}
$$
In any orthonormal basis $e_1,\ldots,e_d$, let
$$
w_{ij}=|\langle v_i,e_j\rangle|^2,\qquad
I_i=1-\sum_{j=1}^d w_{ij}^2,\qquad I=\sum_i I_i.
$$
Each row $w_i$ is a probability vector. Assign vector $i$ independently to one basis direction with these probabilities. The integer occupancies $Z_j$ have $\sum_j Z_j^2\ge B$ in every outcome, since moving a unit between counts differing by at least two decreases the sum of squares. Taking expectations gives
$$
B\le\mathbb E\sum_j Z_j^2
 =\sum_j\langle e_j,Te_j\rangle^2+I
 \le\operatorname{tr}T^2+I.
$$
Consequently
$$
0<\Delta_A\le\Delta_G\le I. \tag{4}
$$

We will also use the entropy inequality for probability vectors
$$
\mathcal H(w)=-\sum_j w_j\ln w_j
 \ge 2\ln 2\left(1-\sum_j w_j^2\right). \tag{5}
$$
For two entries the bound is $\mathcal H(t,1-t)\ge4\ln2\,t(1-t)$. With $x=2t-1$ the difference $\ln2-\mathcal H(t,1-t)$ equals
$\sum_{k\ge1}x^{2k}/(2k(2k-1))$, obtained by integrating the log series. The coefficients sum to $\ln2$ by continuity at $x=1$, so the difference is at most $x^2\ln2$. Merging any two entries $a,b$ of sum $s>0$ reduces entropy by $s\mathcal H(a/s,b/s)\ge4\ln2\,ab/s\ge4\ln2\,ab$. The quantity $1-\sum_j w_j^2$ falls by $2ab$. Merge down to a single entry to prove (5).

## 3. Choosing coordinates and counting the entropy

We show there is a basis for which the Gram entropy is at least
$$
H(G)\ge q(4\ln2-o(1))I. \tag{6}
$$
The argument keeps track of the pairs used in (6), since the extension to different readers and items requires control on exactly those pairs.

**The limiting axes.** Equations (1)–(3) imply $H(G)=O(q)$. Indeed $x\mapsto h(x^2)$ is Lipschitz on $[0,1]$, including at zero, so
$$
|H(G)-H(A)|\le C N\|G-A\|_F=O(q).
$$
Pass to a weakly convergent subsequence of empirical probability measures on the compact unit sphere. By (3) the limiting measure has second moment $\mathrm{Id}_d/d$. Its integral of $h(|\langle v,u\rangle|^2)$ over two independent draws vanishes, by continuity and $H(G)/N^2\to0$. Hence any two points of its support lie on the same line or on orthogonal lines. Otherwise two open neighborhoods of positive mass would give a positive integral. The second moment now forces exactly $d$ orthogonal lines with mass $1/d$ each. Write $f_1,\ldots,f_d$ for unit representatives.

Measure distance to a line by $D(v,f)=\min_{|\lambda|=1}\|v-\lambda f\|$, using signs in the real case and phases in the complex case. Put
$$
\rho=\frac{1}{N}\sum_i\min_j D(v_i,f_j),\quad
\epsilon=\max(\rho^{1/5},q^{-1/4}),\quad \eta=\epsilon^3.
$$
Then $\rho\to0$ and $\epsilon\to0$. Let $C_j$ be the indices at distance at most $\eta$ from line $j$, and $B_j$ those at distance at most $\epsilon$. Call $C=\bigcup_j C_j$ the inner set, $\mathcal B=\bigcup_j B_j$ the bulk and $\mathcal O$ its complement. For large $q$ different bulk balls are disjoint. Each $C_j$ and $B_j$ contains $q+o(q)$ indices. Indeed fixed small neighborhoods of each line have asymptotic fraction $1/d$, and the fraction outside all inner balls is at most $\rho/\eta\le\epsilon^2$. These are sets of indices, so copies count separately.

**Adapting the basis to the bulk.** Use ordered pairs throughout. Define
$$
\mathcal P=\bigcup_{j\ne k} B_j\times B_k,\qquad
U=\sum_{(i,l)\in\mathcal P}|G_{il}|^2.
$$
For every such pair $|G_{il}|\le2\epsilon$ by orthogonality of the limiting lines. Independently draw one index $a_j$ uniformly from each $C_j$. For $i\in B_j$ put $j(i)=j$. The expected values of
$$
\sum_{i\in\mathcal B}\sum_{k\ne j(i)}|G_{i,a_k}|^2
\quad\text{and}\quad
\sum_{j\ne k}|G_{a_j,a_k}|^2
$$
are respectively $O(U/q)$ and $O(U/q^2)$. This follows by averaging over the inner sets, whose cross pairs are included in $\mathcal P$. Choose one realization satisfying both estimates by minimizing the first sum plus $q$ times the second.

Let $W$ have these $d$ representatives as columns, with phases chosen to lie within $\eta$ of the corresponding $f_j$. It is invertible for large $q$. Write $E$ for its orthogonal or unitary polar factor, with columns $e_j$. The singular values $\sigma$ obey $(\sigma-1)^2\le(\sigma^2-1)^2$, hence
$$
\|W-E\|_F^2\le\|W^*W-\mathrm{Id}_d\|_F^2=O(U/q^2).
$$
Also $\|e_j-f_j\|=O_d(\eta)$ because $W$ is within $O_d(\eta)$ of the limiting orthonormal basis and the polar factor is a nearest orthonormal basis in Frobenius norm. The phases used in this choice leave all moduli unchanged.

Use this basis in (4). With $I_{\mathcal B}=\sum_{i\in\mathcal B} I_i$, we obtain
$$
I_{\mathcal B}\le2\sum_{i\in\mathcal B}\sum_{k\ne j(i)}w_{ik}
\le K_d U/q. \tag{7}
$$
Indeed $1-\sum_k w_{ik}^2\le2(1-w_{i,j(i)})$. Bounding each wrong coordinate by its representative overlap plus the displacement of that representative, squaring and summing, costs at most twice the first selected sum plus $2N\|W-E\|_F^2$. Thus $K_d$ can be fixed along the subsequence. The contribution of $\mathcal P$ to $H(G)$ is at least $U\ln(1/(4\epsilon^2))$. In particular it eventually exceeds $4q\ln2\, I_{\mathcal B}$ whenever $I_{\mathcal B}>0$.

**Outliers.** Each $i\in\mathcal O$ has distance at least $\epsilon-O_d(\eta)$ from every $e_j$ line. Since $D(v,e)^2=2(1-|\langle v,e\rangle|)$,
$$
I_i\ge1-\max_j w_{ij}\ge c\epsilon^2 \tag{8}
$$
for a fixed $c>0$ and all large $q$. For every $l\in C_j$ we have $\bigl||G_{il}|^2-w_{ij}\bigr|=O_d(\eta)$. The continuity modulus of $h$ on $[0,1]$ is $O(\eta |\ln\eta|)$ for displacements $O_d(\eta)$, by integrating its derivative. This is $o(\epsilon^2)$. Uniformly in $i\in\mathcal O$,
$$
\sum_{l\in C}h(|G_{il}|^2)
\ge (1-o(1))q\mathcal H(w_i)-q\,o(\epsilon^2)
\ge q(2\ln 2-o(1))I_i
$$
by (5) and (8).

The ordered pair set
$$
\mathcal Q=(\mathcal O\times C)\cup(C\times\mathcal O)
$$
is disjoint from $\mathcal P$ because each pair in $\mathcal Q$ has one index outside the bulk. Its two parts are disjoint and have equal Gram entropy. Thus $\mathcal Q$ contributes at least $q(4\ln2-o(1)) I_{\mathcal O}$, where $I_{\mathcal O}=I-I_{\mathcal B}$. All unused pairs contribute nonnegative entropy. This proves (6), including the case of no outliers.

For Gram matrices $G=A$, (6) contradicts (1) and (4), since $2/\beta<4\ln2$ and $I>0$. This proves the theorem in the Gram class.

## 4. Extension to arbitrary rank-constrained matrices

Two details remain when rows and columns can use different vectors. The first supplies (2). The second transfers the entropy lower bound at the potentially small scale $qI$.

**Constructing the comparison Gram matrix.** Let $P$ again project orthogonally onto the column space of $A$, and put $t_i=P_{ii}>0$. Positivity follows from $1=\langle Pe_i,Ae_i\rangle$, where $e_i$ here denotes a standard coordinate vector in the ambient $N$-space. Set
$$
G_{ij}=\frac{P_{ij}}{\sqrt{t_i t_j}},\qquad
A^0_{ij}=\frac{P_{ij}}{t_j}.
$$
Then $G$ is the Gram matrix of $Pe_i/\sqrt{t_i}$ in dimension at most $d$. Column $j$ of $A-A^0$ lies in the range of $P$ and has $j$th entry zero. It is therefore orthogonal to $Pe_j$. Hence
$$
\|A-A^0\|_F^2=\|A\|_F^2-\|A^0\|_F^2,
\qquad \|A^0\|_F^2=\sum_j 1/t_j.
$$
For $x=t_i/t_j>0$,
$$
(\sqrt{x}-1)^2+(1/\sqrt{x}-1)^2\le x+1/x-2.
$$
Multiply by $|G_{ij}|^2$ and sum over $i<j$, using $|G_{ji}|=|G_{ij}|$ and $A^0_{ij}=\sqrt{x}\,G_{ij}$. This gives
$$
\|A^0-G\|_F^2\le\|A^0\|_F^2-\|G\|_F^2.
$$
Combining both estimates by the squared triangle inequality proves (2).

**Transferring the entropy.** Keep the Gram basis and pair sets constructed in section 3. By (2) and (4), $\|A-G\|_F^2\le2I$. If $m=|\mathcal O|$, equation (8) gives $m\le I/(c\epsilon^2)$. The Lipschitz bound for $h(x^2)$ and Cauchy–Schwarz on the at most $2mN$ ordered pairs of $\mathcal Q$ bound the total error there by
$$
O(\sqrt{mNI})=O_d(\sqrt q\,I/\epsilon)=o(qI).
$$
Here we used $\epsilon\ge q^{-1/4}$. We compare both orientations together because $A$ can be asymmetric.

For $(i,l)\in\mathcal P$, the following bound holds for all large $q$,
$$
h(|A_{il}|^2)
\ge\ln(1/\epsilon)\left(\tfrac12|G_{il}|^2-|A_{il}-G_{il}|^2\right).
$$
If $|A_{il}|\le\sqrt\epsilon$, use $h(|A_{il}|^2)\ge\ln(1/\epsilon)|A_{il}|^2$ and the squared triangle inequality. Otherwise $|G_{il}|\le2\epsilon$ makes the right side nonpositive. Summing and using (7) gives a contribution to $H(A)$ of at least
$$
\ln(1/\epsilon)\left(\frac{q I_{\mathcal B}}{2K_d}-2I\right)
\ge 4q\ln2\, I_{\mathcal B}-o(qI),
$$
since $\ln(1/\epsilon)\to\infty$ but $\ln(1/\epsilon)\le(\ln q)/4$.

Combining the two disjoint sets now gives $H(A)\ge q(4\ln2-o(1))I$, contradicting (1) and (4) exactly as in the Gram case. Thus every fixed $\beta>1/(2\ln2)$ eventually satisfies $q(2-p^*)\le\beta$. This finishes the proof. $\square$

## Relation to the other results

The supplied manuscript `research/sources/first-transition.typ` gives a rank bound and the planar asymptotics. Its two-axis construction gives one side of the present result. The reverse bound above uses integer occupancies in an adapted basis and separate estimates for the bulk and outliers. The projection comparison extends that reasoning to different readers and items.

The companion result on spheres studies $((1+x\cdot y)/2)^{p/2}$. Its planar and ordinary sphere cases correspond to the real and complex two-dimensional Gram problems, respectively. In those cases the two rates agree because $N=2q+1$. In dimensions $d>2$, the present Gram cost is the ordinary projective overlap $|\langle v_i,v_j\rangle|^p$. The sphere theorem has stronger conclusions on monotonicity and optimizer shape in its own setting.

Ben-Av et al., Conjecture 3.3 concerns real planar lines. Glazyrin and Park, Conjecture 5.1 concerns the range of exponents where repeated bases minimize frame energy. The fixed-dimension limit proved here leaves exact universality across dimensions at each finite multiplicity unresolved. A natural next question is whether one can replace the compactness step with quantitative estimates that remain effective when the number of available coordinates also grows.
