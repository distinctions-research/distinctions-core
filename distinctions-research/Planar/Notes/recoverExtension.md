# How many comparison lists determine the hidden rows?

*Mathematical follow-up to Distinctions, notes 232–233 and 271–276. Research draft with finite checks. The proposed extension needs independent review. No priority claim.*

## The result in ordinary language

Suppose each question divides a population into equal halves. Every balanced division occurs once, ignoring which half is called “yes.” A pair is reported exactly when all four combinations of answers occur equally often. The full construction has exponentially many questions. Each reported pair conveys the same four counts.

Pick a few question names at random and reveal their entire partner lists. A list gives the names of all partners, so omissions also carry information. We know neither the people in each half nor an orientation for any chosen question.

The proposed result is a sharp threshold. For $N$ people it takes asymptotically

$$
\sqrt{\pi/8}\,(\log 2)\,N^{3/2}
$$

random **lists** to recover the design, up to permuting people and reversing individual answers. Each list still has exponential size. This result gives no comparable bound for individually sampled comparison bits. Convergence can be slow.

Two tasks arise. First recover the meanings of the sampled questions. Then assign every remaining question by its relationships to them. At the transition, the first task succeeds with high probability. The last obstruction to the second is a pair of questions with identical observed patterns.

## Setup and proposed theorem

Let $N=2h$ with $h$ even, tending to infinity. A division $[X]$ identifies an $h$-subset $X$ of $[2h]$ with its complement. Write $V$ for the divisions. Graph $G$ joins $[X]$ and $[Y]$ when $|X\cap Y|=h/2$. Its order, degree and density parameter are

$$
v=\tfrac12{2h\choose h},\qquad D=\tfrac12{h\choose h/2}^2,\qquad p=D/v.
$$

A hidden bijection takes $v$ known question names to $V$. We observe the names of $r$ independent uniformly sampled questions $Z_1,\ldots,Z_r$ and the complete neighbor list of each, in the same question names. Duplicates are allowed. The signature of a question $x$ is $(\mathbf 1_{x\sim_G Z_i})_{i=1}^r$, including zero on a self-comparison. Let $C$ count unordered pairs with identical signatures. Logs are natural.

**Theorem.** If $rp-\log v\to t\in\mathbb R$, then

$$
C\ \Longrightarrow\ \operatorname{Poisson}(\mu(t)),\qquad
\mu(t)=\tfrac12\exp\!\left(-2t+\frac{32\log 2}{3\pi}\right).
$$

The probability that the observations determine the bijection up to a common permutation of the $2h$ people tends to $\exp(-\mu(t))$. A randomized algorithm polynomial in $v$ recovers the sampled divisions up to that common permutation with probability $1-o(1)$. For fixed $t$, conditional on $C=0$, it recovers the entire bijection with probability $1-o(1)$.

The same assertions hold for uniform sampling without replacement, by coupling since $r^2/v=o(1)$. By monotonicity the probability of unique recovery tends to one for $rp-\log v\to+\infty$ and to zero for $rp-\log v\to-\infty$. This leaves open whether deliberately designed samples use fewer lists.

## 1. Geometry of a single probe

The exchange distance is $k(x,y)=h-\max(|X\cap Y|,h-|X\cap Y|)$. This is graph distance in the single-exchange graph $J$, since one can orient the target for the shorter path. Conditional on $Z$ being perpendicular to $x$, let $c_k$ be the probability it is also perpendicular to $y$ at distance $k$. The shell size $n_k$ and probability are

$$
 n_k=\frac{{h\choose k}^2}{1+\mathbf 1_{2k=h}},\qquad
 c_k=\sum_{j=0}^k\left(\frac{{h/2\choose j}{h/2\choose k-j}}{{h\choose k}}\right)^2 .
$$

Indeed a partner of $x$ samples half of each side independently. The numbers selected among the $k$ removed and $k$ added positions must agree. The displayed probabilities are the corresponding hypergeometric law. In particular $c_1=1/2$.

For fixed $k$, $c_k\to4^{-k}{2k\choose k}$, decreasing from $3/8$ at $k=2$. Uniformly for $1\le k\le h/2$ one has $c_k=O(k^{-1/2})$. The sum of squares is at most the largest mass, attained at $j=\lfloor k/2\rfloor$ by the successive ratios. Stirling’s two-sided bounds give that mass at most a constant times $[k(1-k/h)]^{-1/2}$. For example, use $\binom{a}{b}\asymp \exp(aH(b/a))/\sqrt{b(1-b/a)}$ for $1\le b<a$, where $H(u)=-u\log u-(1-u)\log(1-u)$. Concavity bounds the numerator exponents by the denominator exponent. The case $k=1$ is direct. Thus for all sufficiently large $h$, $c_k\le 0.40$ for every $k\ge2$. Two distinct full partner lists differ on at least $D$ positions for large $h$.

These formulas give an exact finite diagnostic under independent sampling,

$$
\mathbb E C=\frac v2\sum_{k=1}^{h/2}n_k\,[1-2p(1-c_k)]^r.
$$

## 2. Joint probabilities for a fixed number of divisions

Choose orientations for $s$ divisions, $s$ fixed, and let $R$ be the normalized Gram matrix of their sign columns, with diagonal one. Let $\rho$ be the largest absolute off-diagonal entry, taken as zero for $s=1$. For a pair $|R_{ij}|=1-2k(i,j)/h$.

If each of the $2^s$ membership patterns occurs on at least $aN$ people for fixed $a>0$, then

$$
\Pr(Z\text{ perpendicular to all }s)
=p^s(\det R)^{-1/2}\,(1+O_{s,a}(N^{-1})).
\tag{1}
$$

Choose the rows of the positive side of $Z$ by independent fair bits, conditioning their sum to be $h$. For each person $i$ let $b_i$ consist of a leading one followed by its $s$ membership bits in the given divisions. The joint requirement before conditioning asks for the random sum of the $b_i$ to equal its integral mean. With $d=s+1$ and $M=N^{-1}\sum_i b_i b_i^\top$, Fourier inversion gives the central probability

$$
(2\pi)^{-d}\int_{[-\pi,\pi]^d}\prod_i \cos(\theta^\top b_i/2)\,d\theta
=\left(\frac{2}{\pi N}\right)^{d/2}(\det M)^{-1/2}(1+O_{s,a}(N^{-1})).
$$

For the error term, the patterns with all bits zero and with a single bit one span the integer lattice after the leading one is appended. Away from zero their cosine product has modulus uniformly below one, and each occurs at least $aN$ times. Near zero $M$ is uniformly positive definite and the log product is $-N\theta^\top M\theta/8+O_s(N\|\theta\|^4)$. Restricting to $\|\theta\|\le N^{-2/5}$, scaling by $\sqrt N$, and integrating the error against a Gaussian gives relative error $O(N^{-1})$. The remainder of the neighborhood is bounded by a Gaussian tail. The Schur complement of the leading one in $M$ is $R/4$. Divide by the same central probability for $d=1$ and use $p=\sqrt{8/(\pi N)}(1+O(N^{-1}))$ from Stirling. This proves (1).

Consequently (1) equals $p^s(1+O_{s,a}(N^{-1}+\rho^2))$ when $\rho$ is small, by expanding the determinant around the identity with fixed diagonal. For pairs at distance at least $\delta h$, fixed $\delta>0$, the same bound holds uniformly over all such pairs, since $\det R=1-\rho^2$ stays bounded away from zero and all four cells have at least $\delta h$ people.

## 3. The collision law

Write $L=\log v$. Throughout this proof $rp=L+t+o(1)$, $p\sim2/\sqrt{\pi h}$, $L\sim2h\log 2$. Then $rp^2=\Theta(\sqrt h)$, $rp^3\to 8\log 2/\pi$, and $rp^4=o(1)$.

**Discard close collisions.** The expected number for $k=1$ is at most $(v h^2/2)\exp(-rp-rp^2/2)=o(1)$. For $2\le k<\delta h$ with $\delta$ sufficiently small, $\sum n_k\le v^{0.1}$ by the entropy bound on binomial coefficients. Each pair collides with probability at most $\exp(-1.2rp)$. For $\delta h\le k<h/4$, $c_k=O(h^{-1/2})$, so each probability is $v^{-2+o(1)}$ and the sum of shell sizes is at most $v^{H(1/4)/\log 2+o(1)}$ with exponent below one. Altogether the expected number discarded is $o(1)$. These estimates also hold with $r-1$ probes.

Let $C_*$ count only collisions at distance at least $h/4$. To find its $j$th factorial moment, expand over ordered $j$-tuples of distinct unordered pairs. Each pattern is a graph on $l\le 2j$ distinct divisions with $b$ connected components and no isolated vertices. To contribute, each probe must give the same bit throughout each component. Call this single-probe probability $Q$.

**Control close cross-pairs.** Some vertices belonging to different pairs may be close. Form clusters by joining all distances below $\delta h$ and taking connected components. Choose $\delta$ afresh, depending on $j$, so $2j\delta<1/4$. No edge of the factorial-moment pattern lies within a cluster. Write $g$ for the number of clusters and $u$ for the number of nonsingletons. The number of assignments with a given cluster pattern is $O_j(v^{g+1/4})$. To see this, choose one root per cluster freely and follow a spanning tree. Choose $\delta$ so each remaining vertex has at most $v^{1/(8j)}$ possible close neighbors.

A probe hits a singleton cluster with probability $p$ and a nonsingleton with probability at least $3p/2$, by the two-list bound. Hitting two different clusters has probability $O_{j,\delta}(p^2)$ by (1) for pairs. A probe hitting exactly one cluster violates an equality. Therefore $Q\le 1-(g+u/2)p+O_{j,\delta}(p^2)$. For $u\ge1$, multiplication by the count of assignments gives total contribution at most $O_j(v^{1/4-u/2+o(1)})=o(1)$.

**Control all other exceptional tuples.** Now all pair distances are at least $\delta h$. The probability of hitting no vertices is at most $1-lp+\sum_{i<k}\Pr(i,k\text{ both hit})$. If any vertex is hit and the required equalities hold, a fixed chosen pair in at least one component must be hit. Use one such pair per component and (1) to get

$$
\log Q \le -lp+(b-l/2)p^2+
O_{j,\delta}\big(p^2(\rho^2+h^{-1})+p^3\big).
$$

Since $b\le l/2$, this gives $v^l Q^r\le \exp(O_{j,\delta}(1+\sqrt h\,\rho^2))$.

For counting, draw $l$ uniform divisions independently and orient them by independent fair coins. The proportion with $\rho\ge x$ is at most $O_j(h^{O_j(1)}\exp(-c h x^2))$ for some $c>0$. The proportion having any pattern of frequency below $2^{-l-1}$ is $O_j(h^{O_j(1)}\exp(-c_j h))$. Indeed first generate iid signs on the $N\times l$ array, use bounded-sum concentration for each pair product or pattern indicator, then condition on each column being balanced, an event of probability $\Theta_j(h^{-l/2})$. Both bad properties are invariant under orientation. For $\rho>h^{-1/3}$, sum the preceding bound for $v^lQ^r$ over the at most $h+1$ possible values of $\rho$ using the corresponding tail bounds. The exponent $-c h\rho^2$ dominates $O(\sqrt h\rho^2)$ and the polynomial factors. For bad pattern frequencies use the second tail bound. Thus all these exceptional assignments together contribute $o(1)$.

**Typical tuples.** For the remaining assignments, (1) holds for every subset of the $l$ target columns and $\rho\le h^{-1/3}$. Expand the indicator of satisfying the required equalities as a multilinear polynomial in the $l$ hit bits. A constant number of terms occur. The constant and singleton means are exact. Every higher joint hit probability differs from its independent Bernoulli counterpart by $O_j(p^2(h^{-1}+h^{-2/3}))=o(1/r)$. Hence uniformly

$$
Q^r=(1+o(1))\prod_{B}((1-p)^{|B|}+p^{|B|})^r,
$$

where $B$ runs over the components. For $|B|=s\ge3$ the log of the bracket is $-sp-sp^2/2+O_j(p^3)$. Such components contribute $o(1)$ even after counting the $O_j(v^l)$ assignments, since $rp^2\to\infty$. For a two-vertex component,

$$
\log(1-2p+2p^2)=-2p+\tfrac43p^3+O(p^4).
$$

Only $j$ disjoint edges survive. There are $(1+o(1))v^{2j}/2^j$ typical ordered assignments of their unordered endpoints. We obtain

$$
\mathbb E(C_*)_j\to
\left[\tfrac12 e^{-2t+32\log 2/(3\pi)}\right]^j.
$$

The factorial-moment criterion for the Poisson law finishes the proof for $C_*$. The discarded pairs occur with probability $o(1)$, giving the same limit for $C$. The first-moment calculation also gives $\mathbb E C\to\mu(t)$, unchanged if one probe is removed. A union bound on each pair and the index where one of its endpoints was sampled shows that the expected number of collisions involving probes is at most $(2r/v)\mathbb E C_{r-1}=o(1)$.

## 4. Decoding without knowing the sampled divisions

The collision calculation would suffice if the sampled columns were labeled by their actual halves. To recover those labels as well, first construct an approximate copy $\widehat J$ of the single-exchange graph from the signatures. Join distinct names whenever their number of common ones is at least $0.45rp$.

For a true exchange the count is binomial with mean $0.5rp$. For other pairs its mean is $c_krp$. For each fixed $k\ge2$ the error probability is $\exp(-\Omega(h))$ by the gap in section 1. The same holds for missing a real exchange. Choose an absolute $K$ so large that for all $k\ge K$ the binomial upper tail bound

$$
\left(e c_k/0.45\right)^{0.45rp}\le v^{-3}
$$

holds, using $c_k=O(k^{-1/2})$. There are only polynomially many neighbors per name at the finitely many distances below $K$. A union bound gives probability $\exp(-\Omega(h))$ that any entry in a particular name’s adjacency list in $\widehat J$ is wrong. A center is called bad if this happens to it or any of its $h^2$ true neighbors. Its probability of being bad is still $\exp(-\Omega(h))$.

**How a label propagates.** In the closed exchange neighborhood of a good center $[X]$, its neighbors form an $h\times h$ grid. Removing $i\in X$ and adding $j\notin X$ labels one cell. Adjacency within the grid means sharing a row or column. Two changes cannot fold to one for $h\ge6$. Its rows and columns are the maximal cliques, so any grid labeling differs by permutations of the two axes or a transpose. These are precisely the effects of permuting the original $2h$ people while preserving the central division. The grid can be labeled by choosing one cell, splitting its neighbors into the two cliques, and filling the remaining cells from their intersections.

If the labeling at one center is known, the grid at an adjacent good center has two labeled axes, crossing at the previous center. They are the previous center and all common neighbors of the two centers. The other cells are uniquely determined by which two axis cells they touch. Thus an entire closed-grid labeling can be transported edge by edge using only $\widehat J$. If a local test fails, mark that path as failed.

**Avoid requiring a perfect graph.** Choose a uniformly random root name and a uniformly random labeling of its grid by the canonical grid of one fixed division. For every canonical target division fix a shortest path from that fixed division in the canonical graph $J$, using no observed data. Follow each path separately, mapping each next cell to an observed name by the current grid labeling. This proposes one name per canonical division, allowing failures and duplications.

To justify the randomness, couple the root and initial map with a uniformly random permutation of the people, independent of the probes. The root image is uniform. Conditional on a good root, the induced map on its grid has exactly the chosen uniform law, by the grid symmetries. Each fixed canonical path therefore has a uniformly random image at each step before conditioning on success. The expected fraction of paths touching any bad center is bounded by $(1+h/2)\exp(-\Omega(h))$. Where no bad center was touched, the proposed name is correct under this common permutation. By Markov’s inequality, with probability $1-o(1)$ fewer than $D/2$ of the $v$ proposed names are wrong or missing, since $D/v=p=\Theta(h^{-1/2})$.

For each sampled name, put its reported list in canonical order using the proposed names. Use any bit for a missing name. Fewer than $D/2$ entries can be wrong. Compare to all true lists in the canonical design. Since any two distinct lists differ on at least $D$ positions, the unique nearest list recovers the sampled division. This works for all probes simultaneously. Now generate the signature of each canonical division against the decoded probes. If $C=0$, dictionary lookup gives the unique name of each. Every step takes polynomial time in $v$. The estimates are asymptotic and the constants in the local neighborhood test can be large.

**Why algorithmic success implies identifiability here.** For the argument only, give the hidden bijection a uniform prior. Conditional on the observations all consistent bijections are equally likely, and every orbit under person permutations has the same size because the action on bijections has a common kernel. When $C=0$ and more than one orbit remains, any decoder succeeds with conditional probability at most $1/2$. Thus such ambiguity has probability $o(1)$ by the previous algorithm. By invariance under renaming questions this probability is identical for every fixed hidden bijection.

Conversely, a colliding pair outside the sample can be transposed without changing any sampled list. This changes the full design, since the two lists differ on at least $D>2$ positions and only two positions are swapped. It cannot be a common permutation of the people. Collisions involving probes have probability $o(1)$. This proves the claimed recovery law.

## 5. Independent checks and next problems

The accompanying Python script check_landmarks.py uses only the standard library. It calculates the shell multiplicities and intersection counts as integers and evaluates the expected collision count in floating point. It also estimates the mean by simulation and checks transport from a single correctly labeled grid on the complete exchange graph. It does not test the full asymptotic decoder end to end.

| People $N$ | Lists $r$ nearest $L/p$ | Expected colliding pairs | Ratio to limiting formula at actual $rp-L$ |
|---:|---:|---:|---:|
| 12 | 14 | 9.853 | 1.612 |
| 16 | 23 | 13.145 | 2.436 |
| 32 | 71 | 15.391 | 3.195 |
| 128 | 609 | 10.435 | 2.065 |
| 512 | 4,982 | 6.931 | 1.271 |
| 4,096 | 113,683 | 5.869 | 1.089 |

At 12 people the measured mean was 10.003 over 3,000 draws, with standard error 0.171. At 16 it was 12.655 over 600 draws, standard error 0.288. The transport check recovered all 462 closed grids on twelve people. For small designs the exact shell formula is much more useful than extrapolating the limit.

**A gap for designed queries.** With labeled landmarks, a uniformly selected division has a signature whose every bit has mean $p$. If all signatures differ, entropy subadditivity forces $rH(p)\ge \log v$. For the unknown bijection it suffices for this lower bound to require distinct signatures outside the probe set. A collision there allows a transposition. With at most $r$ probes, the conditional entropy of the division given its signature is at most $H(r/v)+(r/v)\log v$ for $r/v\le1/2$, by also revealing whether the division was sampled. Subtract this correction from $\log v$ in the bound. This gives a lower bound of order $N^{3/2}/\log N$. The random upper bound leaves a logarithmic gap. Can deliberate choices close it? Can partial individual lists achieve the same recovery under entry noise or missing question names?

**Link to learning.** The proof separates finding a common coordinate system from distinguishing objects in it. A few local mistakes can be tolerated while learning that coordinate system. A single remaining exact collision still prevents identifying two objects individually. In an empirical model these are two different metrics. One can estimate the stability of recovered coordinates across independent probes and separately measure how often distinct held-out entities receive the same signature.

## Related work and scope

The archive supplies the construction and the common-neighbor identity. Its adversarial error model concerns a different observation process. The new observation process samples complete lists and loses almost every other list. The proof uses concentration, Fourier inversion, counting via factorial moments and the geometry of the exchange graph.

- Resolving sets for Johnson and Kneser graphs studies landmarks observed through distances. Here each observed bit is membership in a particular open neighborhood.
- Metric dimension for random graphs gives related random collision and separation techniques. Here the graph is fixed and the sampled probes are random.
- On full-separating sets and related codes in graphs discusses closely related notions of separation. Our signatures may contain one zero vector. We require no domination property.

A focused search did not establish whether these exact asymptotics or the unlabeled decoder have appeared elsewhere. The result should be treated as a candidate theorem pending independent review.
