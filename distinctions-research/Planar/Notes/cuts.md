# When can a vector beat a binary distinction?

*Research note, 16 December 2026. The cycle calculation and its consequences below are analytic arguments. They have not been checked in Lean. No priority claim is intended.*

A pair report asks whether two objects should give the same answer or different answers. A single binary distinction must satisfy all these reports with the same assignment of signs. Giving each object a unit vector allows intermediate disagreements. How expensive must those disagreements be to preserve the best binary cost?

The answer depends sharply on the structure of the reports. On a complete graph of odd order with every pair requesting different answers, the first gap approaches exponent $2$ as the graph grows, by the companion sphere argument. On an odd cycle it approaches $1$. For any planar graph, even with mixed requests, the longest inconsistent cycle controls the threshold that works for **every choice of edge weights**.

## 1. The objective and the universal threshold

Let $G=(V,E)$ be a finite simple graph with weights $w_e\ge0$. Each edge $e=ij$ has a prescription $\sigma_e\in\{+1,-1\}$, where $+1$ requests equal signs and $-1$ requests opposite signs. Define

$$
B=\min_{s_i\in\{\pm1\}}\sum_{e=ij}w_e\,\mathbf1\{s_i\ne\sigma_e s_j\},\qquad
V_{p,n}=\min_{x_i\in S^{n-1}}\sum_{e=ij}w_e
       \left\|\frac{x_i-\sigma_e x_j}{2}\right\|^p
$$

for $p>0$ and $n\ge2$. Always $V_{p,n}\le B$ by taking $x_i=s_i u$ for a fixed unit $u$. The vector optimum is nonincreasing in $p$. With all $\sigma_e=-1$, $B$ is total weight minus maximum cut weight. At $p=2$ the unrestricted-dimensional vector objective is the complement of the usual Max-Cut semidefinite relaxation, since the edge loss is $(1+x_i\cdot x_j)/2$.

**For every signed graph and every $0<p\le1$, $V_{p,n}=B$.** Choose the signs by a uniformly random hyperplane through the origin. The probability of an error on $ij$ is $\theta_e/\pi$, where $\theta_e$ is the angle between $x_i$ and $\sigma_e x_j$. This is the Goemans–Williamson rounding identity, Lemma 3.4. Concavity of sine gives

$$
\frac{\theta_e}{\pi}\le \sin(\theta_e/2)\le \sin^p(\theta_e/2)
=\left\|\frac{x_i-\sigma_e x_j}{2}\right\|^p.
$$

The expected binary loss is at most the vector loss. In fact at an optimum every positive-weight edge has angle $0$ or $\pi$, by strictness in the interior. Thus each connected component of positive-weight edges lies on one line. This equality of optima does not give an efficient solver for the nonconvex vector problem.

For $p\ge1$ the same argument and Hölder give a scale for the gap. If $W=\sum_e w_e>0$, then $V_{p,n}\ge B^p/W^{p-1}$. The exponent of $W$ is sharp on the cycles below.

## 2. Exact transition on a cycle

A cycle is **inconsistent** if the product of its prescriptions is $-1$. When all edges request opposite answers these are exactly the odd cycles. For an inconsistent cycle of length $k\ge3$ with unit weights, $B=1$ and

$$
\boxed{V_{p,n}=\min\left\{1,\ k\sin^p\left(\frac{\pi}{2k}\right)\right\}.}
$$

The formula holds for every $n\ge2$ and $p>0$. Consequently the last exponent of equality is

$$
\tau(k)=\frac{\ln k}{-\ln\sin(\pi/(2k))}.
$$

For $k=3$ this gives $\ln 3/\ln 2$. For fixed $p>1$ the vector optimum is asymptotic to $(\pi/2)^p k^{1-p}$. Hence $1$ is the largest exponent valid simultaneously over all graphs, even restricting to simple odd cycles.

**Reduction to one arc.** Traverse the cycle from $x_1$ and multiply each successive vector by the cumulative product of prescriptions on edges traversed so far. The walk runs from $x_1$ to $-x_1$. Its spherical step lengths are precisely $\theta_e$, so $\sum_e\theta_e\ge\pi$. Put $a_e=\theta_e/2$. Monotonicity of sine on $[0,\pi/2]$ permits reducing the sum of the $a_e$ to $\pi/2$ for a lower bound. Conversely any such list is realized by successive steps $2a_e$ along a single semicircle, followed by undoing the sign changes. The problem is exactly

$$
\min\left\{\sum_{i=1}^k\sin^p a_i:\ a_i\ge0,\ \sum_i a_i=\pi/2\right\}.
$$

**Only the corner and equal split can minimize.** The range $0<p\le1$ follows from Section 1. Assume $p>1$ and set $f(a)=\sin^p a$. A minimizer with a zero coordinate must be a corner. Otherwise shifting a small amount from a coordinate in $(0,\pi/2)$ to zero improves the sum, since $f'(0)=0<f'(a)$ there. In the interior the derivatives agree. The function $f'(a)=p\sin^{p-1}a\cos a$ increases strictly until $\tan^2a=p-1$ and then decreases strictly. There can be at most one coordinate on the decreasing branch, since two such coordinates would give a strictly negative second variation when transferring mass between them. If the coordinates are unequal, all but one thus equal a common $a$ and the exceptional one is larger.

Write $K=k-1$ and $A=\pi/(2k)$. It remains to exclude an interior minimum of

$$
h(a)=K\sin^p a+\cos^p(Ka),\qquad 0<a<A.
$$

Here $h'(a)>0$ exactly when $p-1<R(a)$, with

$$
R(a)=\frac{\ln(\cos a/\sin(Ka))}{\ln(\cos(Ka)/\sin a)}.
$$

Both logarithms are positive on the open interval and vanish at $A$. The ratio of their derivatives is

$$
\frac{\tan a+K\cot(Ka)}{K\tan(Ka)+\cot a}
=\frac{\tan a}{\tan(Ka)}
  \frac{K+\tan a\tan(Ka)}{1+K\tan a\tan(Ka)}.
$$

Both positive factors strictly decrease. The first follows by logarithmic differentiation from $\sin(2Ka)<K\sin(2a)$, since $\sin t/t$ decreases on $(0,\pi)$. The second follows from $K>1$. Therefore $R(a)$ strictly decreases too. Indeed it is the average of the derivative ratio over $[a,A]$ weighted by the negative derivative of the denominator. Thus $h'$ can only change sign from positive to negative. This rules out an interior minimum and proves the formula.

**Longer cycles lose exactness earlier.** The function $\tau(k)$ decreases strictly for real $k\ge3$. Write $x=\pi/(2k)$, $D=-\ln\sin x$. The sign of $\tau'(k)$ is that of $D-(\ln k)x\cot x$. This expression is negative at $3$ because $\ln2/\ln3<2/3<\pi\sqrt3/6$. Its derivative in $k$ is $-(\ln k)(x\cot x)'<0$, since $x\cot x$ increases as $k$ grows. Finally

$$
\tau(k)=1+\frac{\ln(\pi/2)}{\ln k}+O((\ln k)^{-2}),
$$

by the small-angle expansion of sine.

## 3. A sharp weighted theorem for weakly bipartite signed graphs

Consider the covering polyhedron

$$
P=\{y\in\mathbb R^E:\ y_e\ge0,\ \sum_{e\in C}y_e\ge1
          \text{ for every inconsistent simple cycle } C\}.
$$

A signed graph is called **weakly bipartite** when every vertex of $P$ is integral. Guenin's theorem characterizes these graphs by absence of an odd $K_5$ signed minor. Here the negative edges are precisely the edges with $\sigma_e=-1$. Schrijver's short proof gives the definitions and the polyhedral statement on its first pages. In particular any graph with no ordinary $K_5$ minor qualifies for every signing, including every planar graph.

**Theorem.** Fix a weakly bipartite signed graph with an inconsistent cycle, and let $L$ be the length of its longest inconsistent simple cycle. For any $n\ge2$,

$$
V_{p,n}=B\ \text{for every nonnegative weighting}
\quad\Longleftrightarrow\quad 0<p\le \tau(L).
$$

If no cycle is inconsistent, all prescriptions can be met simultaneously and both optima vanish for every $p$.

**Proof.** The binary errors meet every inconsistent cycle. Conversely, deleting any edge set meeting every inconsistent cycle allows a consistent binary assignment on the remaining edges. Propagate signs along a spanning forest and use consistency on fundamental cycles. Thus $B$ is the minimum weight of a cycle cover of this kind. By the stated integrality assumption this equals $\min_{y\in P}w\cdot y$.

Given unit vectors, set $y_e=\|(x_i-\sigma_e x_j)/2\|^p$. If $p\le\tau(L)$, Section 2 applied to each inconsistent cycle shows $y\in P$. Therefore every vector assignment costs at least $B$. Conversely, if $p>\tau(L)$ assign weight one on a longest inconsistent cycle and zero elsewhere. Section 2 gives a strict gap. The same counterexample persists if all other weights are sufficiently small and positive. This proves both directions.

The lower bound also works for a particular weighting on any graph whenever the cycle-cover linear program already has the binary optimum. For an exact certificate one may exhibit nonnegative multipliers on inconsistent cycles, with total multiplier $B$ and total load on each edge at most $w_e$. Only the longest cycle used in that certificate affects the bound.

The quantifier over weights matters. On $K_m$ with all prescriptions negative and odd $m$, one may place all weight on a Hamiltonian cycle to see a gap just above $\tau(m)$. Giving every edge equal weight instead leads to the first-transition problem in the companion note, with thresholds tending to two. The difference is the way many pair reports constrain the same assignment.

## 4. Why small complete systems reduce to a plane

For the complete graph with all edge weights positive, any local minimizing configuration for $0<p<2$ has span dimension $r$ satisfying

$$
r(r+1)/2\le \#\{\mathbb R x_i:i\in V\}\le |V|.
$$

This is the real extreme-correlation-matrix criterion of Li and Tam, Theorem 1 and Corollary 2 applied to a strictly concave function of the off-diagonal Gram entries.

Indeed, work on the span of the vectors. If the matrices $x_ix_i^\top$ fail to span the real symmetric matrices on it, there exists a nonzero symmetric matrix $H$ with $x_i^\top Hx_i=0$ for all $i$. For small $s>0$ the two families $(I\pm sH)^{1/2}x_i$ consist of unit vectors arbitrarily close to the original family. Their Gram matrices average to the original and are distinct because the vectors span. Some off-diagonal entry differs, and every such entry has positive weight. Strict concavity of $z^{p/2}$ on $[0,1]$ implies one of the two families costs less. The rank bound follows, since opposite vectors give the same outer product.

For three or five points every local minimum therefore lies in a plane for every subquadratic exponent. In particular, writing $p_n(m)$ for the repeated-antipode threshold of the uniformly weighted complete graph in $\mathbb R^n$, one has $p_n(3)=p_2(3)$ and $p_n(5)=p_2(5)$ for every $n\ge2$. Via the Bloch sphere in the companion note this also applies to the complex two-dimensional line problem. A counterexample to equality at any other size would need at least six distinct unoriented axes in the sphere picture.

The real planar question appears in Ben-Av et al., Conjecture 3.3. The cycle and signed-graph results here concern a different choice of which pairs carry costs. The all-negative $K_5$ is the first test of the all-weight threshold outside weakly bipartite signed graphs, where cycle inequalities alone may leave a gap.

## 5. The first obstruction also has the cycle threshold

**Theorem.** Section 3's all-weight conclusion holds for every simple signed graph on at most five vertices. In particular the all-negative $K_5$ has all-weight threshold $\tau(5)$ even though its cycle-cover polyhedron is fractional.

Only a complete graph on five vertices can have an odd $K_5$ minor at these sizes. There is no room for a contraction or deletion, so its signs agree with the all-negative signing up to switching. Switching at a vertex reverses all its incident prescriptions and amounts to negating that vertex's sign or vector. We may thus assume all edges of $K_5$ request opposite answers.

The upper bound follows from the five-cycle. Fix $0<p\le\tau(5)$ and any five unit vectors. Write $y_e$ for their vector losses. Normalize the binary optimum to one by scaling weights, omitting the trivial case of binary cost zero. It suffices to show $w\cdot y\ge1$ throughout

$$
Q=\left\{w\ge0:\ \sum_{e\notin\partial U}w_e\ge1
                     \text{ for all }U\subseteq V\right\},
$$

where $\partial U$ denotes the edges crossing the cut. A linear functional with nonnegative coefficients attains its minimum on this nonempty pointed polyhedron at a vertex. If a vertex has some zero weight, its support is a proper subgraph, so Section 3 gives $w\cdot y\ge B\ge1$. Indeed any inconsistent cycle on the support has length at most five.

A strictly positive vertex must have at least ten distinct tight cut constraints, since all ten coordinates are free and the active normals must span. Tight constraints correspond to maximum cuts, with complementary sides counted once. The empty cut cannot be maximum.

Suppose the singleton $\{i\}$ is a maximum cut. Moving $j\ne i$ to its side cannot improve it, so

$$
w_{ij}\ge\sum_{k\notin\{i,j\}}w_{jk}.
$$

Moving a set of at least two vertices to the side of $i$ changes the cut weight by the sum of their individual changes minus twice the weight internal to that set. This is strictly negative. There are therefore at most five maximum cuts, contradicting the vertex condition.

Hence all ten cuts of type two against three must be tight. Write $d_i=\sum_{j\ne i}w_{ij}$ and $W=\sum_e w_e$. For some common $T$ we have $d_i+d_j-2w_{ij}=T$ for every pair. Summing over $j\ne i$ gives $d_i+2W=4T$, so all degrees and then all weights agree. The binary minimum fixes each weight to $1/4$.

For equal weights the bound in Section 2 of the companion sphere note gives $p_n(5)\ge2-1/(5\ln2-1)>1.59>\tau(3)>\tau(5)$. Thus this last vertex has $w\cdot y\ge1$ as well. This proves the result without enumerating vertices.

This proof isolates the extra constraint supplied by the dense graph. The fractional choice $y_e=1/3$ passes all cycle tests on $K_5$, yet its total $10/3$ falls below the binary minimum $4$. The sphere bound supplies exactly the missing uniform-weight inequality. The next question is whether larger graphs introduce positive weight patterns that lose exactness earlier than any of their inconsistent cycles.
