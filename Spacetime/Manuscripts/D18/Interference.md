# When two-hop interference limits large-scale growth

Distinctions · Honeycomb 18 · Mathematical appendix for independent review

## Main result

Take a sequence of finite connected simple graphs on at least two vertices with arbitrary wiring. A carrier has a single transported qubit, and a hop along an unoriented edge $e$ applies $A_e=n_e\cdot\sigma$ with a real unit vector $n_e$. The same matrix applies both ways. These are the only matrix elements of the Hamiltonian $H$, with no on-site term. The unit of time fixes all strengths to one. This is a common qubit algebra, with no prior assignment of colors or directions to different stars. In particular the premise does not allow arbitrary independent changes of the identification of a qubit between the two ends of a hop.

The initial version uses three conditions. Section 9 replaces the third by an aggregate measurement at two hops, retaining the upper bound and the exclusion of expander families.

1. **Local test.** At each vertex the incident vectors lie along at most three mutually orthogonal lines, twice per active line. Both signs are allowed independently. An equivalent set of operational tests appears below.
2. **Unresolved two-hop test.** From any definite vertex with the qubit maximally entangled with a private reference, require that at any *other* vertex every Bell result orthogonal to the original have vanishing second-order amplitude from $H^2$. More precisely test the operator $H^2$ as a separate two-hop response. One may instead require the sum of the squared norms of the traceless blocks of $H^2$ to vanish. Testing a time-series coefficient of the probability without isolating $H^2$ need not work if a direct hop also exists.
3. **Saturation.** Let $\Delta$ be the diagonal matrix of vertex degrees. At every vertex the local spectral weight of $Q=2\Delta\otimes I-H^2$ at zero is positive. The first two conditions give $Q\ge0$. Equivalently the long-filter limit of the diagonal of $\exp[-tQ]$, traced over the qubit, is nonzero at every site. A nonzero weight at only one site is a weaker test.

Write $V_x(r)$ for the number of vertices within $r$ hops, $D$ for the diameter and $n$ for the number of vertices. Radii in volume arguments are floored. Uniform comparability, denoted by $\asymp$, refers to constants independent of the graph size, vertex and scale.

**Theorem.** Under conditions 1–3 there is a global partition into $d\le 3$ colors. The graph is $2d$-regular. Each color is a disjoint union of cycles. The active ordinary color adjacency matrices commute. For every $r\ge0$,

$$
 V_x(r)\le\sum_{j=0}^3 2^j {3\choose j}{\lfloor r\rfloor\choose j},
 \qquad V_x(r)\le 8 V_y(r).
$$

In particular no growing family of bounded-degree expanders can pass these tests. Define the spectral weight of the same Hamiltonian by

$$
 h(t)=\frac{1}{2n}\operatorname{Tr}\exp[-tQ],\qquad h_\infty=h(+\infty).
$$

Then the two statements below are equivalent for a family satisfying 1–3.

* For some uniform $C$ and all $T\ge1$,
  $\int_T^\infty (h(t)-h_\infty)\,dt\le C T h(T)$.
* $V_x(r)\asymp r^3$ for all $1\le r\le D$.

Since $Q=4dI-H^2$, the filter selects both edges of the spectrum of $H$. Its parameter $t$ is a spectral resolution scale. The filter can be reconstructed from the spectral measure or the moments of the original Hamiltonian. It is distinct from the probability of a real-time return under $\exp(-itH)$. The slow-tail condition is an added physical criterion. No preassigned distance, diameter, target exponent, translation symmetry, volume growth or geometric locality enters its statement. In particular the tail condition also forces $d=3$ for all sufficiently large graphs in the family, since the volume upper bound with $d$ replacing three follows from the same proof. The resolved and unresolved tests and the transported qubit are substantial assumptions.

The volume result by itself makes no claim that a limiting metric is Euclidean, that the responses are ballistic, that a manifold limit is unique, or that the interactions organize the required contacts.

## 1. What each test buys

An operational realization of condition 1 on arbitrary Pauli hops uses two measurements. On a two-hop path via $x$, now with the intermediate resolved, Bell success has probability

$$
 b_{ef}=|\operatorname{Tr}(A_e A_f)/2|^2=(n_e\cdot n_f)^2 .
$$

Require two independent trials on the same random ordered pair $e,f$ at $x$, with every pair given positive probability, to agree with certainty. The mean disagreement is a positive weighted sum of $2b_{ef}(1-b_{ef})$. Thus every two incident axes are parallel or orthogonal. For each incoming edge require a nonzero chance of Bell success on departure by a different edge. Given that two independent such trials succeed, demand that they agree on the outgoing neighbor with certainty. Every departure edge different from the arrival edge is sampled with positive probability, and a vertex without any such departure fails this test. Thus every edge has exactly one collinear mate. Conversely the paired orthogonal lines pass these tests. No degree is supplied. These calibration trials are diagnostics of the Hamiltonian. The repeatability of a *resolved* comparison and the response to coherent *unresolved* alternatives are separate physical requirements.

The Pauli product identity is

$$
 A_f A_e=(n_f\cdot n_e)I+i(n_f\times n_e)\cdot\sigma .
$$

Condition 2 says that for every pair $v,w$ of endpoints the cross products sum to zero over all two-hop routes $v,x,w$. The diagonal blocks of $H^2$ are already $\deg(v)I$, so $H^2=R\otimes I$ in position-first ordering. There is a useful scalar form for any complex function $f$ on the vertices,

$$
 \langle f,(2\Delta-R)f\rangle
 =\sum_{x}\ \sum_{\{v,w\}\text{ collinear at }x}
   |f(v)-s_{vxw}f(w)|^2,\qquad s_{vxw}=n_{vx}\cdot n_{xw}\in\{\pm1\}.
$$

Each endpoint occurs once at each neighbor. The real off-diagonal blocks account exactly for the cross terms in this energy. In particular $R\le2\Delta$. Make a multigraph on the endpoints of these collinear paths with edge signs $s_{vxw}$. On each connected component a kernel vector is either identically zero or has constant nonzero modulus and relative signs fixed by the edges. Condition 3 is equivalent to existence of a consistent sign choice on every component. Choose such a section $\eta_v=\pm1$ and change the basis of vertex $v$ by $\eta_v$. This replaces $n_{vx}$ by $\eta_v\eta_x n_{vx}$. Each pair of collinear vectors at each vertex is now **equal**, with no change in the graph, spectrum or cancellation test. The rest of the argument uses this gauge.

## 2. Every turn has a reversed turn

Fix endpoints $v,w$ with at least one two-hop path whose consecutive axes are perpendicular. Call that path a turn. At each endpoint take its actual signed vectors after the gauge above and extend them arbitrarily to an orthonormal triple if some lines are absent. All counts for absent lines are zero. No relation between the two triples has been assumed. A turn uses a zero entry of the orthogonal matrix of inner products between these triples. A path using a common line instead has zero cross product.

Two zero entries in a real orthogonal $3\times3$ matrix imply an entry of modulus one. If they share a row or column this follows by normalization. Otherwise put the two zeros at $(1,1),(2,2)$. Orthogonality of the first two rows forces another zero in their last column, giving a row with only one nonzero. Consequently if the frames share no line, all turns use the same pair of actual vectors. They have identical nonzero cross products and cannot sum to zero.

Suppose the frames share exactly one line, with triples $x,y,z$ and $\epsilon x,y',z'$, where $\epsilon=\pm1$. Orthogonality of two transverse vectors would align the frames completely. Thus the only possible turns use the common line on one side. Cross-product cancellation, using injectivity of $x\times$ on the transverse plane, says

$$
 a y'+b z'=\epsilon(c y+d z),
 \qquad a,b,c,d\in\mathbb Z_{\ge0},\quad a+b\le2,\quad c+d\le2.
$$

Here $a,b$ count routes using the $x$ line at the first endpoint and $c,d$ those using it at the second. Each incident edge can lead to at most one path between these fixed endpoints because the graph is simple. Neither side vanishes. The possible lengths are $1,\sqrt2,2$. Equal lengths align either two axes or two diagonals of orthonormal pairs. A common diagonal fixes the same two unoriented axes at $45$ degrees to that diagonal in the plane. All cases contradict exactly one aligned line.

The completed frames therefore agree as sets of lines. Write them $e_i$ and $s_i e_i$, where $s_i=\pm1$. The three cross products $e_j\times e_i$, one per unordered pair, are independent. For a pair of colors let $m_{ij}$ count paths with color $i$ then $j$ using this endpoint labeling. Then $s_j m_{ij}=s_i m_{ji}$. All nonzero counts are matched by equal counts in the opposite order.

To pass from endpoints of turns to **adjacent** vertices, take an arbitrary edge $v,x$ of color line $i$. Each other line $j$ at $x$ occurs on an edge $x,w$. The preceding argument on $v,x,w$ supplies a reversed turn whose first edge at $v$ lies on $j$. Thus every active line at $x$ occurs at $v$. Interchanging $x,v$ gives equality. Connectivity propagates one common set of $d$ active lines and every vertex has degree $2d$. This includes the case in which no turn exists, when each edge carries the only line at both endpoints. Only at this point do we assign global colors. The matching counts now say that the active unsigned adjacency matrices $M_i$ commute entry by entry. Moreover,

$$
 R=\sum_{i=1}^d M_i^2 .
$$

In expressions using three indices below, a missing color has adjacency zero and only occurs at exponent zero in positive averages. Indeed each collinear path contributes $+1$ in this gauge, and the turns cancel. This argument does not assume uniform sign along arbitrary open walks or a preassigned bound on the number of shared neighbors.

## 3. Positive translation averages without translation symmetry

Each $M_i$ is the sum of forward and backward shifts around its own cycles. Orienting each cycle temporarily, write $M_i=S_i+S_i^{-1}$. These oriented permutations need not commute. For a nonnegative integer $r$, define $T_r$ by $T_r(\cos u)=\cos(ru)$. For a nonnegative integer $d$-tuple $a$, put

$$
 K_a=\prod_i T_{a_i}(M_i/2),\qquad
 T_r(M_i/2)=(S_i^r+S_i^{-r})/2 .
$$

The matrices $K_a$ are symmetric, stochastic, entrywise nonnegative and mutually commuting. Each row has at most $2^{|\{i:a_i>0\}|}\le8$ entries in its support, each at least $1/8$. The ball $B_x(r)$ is precisely the union of the row supports at $x$ with $|a|_1\le r$. To see the nontrivial inclusion, take any walk. Its ordered product of unsigned adjacencies has a positive entry at the endpoint. Commutation sorts the colors. Each resulting monochromatic piece moves by an oriented displacement whose absolute value is bounded by the length of the piece. The displayed volume bound follows by counting integer $d$-tuples by support size, enlarging the bound to three colors as needed.

Given any $x,y$, pick a $K_a$ with $K_a(x,y)>0$. Commuting it through $(I+\sum M_i)^r$ shows that every vertex in $B_y(r)$ occurs in a row of $K_a$ indexed by $B_x(r)$. This proves $V_y(r)\le 8 V_x(r)$. In particular, placing disjoint radius-$r$ balls along a diameter path gives $V_x(r)\le C (r/D)n$ for $1\le r\le D$. The upper cubic bound already excludes expanders, since a uniform positive edge expansion constant and bounded degree imply geometric growth until at least half the graph is reached.


## 4. A deficit at one scale propagates upward

A useful stronger statement is the existence of absolute constants $c_0,C_0>0$ such that, for integers $s\ge r\ge1$,

$$
 V_x(r)< c_0 r^3 \quad\Longrightarrow\quad
 V_x(s)\le C_0(s/r)^2 V_x(r).
$$

Here is an elementary proof adapted to these commuting positive averages. Consider the linear map from polynomials in three variables to row vectors given by $p\mapsto\delta_x p(M_1,M_2,M_3)$. Its kernel is an ideal by commutativity. Let $b(r)$ be the image dimension in degree at most $r$. The products of the $d$ active Chebyshev polynomials of total degree at most $r$ are a triangular basis when restricted to the active variables. This gives the entire image since all other variables have zero adjacency. Select a basis of their images from these rows themselves. The union of supports of these basis rows covers the ball, because the support of any linear combination is contained in that union. Hence

$$
 V_x(r)/8\le b(r)\le V_x(r).
$$

Order monomials by total degree then lexicographically, retaining each unless its image is spanned by earlier ones. The retained exponent vectors form a downset $F$ in $\mathbb Z_{\ge0}^3$. Indeed any discarded relation stays a relation after multiplication by a monomial, with the same comparison of exponents. We have $b(r)=|F\cap\{|a|_1\le r\}|$.

Let $m=\lfloor r/3\rfloor$. The presence of $(m,m,m)$ implies $b(r)\ge(m+1)^3$. For $c_0=1/27$, the hypothesis excludes this exponent. Each retained vector has at least one coordinate less than $m$. Partition by the first such coordinate and leave that coordinate unchanged. Divide the other two by $k=\lceil 2s/r\rceil$ and round down. The resulting exponent is retained and has sum at most $m+s/k\le r$. In each of the three classes each image has at most $k^2$ preimages. Thus $b(s)\le 3 k^2 b(r)$, proving the claim. This argument uses neither transitivity nor an assumed doubling property.

## 5. What the band filter measures

The operator $4dI-R$ is the Laplacian of the doubled graph with adjacency matrices

$$
 N_i=M_i^2-2I=S_i^2+S_i^{-2}.
$$

Parallel edges count with multiplicity. Distances use the support graph. Let $V'_x(r)$ be its ball volumes and $K'_a=K_{2a}$ its positive averages. Applying the same sorting argument to the $N_i$ gives

$$
 V_x(2r)/27\ \le\ V'_x(r)\ \le\ V_x(2r)\qquad (r\in\mathbb Z_{\ge0}).
$$

For the left inequality split each sorted displacement $a=2b+\varepsilon$ into an even part and $d$ bits. The support of $K_a$ lies in that of $K_{2b}\prod_i(I+M_i)$ by positivity and the shift representation. The last product has row sum at most 27. Thus each doubled component has at least $n/27$ vertices by taking $r=D$, and $1/n\le h_\infty\le27/n$. Each component has diameter $O(D)$, by packing disjoint doubled balls of radius $D$ along a component geodesic.

Write $p_t=\exp[-t(4dI-R)]$. For $t\ge1$ there are absolute constant bounds

$$
 p_t(x,x)\asymp \frac1{V'_x(\lfloor\sqrt t\rfloor)} .
$$

To prove this let $q_t(k)$ be the heat kernel from zero on the integer line with rate one in each direction. It is the difference law of two independent Poisson variables of mean $t$. Commutation gives exactly

$$
 p_t=\sum_{z\in\mathbb Z^d}\Big(\prod_i q_t(z_i)\Big) K'_{|z|},
$$
where $|z|$ denotes componentwise absolute value. Symmetrization uses independence and the even law in every coordinate. It does not use commutation of the oriented shifts. At time $t/2$ the probability of $\sum_i |z_i|\le\lfloor\sqrt t\rfloor$ is bounded below by a positive constant. Cauchy–Schwarz on the resulting ball and $p_t=p_{t/2}^2$ give the lower bound.

For completeness, $q_t(k)\asymp_A t^{-1/2}$ for $|k|\le A\sqrt t$, $t\ge1$. The Fourier integral has integrand $e^{-2t(1-\cos\theta)}e^{-ik\theta}$. Substitution $u=\sqrt t\,\theta$ and domination by $e^{-4u^2/\pi^2}$ give $L^1$ convergence of the rescaled unmodulated kernel to $e^{-u^2}$ on the real line. Thus the rescaled coefficients converge uniformly to the positive Gaussian profile on each compact interval of $k/\sqrt t$. Continuity and positivity handle the remaining bounded times. For the preceding lower bound at $t/2$ use this estimate on a smaller cube, and the probability of no jumps on bounded times.

For the upper bound we need the pointwise domination
$$
 q_{2t}(k+a)\ge c\,q_t(k) \qquad (|a|\le\sqrt t).
$$
For $|k|\le\sqrt t$ this follows from the compact-interval bounds. Otherwise, when $k>0$, sum the convolution over $m$ from $a$ to $a+\lfloor\sqrt t\rfloor$. On that interval $q_t(k+a-m)\ge q_t(k)$, and the mass of $m$ is bounded below. Negative $k$ follows by symmetry. Monotonicity on the nonnegative integers holds because $q_t$ is a limit of convolution powers of symmetric decreasing laws with masses $t/N,1-2t/N,t/N$ at $-1,0,1$ for $N\ge3t$. Such laws are mixtures of uniform laws on centered integer intervals, whose pairwise convolutions are symmetric decreasing.

Apply this domination independently to all coordinates and average over shifts $\pm a_i$. The shift formula for each $T_r$ gives $p_{2t}\ge c^3 p_t K'_a$ entrywise for $|a|_1\le\sqrt t$. Every vertex $y$ in the doubled ball then satisfies $p_{2t}(x,y)\ge c^3 p_t(x,x)/8$. Summing proves the upper bound. This also proves the estimates if some shifts coincide on a short cycle.

## 6. Slow spectral weight and cubic growth

First suppose $V_x(r)\asymp r^3$ through the diameter. The upper bound for $d<3$ is at most quadratic, so those cases have bounded diameter. For those finitely many graphs the scalar matrices $R$ range over a finite set after the sign change, and the result follows immediately from the spectral sum. Hence take $d=3$. Then $n\asymp D^3$, and $h(t)\asymp t^{-3/2}$ for $1\le t\le D^2$. For the rest of the filter we need a lower bound on nonzero eigenvalues of $4dI-R$. Within a doubled component of size $m\asymp n$ and diameter $D_*=O(D)$, average $K'_a$ over all triples $0\le a_i\le D_*$. Each entry of the average $B$ is at least $1/[8(D_*+1)^3]\ge c/m$. Thus $I-B$ is bounded below by $cI$ on mean-zero vectors in the component, by subtracting $c$ times the uniform kernel and using stochasticity. Joint diagonalization of the commuting $N_i$ with eigenvalues $2\cos\theta_i$ gives

$$
 1-\prod_i\cos(a_i\theta_i)
 \le\sum_i (1-\cos(a_i\theta_i))
 \le D_*^2\sum_i(1-\cos\theta_i).
$$

Hence $I-B\le C D^2(4dI-R)$ in the quadratic-form order. Every positive eigenvalue is at least $c'/D^2$. For $T\ge D^2$ the tail integral is at most $C D^2(h(T)-h_\infty)$, as required. For $1\le T\le D^2$ integrate $t^{-3/2}$ up to $D^2$ and add $O(D^{-1})$. This proves sufficiency.

Conversely suppose the integral bound holds. For $1\le t\le \gamma^2D^2$ with $\gamma>0$ sufficiently small and absolute, packing and the heat lower bound give, for every $x$,

$$
 h(t)-h_\infty \ge c / V_x(\lceil 2\sqrt t\rceil).
$$

Indeed the lower bound on $h$ uses the upper bound on doubled volumes and factor-eight comparability across starting vertices. Packing shows that $27/n$ can be absorbed in half this lower bound by choosing $\gamma$ small. At $T=r^2$, the upper bound on $h(T)$ uses $V'_x(r)\ge V_x(2r)/27$, giving $h(T)\le C/V_x(r)$. If $V_x(r)<r^3/27$ and $r\le\gamma D$, section 4 now implies

$$
 C'\frac{r^2}{V_x(r)}
 \ \ge\ \int_{r^2}^{\gamma^2D^2}(h(t)-h_\infty)\,dt
 \ \ge\ c'\frac{r^2}{V_x(r)}\log(\gamma D/r).
$$

Thus such a deficit is possible only for $r\ge c''D$, with $c''$ uniform across the family. At all larger radii monotonicity from $\lfloor c''D/2\rfloor$ gives the cubic lower bound after decreasing the constant. The bounded-diameter cases are immediate. The upper bound was already proved by sorting. This finishes the equivalence.


## 7. An expander that passes every two-hop cancellation test

Start with any simple 4-regular graph $G$. Replace each vertex by four ports labeled by its incident edges. Give the ports local names $00,01,10,11$ in any order. Write $X$ for the permutation matching opposite ends of each original edge, and $Y,Z$ for the two within-vertex bit flips. All are fixed-point-free involutions and $YZ=ZY$. Replace each port by two twins and each matching bond by all four possible edges between its pairs of twins. Every new vertex has six neighbors, two per axis. Use the following signed hop Hamiltonian, with spatial order port then twin,

$$
 J=\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
 F=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
 \qquad
 H=X\otimes J\otimes\sigma_1+
   Y\otimes F\otimes\sigma_2+
   Z\otimes F\otimes\sigma_3 .
$$

The local test holds. Because $JF=FJ=0$, $J^2=2J$, $F^2=2F$ and $Y,Z$ commute, the unresolved test holds exactly,

$$
 H^2= I_{\rm port}\otimes(2J+4F)\otimes I_{\rm qubit}.
$$

In fact the squared energies are 4 and 8 in equal proportions. Thus saturation fails everywhere. The slow-tail condition alone would still hold, since $h(t)=(e^{-8t}+e^{-4t})/2$. Motion is confined to the twin pair of origin and its immediate neighboring pairs. A perfectly clean Bell test can accompany a network that cannot carry work to large distances.

Expansion is retained as a graph property. Each base vertex gives a connected eight-vertex block. A set $S$ of at most half the new vertices contains $a$ whole blocks and meets $b$ blocks partially. At least $b$ edges cross the cut inside partial blocks. If the original edge expansion is at least $\alpha>0$, the $a$ whole blocks have at least $\alpha a$ outgoing base edges, at most $4b$ into partial blocks. Thus

$$
 |\partial S|\ge\max\{b,4(\alpha a-4b)\}\ge c_\alpha |S|,
$$
using $|S|\le 8(a+b)$. This is a transfer theorem for every base graph, independent of statistical claims about random graphs. It identifies the exact failure when opposite signs are allowed without saturation. It also shows why a small measured interference error alone cannot force large-scale geometry.

If the multiplicity restriction is removed one can take a Cartesian product of a 4-regular expander with two single edges. The three axis adjacencies commute and give perfect cancellation but have multiplicities $4,1,1$. The upper spectral edge changes. Alternatively every hop can use just one Pauli axis. Neither variant satisfies the local test or the stated saturation normalization.

Even with conditions 1–3, the graphs $C_m\times C_m\times C_5$ and $C_m\times C_5\times C_5$ with a common Pauli axis per factor pass and have lower-dimensional large scales. The extra integrability test distinguishes those families. It remains to derive such a test from the physics of occupied work or exhibit another demand with comparable force.

## 8. Scope of the carrier reduction

If the occupied device has an invariant sector of identical jobs with the Pauli hop above, applying the diagnostic to that sector gives a necessary condition on its wiring. Interference on the full job space is a separate question. For a realization with three global Hermitian involutions $T_i$ satisfying the Clifford relations $T_iT_j+T_jT_i=2\delta_{ij}I$, replacing $\sigma_i$ by $T_i$ after recovering the colors gives exactly the same scalar square and the same volume and spectral conclusions. This substitution does not prove that site-dependent job operations align their own frames.

The proof does not require a graph embedded in a preexisting space. It does use a supplied engagement graph, the one-qubit Pauli restriction, and strong output tests. A result conditional on those tests is different from spontaneous assembly, robustness to arbitrary errors, or transport measured by a receiver with no calibrated spectral access.


## 9. Removing the global saturation assumption using only two-hop data

There is a stronger version of the **volume upper bound** that requires no global spectral calibration at all. Keep conditions 1 and 2. Normalize the qubit trace by $\tau(I)=1$ and write $R_{wv}=\tau((H^2)_{wv})$ before any sign changes. Replace condition 3 by

$$
                 \sum_{v,w}|R_{wv}|=2\sum_v\deg(v).
                 \tag{L}
$$

This is one aggregate equality involving only two-hop Bell amplitudes. Their absolute values are square roots of squared amplitudes, without knowledge of relative phases. Equivalently one can demand the corresponding row sum for every starting vertex. Each vertex has $\deg(v)$ immediate reversals. For every first hop there is also exactly one forward route with a collinear second hop, by the resolved test. Each collinear route contributes a scalar of modulus one. Thus the triangle inequality gives the displayed upper bound, with equality precisely when no two collinear paths between the same endpoints have opposite scalar signs. Saturation in condition 3 implies (L), by the sign gauge argument, but (L) need not forbid a negative sign around a long cycle.

**Key observation.** Consider two turns $v,x,w$ and $v,y,w$ with the same ordered pair of unoriented lines. Their products can differ only by a sign. If they are opposite, write the vector on $v,y$ as $\epsilon$ times the vector on $v,x$ and the vector on $w,y$ as $\delta$ times the vector on $w,x$. Then $\epsilon\delta=-1$. Read the same four contacts in the other direction across this quadrilateral. There are two collinear routes $x,v,y$ and $x,w,y$ whose scalar contributions $\epsilon,\delta$ are opposite. This contradicts (L).

Now choose arbitrary representatives of the endpoint lines in section 2. For each ordered pair of lines, all of its turns have the same sign relative to those representatives, by the observation. The proof with no common line still applies. In the case of exactly one common line, the four counts are now signed with $|a|+|b|\le2,\ |c|+|d|\le2$. Each nonempty class contributes a nonzero signed count of magnitude equal to its cardinality. Consequently neither side of the vector equality can vanish and the same three possible lengths force alignment. With aligned frames, cancellation pairs the signed counts of $ij$ and $ji$, hence matches their unsigned cardinalities. Frame propagation, commutation, the positive averages and the cubic upper bound follow unchanged. This argument allows more graphs and retains the exclusion of expanders.

For the full equivalence with cubic growth in sections 5–6 use the positive operator

$$
       Q_{\rm abs}=2\Delta-|R|,\qquad |R|_{wv}:=|R_{wv}|,
       \qquad
       h_{\rm abs}(t)=n^{-1}\operatorname{Tr}e^{-tQ_{\rm abs}}.
$$

Here absolute value is taken **entry by entry**. Under (L) each entry counts the collinear paths, so $|R|=\sum_i M_i^2$ and the whole spectral proof applies. This filter uses the matrix reconstructed from Bell amplitudes. It need not be a spectral function of the coherent Hamiltonian. In particular it is distinct from measuring the energy distribution of $H$ alone. The no-expansion result itself needs neither filter.

For a strict separation take an even cycle of length at least six with all hops $\sigma_1$ except one hop $-\sigma_1$. Each nonreversing collinear path has a distinct endpoint for a given start, so (L) holds. The two doubled cycles each traverse every original edge once. Both carry negative product and neither admits a kernel section. This example isolates the extra global information in condition 3.

This distinction matters to dimension. In $C_6\times C_m\times C_m$ use a constant Pauli direction on each factor and reverse the sign of one edge of $C_6$, identically at all transverse locations. The three signed factor matrices commute and (L) holds for $m\ge5$. The signed six-cycle adjacency eigenvalues are $2\cos((2j+1)\pi/6)$, by antiperiodic Fourier modes. Their squares are at most 3, so $12I-H^2\ge I$. The coherent filter therefore obeys the slow-tail bound trivially despite the thin dimension. With condition 3 removed, use of $Q_{\rm abs}$ is substantive.


## 10. Robustness of the exclusion of expanders

The upper bound has a local stability version even when directions drift. The dimension test in section 6 and the identification of a specific quotient geometry require separate stability estimates.

Here is one explicit error model. Use the original unit Pauli hops. Define $b_{ef}$ as in section 1 and $R_{wv}=\tau((H^2)_{wv})$ whether or not $H^2$ is scalar. Say a site $v$ passes at tolerance $\varepsilon$ when the following hold.

* For every distinct incident pair, $b_{ef}(1-b_{ef})\le\varepsilon$. For each incoming edge exactly one different edge has $b_{ef}>1/2$. This second clause requires a resolvable continuation.
* For every endpoint $w$ the normalized squared Hilbert–Schmidt norm of $(H^2)_{wv}-R_{wv}I$ is at most $\varepsilon$.
* The absolute difference between $\sum_w|R_{wv}|$ and $2\deg(v)$ is at most $\varepsilon$.

**Uniform-error claim.** There is an absolute $\varepsilon_0>0$ such that if all sites pass at tolerance $\varepsilon_0$, the same cubic upper bound of the main theorem holds at every vertex and every scale. No preassigned matching of frames is required. The result gives existence of a tolerance, without a numerical estimate of it.

**Proof.** The relation $b_{ef}>1/2$ gives genuine pairs by symmetry. For $\varepsilon<1/18$, representatives from different pairs have absolute inner products at most $\sqrt{2\varepsilon}<1/3$. Four such vectors would have a strictly diagonally dominant Gram matrix, impossible in three dimensions. Thus the degree is at most six. Choose one line from each pair as its representative. In the limit of zero errors the two members have the same line, and distinct representatives become perpendicular. Use the acute angle as the metric on unoriented lines.

The following conclusions hold throughout a passing neighborhood for small enough fixed tolerance.

1. At adjacent sites there is a unique bijection of the paired lines matching each representative to one at angle less than $1/10$ radian. It matches the pairs of the shared edge. It is inverse to the matching in the reverse direction.
2. A consecutive two-edge path with a change of pair at the intermediate has a second path with identical endpoints and reversed pair labels. Here the labels are assigned at the initial vertex and transported using the bijections just described.

For clarity, both conclusions follow by a finite-radius compactness argument. To verify the first for all edges based at a site $v$, use a radius-five neighborhood. If it failed at arbitrarily small errors, pass to a subsequence with the same rooted neighborhood and pairings, then take convergent subsequences of the finitely many unit vectors. The resulting zero-error data obey all tests where the complete two-hop neighborhoods are retained. The argument of section 9 on any turn starting at $v$ uses its two-hop response, the paired lines at both endpoints and the scalar row sums at the possible intermediates. All these tests lie inside that neighborhood. The same argument applies from each immediate neighbor of $v$ back through $v$. As in section 2, every active line at either end must occur at the other. In the limit the matching is exact, distinct lines are perpendicular, and the shared edge has the same line at both ends. Thus the required strict angular bounds and unique matching hold along the subsequence, a contradiction. For the second conclusion take the same limit on a radius-seven neighborhood so the first conclusion applies through all candidate paths. At zero error a reversed turn exists by section 9, and all pair matchings in that finite neighborhood are stable under convergence to the exact data. Failure of this property along the subsequence is again impossible. No step requires a bound on the full graph size.

Around a closed walk of four edges, transporting a line moves it by less than $4/10$ radian in total. Distinct representatives at its start are separated by more than one radian for the chosen tolerance. Hence the final label must coincide with the initial one. The turn replacement in item 2 therefore preserves the entire transported labeling at its endpoint. Global alignment around longer loops is unnecessary.

Now color any one walk using labels transported from its start. Swap adjacent different labels into increasing order by item 2. Each replacement preserves the endpoint and the subsequent labels. Within a constant-label run, immediate reversals can be deleted since edge transports are inverse. After deletion there are at most two choices for a nonempty run of specified length. Once the first edge is selected the only way forward with that label is the mate at each successive vertex. Counting the sorted lengths and choices of first edges gives exactly the main cubic upper bound. This proves the uniform-error claim.

**Sparse failures.** More generally suppose the maximum degree is bounded by a fixed $B$ and a fraction $o(1)$ of vertices fail the tolerance test as the graph size tends to infinity. For any fixed $r$, eventually some vertex $x$ has a completely passing neighborhood of radius $r+7$, since the union of those neighborhoods about all failures has size at most $(1+B)^{r+7}$ times the number of failures. The preceding sorting proof works for every walk of length at most $r$ from $x$. All replacements still have length at most $r$ and hence stay in that ball. Thus $V_x(r)\le C(1+r)^3$. A uniform positive edge expansion $\alpha$ would imply $V_x(r)\ge(1+\alpha/B)^r$ for each such fixed $r$ and sufficiently large graphs. Taking $r$ sufficiently large yields a contradiction. The degree cap in this last assertion controls the exceptional vertices too.

This stability result excludes a uniformly expanding graph family even in the presence of a vanishing density of failed sites. It does not prove that rare failures cannot shorten typical distances, create bottlenecks or change the continuum limit.


**Coupling errors.** The same existence claim holds when the hop matrices are $w_e A_e$ with $w_e>0$, $|w_e-1|\le\varepsilon_0$, after possibly shrinking $\varepsilon_0$. Use conditional resolved probabilities $b_{ef}$ as before, and the actual weighted $H^2$ in the other two tests, retaining the stated tolerance around the original target $2\deg(v)$. The degree bound uses only the conditional test. If the conclusion failed for arbitrarily small simultaneous tolerances, the weights on each extracted finite neighborhood would converge to one, so the same compactness proof would apply. Small variations without the output tests are insufficient.
