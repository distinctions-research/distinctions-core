# The primitive and the commitments

**Starting point.** A distinction asks which of two answers holds. Its mathematical content is a cut. Exchanging the names of the two sides preserves the cut. Begin with a vocabulary of questions and a specification of which combinations of answers are forbidden. An object arises when the answers jointly determine one admissible possibility.

This reverses a familiar order of definition. For example, take three questions $a,b,c$ and forbid the four triples of odd parity. The four objects that emerge are $000,011,101,110$. Every pair of questions admits every pair of answers. No collection of pairwise compatibility rules alone gives this world on those coordinates. One joint restriction creates a global distinction between possible and impossible triples.

## The scope of the construction

We use ordinary sets, finite strings, logic and counting in the surrounding mathematics. Inside the model the vocabulary and compatibility rules are primitive. State identity, properties, transformations, and their costs are derived or explicitly added. Calling a distinction primitive does not derive logic, a direction of time, probability, a cost model or an intervention policy from a single bit.

The default universe is finite and binary. Named answers matter when we interpret a particular task. Unoriented distinctions forget the polarity. All logarithms are base two, and $\oplus$ is addition modulo two. A sign means an element of $\{-1,+1\}$. Rank and inner products are real unless a different field is named. We take $\binom{m}{j}=0$ for $j>m$.

## How to read the claims

**Definitions** fix an interface and what a comparison holds constant. **Propositions** are deductions under those definitions, with proofs or constructions. **Experiments** measure selected finite cases. **Hypotheses** propose what the harness should try to falsify. These are mathematical proofs in prose and equations. The executable checks exercise finite examples. There is no proof-assistant certification or priority claim.

The central distinction is between the information a system preserves, the effort required to use it, and the behavior of an attempted edit. The response table is invariant under faithful changes of coordinates. A finite summary of a learned edit's effects is a candidate for matching features. Its adequacy is an empirical question.

# Objects as consistent intersections

Let $D$ be a finite index set. A literal is $(i,b)$ with $i\in D$ and $b\in\{0,1\}$. A partial profile $p$ is a partial function on $D$, identified with its graph. Let $\mathcal F$ be a family of forbidden partial profiles. Define the completion space and the extent of $p$ by
$$
X=\{x\in\{0,1\}^D:\ \forall f\in\mathcal F,\ f\nsubseteq x\},
\qquad [p]=\{x\in X:p\subseteq x\}.
$$
Allow $X=\varnothing$ for inconsistent specifications. Below, probability and dynamics examples assume a nonempty space. A profile is *locally clean* if it contains no forbidden pattern, *consistent* if $[p]\ne\varnothing$. If both $\{a=0,b=0\}$ and $\{a=0,b=1\}$ are forbidden, $\{a=0\}$ is locally clean and inconsistent.

**Proposition 1.** Maximal consistent partial profiles are exactly the members of $X$. Every such profile isolates a singleton.

**Proof.** Any consistent $p$ has a completion $x$. If a coordinate is missing, its value in $x$ extends $p$ consistently. A total valid profile admits no proper extension. Its only completion is itself. Hence
$$
\{x\}=\bigcap_{i\in D}[(i,x_i)].
$$
Here $[(i,b)]$ abbreviates the extent of the singleton literal. Intersecting conflicting literals gives the empty set. A partial profile can already have singleton extent if its other answers are forced.

## Deduction and distinguishability

For any set of literals $S$ take $\operatorname{cl}(S)$ to be the literals true in every completion of $S$. An impossible $S$ implies all literals by the empty universal quantifier. This operation is extensive and monotone. Closing adds only consequences, so it leaves the completions unchanged and is idempotent. A rule $S\Rightarrow(i,b)$ is sound exactly when $[S]\subseteq[(i,b)]$.

For $J\subseteq D$, write $x\sim_J y$ when $x|_J=y|_J$. A realizable observation determines a cell of this partition. Adding questions takes common refinements. For nonempty $X$ the minimum size of a separating $J$ is at least $\lceil\log |X|\rceil$ by counting, and may be larger when questions must come from $D$. With arbitrary new questions a binary numbering attains the bound.

# From questions to an algebra

A Boolean expression in the primitive literals denotes a subset of $X$. Implication is containment, negation is relative complement, conjunction is intersection and disjunction is union. Quotient expressions by equality of their extents.

**Proposition 2.** On finite $D$ this algebra is canonically isomorphic to $\mathcal P(X)$. Its atoms are the singleton completions.

**Proof.** The interpretation preserves Boolean operations and becomes injective on the quotient. Each singleton is expressible by Proposition 1, so each subset is a finite disjunction of singleton descriptions. No proper nonempty subset of a singleton exists. Conversely a set containing two points contains a proper nonempty singleton. The representation may be exponentially long.

A total consistent assignment to the whole algebra that preserves complements, intersections and the unit is evaluation at a unique point when $X$ is finite and nonempty. The atoms are mutually disjoint and their finite union is the unit, so exactly one receives value one. Membership in that selected atom's point fixes every other answer.

## Transformations act backwards on questions

A map $F:X\to Y$ sends states forward. A question $q\subseteq Y$ pulls back to $F^{-1}(q)\subseteq X$. Preimages preserve all Boolean operations and $(G\circ F)^{-1}=F^{-1}\circ G^{-1}$. On finite spaces every unit-preserving Boolean homomorphism $\mathcal P(Y)\to\mathcal P(X)$ arises uniquely in this way. The images of the singleton questions partition $X$. Send each $x$ to the unique $y$ whose image cell contains it.

For an unoriented distinction identify $q$ with its complement. Use oriented representatives during Boolean composition. Flipping one representative generally changes an AND unless the consuming rule changes too. In a learned dictionary both the feature and every use of its sign must be transported together.

## Beyond finite vocabularies

For infinite $D$, one can still define consistency by actual extendibility. The maximality proof remains valid. With finitary prohibitions and finite answer sets, compactness of the product space implies that satisfying every finite subfamily jointly suffices for a completion. A finitary expression can inspect only finitely many coordinates. Singleton profiles may require infinite intersections, so the full powerset conclusion need not survive. The finite cost bounds below require their stated finite hypotheses.

# Dynamics and effective computation

Take two disjoint copies of a vocabulary, present and next. Joint consistency rules define a relation $R\subseteq X\times Y$. Its effect on a set $U$ is the collection of possible successors. Compose relations by existentially identifying the intermediate profile.
$$
(S\circ R)(x,z)\ \Longleftrightarrow\
\exists y\in Y\ \bigl(R(x,y)\land S(y,z)\bigr).
$$
Associativity follows by quantifying the two intermediate states together. The identity relation equates each corresponding literal. A total deterministic transition requires exactly one successor at each state. Reversibility further requires exactly one predecessor. Empty, branching and merging relations are all consistent with the earlier axioms.

A named action $a$ chooses a transition $F_a$. We execute words from left to right, $F_{\epsilon}=\mathrm{id}$ and $F_{wa}=F_a\circ F_w$. This choice of composition order supplies temporal structure. A stochastic variant adds probabilities $K_a(x,y)\ge0$ summing to one in each row. It acts on real questions by conditional expectation. Composition is matrix multiplication. Predictions of individual means need not identify a joint law.

## What makes a rule executable?

On a fixed finite space any transition is specified by forbidding its false rows. This says little about efficient execution. A Boolean gate $z=\mathrm{NAND}(u,v)$ can be imposed by
$$
(u\lor z)\land(v\lor z)\land(\neg u\lor\neg v\lor\neg z).
$$
The first two clauses force $z=1$ if either input is zero. The third forces $z=0$ when both are one. A finite acyclic circuit gives one variable per gate and these local constraints. A topological pass computes the unique completion. Conversely a deterministic finite truth table can be expanded as a disjunction over positive rows and implemented with NANDs.

For unbounded input length one needs a uniform rule. For example, encode a tape cell by finitely many distinctions for symbol and optional machine state at the head. On well-formed configurations, the next cell is determined by its current cell and its two neighbors for a deterministic single-tape machine with unit moves. Forbid each incorrect local update. Specify a unique head initially and blank exterior. At any finite time only a finite interval needs simulation. Conversely a finite alphabet and effective finite-radius rule on this initialized tape can be simulated by scanning that interval. Universality here comes with an unbounded tape, effective rule and iteration. A fixed finite profile space alone is a finite-state machine.

# The response invariant

Fix a reachable state set $X$, named actions $\mathcal A$, named scalar sensors $G$ and tests $Q\subseteq\mathcal A^*\times G$. For $q=(w,g)$ define
$$
H(x,q)=g(F_w(x)),\qquad x\equiv_Q y\iff H(x,\cdot)=H(y,\cdot).
$$
A horizon of exactly $T$, at most $T$, and all finite words give different experiments. A test may include a current reading using the empty word.

**Proposition 3.** A bijective recoding $P$ with $F'_a=PF_aP^{-1}$ and $g'=gP^{-1}$ preserves $H$ up to relabeling states. An injective embedding has the same property on its image when the update commutes there.

**Proof.** Induction gives $F'_w(Px)=P F_w(x)$. Evaluating $g'$ cancels $P$. Additional unreachable codes are irrelevant. Equivalent duplicate rows may divide an original state's probability mass without changing weighted second moments.

## Minimal observable dynamics

Suppose prefixing any test by any action stays within $Q$. Then $x\equiv_Q y$ implies $F_a(x)\equiv_Q F_a(y)$ since each successor comparison is a prefixed test. The quotient has well-defined actions, and the current sensor is well-defined if its empty-word test is present. If $Q$ contains all such futures, the quotient is an exact realization of the external behavior.

With $m$ distinct rows any exact deterministic memory that must answer each allowed test needs at least $\lceil\log m\rceil$ bits. Merging two distinct rows loses a distinguishing query. An arbitrary binary index of the classes suffices for static queries, and also for updates under the closure condition. This ignores the size of the decoder and transition table.

With a fixed start state the full labeled table on *histories* determines the minimal accessible machine up to renaming. Merge equal history rows and append an action to update. The association by histories is a bijection between any two minimal reachable realizations because each realizes exactly the same residual behaviors. An unordered list of rows can omit the information about which row belongs to which history.

**Boundary case.** With only the current first-bit sensor on two bits, $00$ and $01$ agree. Swapping the bits distinguishes them immediately. Static equality alone need not support an update.

# Geometry of access and exact realization

Let states and tests be drawn independently with probabilities $\mu,\nu$. Drop zero-weight rows and columns for this risk. For a finite table let $\bar H(q)=\sum_x\mu(x)H(x,q)$ and
$$
M_{xq}=\sqrt{\mu(x)\nu(q)}\bigl(H(x,q)-\bar H(q)\bigr).
$$
The singular values of $M$ survive relabeling with the measures carried along. Splitting duplicate rows preserves $M^\top M$ when their weights sum to the original weight.

**Proposition 4.** Choose any real vector $z(x)\in\mathbb R^d$ before the query is known. Allow one affine decoder $b_q+w_q^\top z$ per query. Then
$$
\inf_{z,b,w}\mathbb E_{\mu\times\nu}(H-b_q-w_q^\top z)^2
=\sum_{i>d}\sigma_i(M)^2 .
$$
**Proof.** Center $z$ and optimize the intercept at the column mean. The weighted centered prediction has rank at most $d$. Projecting onto any $d$-space captures at most the sum of the leading $d$ squared singular values by the variational principle. The truncated singular decomposition achieves it. Its left vectors of positive singular value are orthogonal to $\sqrt\mu$, so unweighting on the positive support gives centered features. This proves equality. Dependent sampling can require a different weighted approximation problem.

## When the representation can also update

For finite $X$ and *all* futures, let $V$ be the span of the constant function $1$ and every response column. Set $r=\dim V-1$. This equals the dimension of the centered column span under any full-support state measure. The definition makes sense even for infinitely many tests.

**Proposition 5.** The exact minimum dimension for affine dynamics with affine sensors and arbitrary initial encoding is $r$.

**Proof.** Such a system makes every future response affine in the initial features, hence $r\le d$. Choose $r$ response functions forming a basis modulo constants and encode $x$ by their values. Composing a basis function with $F_a$ is a prefixed response, hence an affine combination of that basis. Stack these combinations as the update for $a$. Current sensors are affine for the same reason. The realization may merge observationally equivalent states. A finite truncation, a low-rank approximation or a nonlinear sensor invalidates parts of this argument. Exact affine dimension and exact memory in bits measure different resources.

# A small machine with many possible answers

Store $n\ge2$ bits $x_0,\dots,x_{n-1}$ and an accumulator $p$. Set $(Rx)_i=x_{i+1\bmod n}$ and read $(-1)^p$. Compare two systems using these actions.
$$
\begin{aligned}
A(x,p)&=(Rx,p\oplus x_0),\\
B(x,p)&=(Rx,p\oplus x_1),\\
C(x,p)&=(R^{-1}x,p\oplus x_{n-1})=A^{-1}(x,p).
\end{aligned}
$$
Rotation conjugates $A$ and $B$. Reflection $i\mapsto n-1-i$ conjugates $A$ and $C$. Both recodings preserve the sensor. All initial states are allowed. The first $n+1$ readings along repeated $A$ give $p$ and each $x_i$ by consecutive sign ratios. Both systems therefore need exactly $n+1$ persistent bits for all futures.

**Proposition 6.** Under uniform states the exact-horizon response ranks for $0\le t\le n-1$ are $t+1$ for $(A,C)$ and $2^t$ for $(A,B)$. Their all-horizon ranks are $2n$ and $2^n$.

**Proof.** $A^n$ adds the full payload parity to $p$, and $A^{2n}$ is identity. Its $2n$ responses use the successive prefix masks and their complements. They are distinct. A length-$t$ word in $A,C$ yields exponents $-t,-t+2,\ldots,t$, distinct modulo $2n$ for $t<n$.

In the second system, substituting $B$ at step $i$ toggles the result by $x_i\oplus x_{i+1}$. The first $t<n$ differences are independent over $\mathbb F_2$ by elimination from one end of the path. At $t=n-1$ they span all even-weight masks. At $t=n$ the span is unchanged but the base mask has opposite weight parity. Together the horizons yield every payload mask multiplied by the accumulator sign. Distinct signs are orthogonal since flipping a bit of their difference cancels the inner product in pairs. All are centered.

**Numerical consequence.** At $n=10,t=9$ the ranks are 10 and 512. With uniform words the best 16-feature affine losses are zero and $1-16/512=31/32$. The recurrent update uses eleven bits in either system. Degree-$r$ polynomial readouts on $d$ features have at most $\binom{d+r}{r}-1$ nonconstant monomials, giving the spectral lower bound at that larger dimension. Arbitrary nonlinear decoding is outside that bound.

![Response rank by horizon on a logarithmic scale](horizons.pdf)

*Horizontal axis in actions. The rank scale is logarithmic. Both systems use eleven bits.*

# Temporal growth and workload

Two variants distinguish how many responses exist from how often and how quickly they become relevant. Each uses all input states with uniform weight.

## Fast growth on a finite field

In $K=\mathbb F_{2^n}$ for $n\ge3$, choose a primitive $a$. Let $A(x)=x^2$, $B(x)=a x^2$, $C=A^{-1}$ and observe $(-1)^{\operatorname{Tr}(a^2 x)}$ with the absolute binary trace. For multiplication $M_a$, $B=M_a^{-1}AM_a$. This conjugacy compares transitions. It does not generally fix the sensor. Inversion preserves cycle type.

The nonzero linear functionals $\operatorname{Tr}(cx)$ are distinct in $c$. Indeed the trace polynomial $\sum_{i=0}^{n-1}x^{2^i}$ is nonzero of degree less than $|K|$ and has values in $\mathbb F_2$. Multiplication by any nonzero coefficient permutes the field. Thus the trace pairing is nondegenerate. Frobenius orbits of $a$ and $a^2$ have length $n$ since $2^n-1$ cannot divide $2^j-1$ for $0<j<n$. Under $A,C$ the sensor coefficients run over one such orbit. In the conjugate coordinates for $B$ the coefficient is $a$. Each action alone therefore has response rank $n$.

A length-$t$ word in $A,B$ maps $x$ to $a^j x^{2^t}$ with $0\le j<2^t$, since each next action doubles $j$ and optionally adds one. Distinct multipliers yield distinct orthogonal sign responses. The rank is $\min(2^t,2^n-1)$ through $t=n$.

## Slow growth under two involutions

Take a phase bit $p$, payload $x$, and primitive linear shift $L$. Both actions toggle phase. The first leaves $x$ fixed. The second applies $L$ when $p=0$ and $L^{-1}$ when $p=1$. Both are fixed-point-free involutions. Read the sign of a chosen nonzero linear bit of $x$.

Index responses by $j$ modulo $2^n-1$, using $L^j x$ for phase zero and $L^{-j}x$ for phase one. Precomposition sends $j$ to $-j$ or $1-j$. These generate every residue. Each phase gives orthogonal characters. The orbit has exponential size while a word of length $t$ can move at most $t$ from zero before reducing modulo the period. At $n=8$, all 255 responses have positive probability after 256 fair actions. Only 27 carry 90 percent of the energy. The workload matters even with the same exact rank.

# Persistent storage and bounded reads

The ring supplies every parity when $p=0$ and the last two horizons are allowed. Abstract the payload as $x\in\{0,1\}^n$. Store any fixed binary code $z(x)$ of $d$ bits. Each nonempty mask $S$ asks for $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$. Its decoder may adaptively inspect at most $s$ stored bits with unlimited computation, $1\le s\le n$. All inputs and masks are uniform and independent.

**Proposition 7.** With $D_s(d)=\sum_{j=1}^s\binom dj$, average squared error is at least
$$
\max\{0,1-D_s(d)/(2^n-1)\}.
$$

**Proof.** A leaf of a depth-$s$ decision tree has an indicator that is a product of at most $s$ literals in storage coordinates. Summing leaf values times indicators and reducing powers gives degree at most $s$. After centering all predictions lie in the same space of dimension at most $D_s(d)$. Apply Proposition 4 to the $2^n-1$ orthonormal signs. For sign outputs the squared error equals four times the probability of a mistake.

Exact answers require $D_s(d)\ge2^n-1$. Injectivity gives $d\ge n$. Using $\sum_{j=0}^s\binom dj\le(ed/s)^s$ gives $d\ge(s/e)2^{n/s}$. The inequality follows by evaluating $(1+s/d)^d$ and bounding each power through degree $s$ below by $(s/d)^s$. Conversely split the payload evenly into $s$ blocks. Store every nonempty parity per block. One read from each relevant block and a product answer every query. This uses at most $s(2^{\lceil n/s\rceil}-1)$ bits.

## One extra stored bit

At $d=n$ one needs $s=n$. At $d=n+1$, binomial symmetry forces $s\ge\lfloor(n+1)/2\rfloor$. Store the raw bits plus their global parity. Read either the requested subset or its complement and the extra bit. The worst cost is exactly the lower bound. Updating one raw bit changes two stored entries. A single additional distinction can substantially change accessibility with no change in the underlying observable objects.

# Rewrite costs for a fixed code

Use signs for stored bits. Define $u_i=\mathbb E_x\,d_H(z(x),z(x\oplus e_i))$ and $u=n^{-1}\sum_i u_i$. This counts changed entries for a canonical, history-independent code. A real cache can incur additional computation, addressing, and rebuild costs. Let $g_A=\prod_{j\in A}z_j$ and $\Delta_i f(x)=(f(x)-f(x\oplus e_i))/2$.

**Proposition 8.** Exact sign decision trees of depth $s$ satisfy
$$
2^{n-1}\le u_i\sum_{j=0}^{s-1}\binom{d-1}{j}.
$$
**Proof.** Extend each tree to the whole storage cube with sign leaves. Its storage Fourier coefficient vector has squared norm one and support of degree at most $s$. For $S\ni i$, $\Delta_i\chi_S=\chi_S$. Substitute the tree expansion, take inner product with $\chi_S$ and apply Cauchy--Schwarz to obtain $1\le\sum_{|A|\le s}\langle\chi_S,\Delta_i g_A\rangle^2$. Sum over $S\ni i$. Orthogonality bounds each inner sum by $\|\Delta_i g_A\|_2^2$, the probability the product changes. Union bound over its factors, then count subsets containing each factor. For mean conditional error $p_i$ multiply the left side by $\max(0,1-2p_i)^2$, using correlations and Jensen's inequality.

## Removing the storage parameter

For fixed $s$ even unrestricted $d$ needs $u=\Omega_s(2^{n/s})$. Set $\tau=2^{-s}$, choose $0<\delta<1/2$ with binary entropy $H_2(\delta)<1/s$, and put $c=\delta\tau^2/(4s)$. A storage bit is heavy if its total raw influence is at least $cn$. There are $h\le u/c$ such bits. Each tree has Fourier coefficient absolute sum at most $2^s$ by expanding leaf indicators. Each parity thus correlates by at least $\tau$ in magnitude with a product of at most $s$ bits.

Write that product as heavy part $G$ times light part $J$. Influence of $J$ is at most $scn$ by union bound. Since influence equals $\sum_S |S|\widehat J(S)^2$ by the derivative formula, its mass above degree $\delta n$ is at most $\tau^2/4$. Thus $|\langle G\chi_S,J\rangle|\ge\tau$ forces at least $\tau^2/4$ of $G$'s Fourier mass within Hamming radius $\delta n$ of $S$. The counting argument continues in the next section.

# Counting reusable distinctions

For a fixed $G$, summing the ball masses over centers counts each Fourier coefficient's squared weight once per point in a ball. Its size is at most $2^{H_2(\delta)n}$, by weighting the binomial expansion with success probability $\delta$. When all $s$ factors are heavy, $J=1$, and Parseval alone allows at most $\tau^{-2}$ masks per product. All remaining products have at most $s-1$ heavy factors. Hence
$$
2^n-1\le \tau^{-2}\binom hs+
4\tau^{-2}2^{H_2(\delta)n}\sum_{j=0}^{s-1}\binom hj.
$$
If $h=O_s(2^{n/s})$, the second term is $o(2^n)$, forcing $h=\Omega_s(2^{n/s})$. Larger $h$ already suffices for the bound on $u$. The balanced block construction changes $2^{b-1}$ entries when one raw bit in a block of size $b$ flips. This matches the exponent.

The same order holds for fixed positive average sign correlation $\alpha$. At least $\alpha/(2-\alpha)$ of masks have correlation at least $\alpha/2$. Apply the argument to those masks with $\tau=\alpha/2^{s+1}$. Constants depend on $s,\alpha$. The argument charges changed binary entries under a specific update distribution. It gives no corresponding bound for arbitrary precision neural activations, history-dependent stores, or general dynamic data structures.

## Turning the tradeoff into a learning problem

For history $h_t$, maintained library $L_t$, query $q_t$, and request-dependent decoder $r$, a possible training goal is
$$
\mathbb E\sum_t\gamma^t\bigl[
\ell(r(L_t,q_t),y_t)+\lambda_r R_t+\lambda_w W_t+
\lambda_b B_t+\lambda_c C_t\bigr].
$$
Here $R,W,B,C$ count reads, rewrites, rebuilds and selection compute in declared units. A storage cap is a separate constraint. A policy may use past observations but cannot see a future query when it chooses a pre-query state. The earlier cache pilot varied reads and rewrites under a synthetic tariff. It omitted several costs. It motivates measuring reuse and lifetime conditional on the workload. It gives no speed claim for the neural experiments.

# Local consistency and transition width

For a nonempty Boolean relation $R\subseteq\{0,1\}^m$, let
$$
C_k(R)=\{z:\ \pi_J z\in\pi_JR\text{ for every }J\subseteq[m],\ |J|\le k\},
\qquad w(R)=\min\{k:C_k(R)=R\}.
$$
Each projection may have its own witnessing row. Equivalently, $w$ is the largest minimum number of positions needed to certify that a false row is impossible. The full relation has width zero. Each forbidden pattern is one CNF clause, and a violated clause pins such a pattern. This proves equivalence to minimum clause width without extra variables.

For a permutation $F$ of $2^n$ states, use the graph on $2n$ bits. Minimize over all common bijective $n$-bit encodings at both times. This recoding-invariant width ignores translation cost. One action's conjugacy class is determined by its cycle lengths since matching cycles in order gives a conjugacy. Width is at most $n+1$ by checking each output against the whole input.

**Proposition 9.** Width at most two for a permutation graph in given coordinates is equivalent to a signed coordinate permutation. Existential auxiliary bits do not enlarge this class.

**Proof.** Any relation of width two is closed under coordinatewise majority of three satisfying rows. For any one or two positions some row supports both majorities. Projecting away auxiliaries preserves closure by taking majorities of witnesses. For a nonconstant output choose adjacent inputs $a,b$ with opposite answers, differing at position $i$. For any $z$, the input majority of $a,b,z$ is whichever endpoint agrees with $z_i$, while the output majority equals the answer at $z$. The bit is thus a copy or complement of $z_i$. Bijectivity uses every input once. Conversely signed copies have binary tests.

## A cycle obstruction

For a nonidentity permutation let $\alpha(F)=\sum_C\lfloor |C|/2\rfloor$ over cycles. This is the largest set containing no point with its successor. At a moved $a$, exclude the false row $(a,a)$ by pinning $w$ coordinates. States agreeing with $a$ on the corresponding raw positions form a subcube of size at least $2^{n-w}$. It contains no successor pair, so $w\ge n-\log\alpha(F)$ in every encoding. For a nonidentity approximation $G$ disagreeing on fraction $\varepsilon$, remove those points from the analogous subcube to get $2^{-w(G)}\le\alpha(F)/2^n+\varepsilon$.

# Hidden witnesses and one swap

A single transposition has $\alpha=1$, hence minimum width at least $n$. For $n\ge3$, label the exchanged states by zero controls and targets $00,11$. Copy all $n-2$ controls. If any control is one, require the two targets to copy, using ternary tests per control. Otherwise set $(u',v')=(\neg v,\neg u)$ using binary equations guarded by the disjunction of controls. This fixes the other two target patterns and has width $n$. For $2^r$ disjoint swaps and no other motion, use one swap on $n-r$ bits times identity. The exact minimum is $\max(2,n-r)$, using inversion or coordinate exchange for one or two active bits.

**Proposition 10.** If $R(v)\iff\exists z\in\{0,1\}^h\,\Psi(v,z)$ with CNF width $k$, then
$$
w(R)\le B_k(h)=\sum_{j=0}^{k-1}(k-j)\binom hj.
$$
**Proof.** Substitute a false visible row and choose a minimal unsatisfiable subset of remaining clauses. Each has a private hidden assignment falsifying only that clause in the subset. Their violation indicators are linearly independent by evaluation at those witnesses. Indicators of at most $j$ hidden literals are multilinear polynomials of degree at most $j$. Their count is at most $\sum_{r=0}^j\binom hr$. Pinning the original visible literals of the selected clauses already forces contradiction. Each clause with $j$ hidden literals costs at most $k-j$ pins. Sum the cumulative counts through $k-1$ to obtain the formula.

## Sharp asymptotics

For a single swap at fixed $k\ge3$ put $d=k-1$. The last bound forces $h\ge(d!\,n)^{1/d}-O_k(1)$. For the converse swap labels zero and one. Copy the $n-1$ controls and impose $y_0=x_0\oplus b$. Require $b$ to imply all controls zero. The remaining constraint is the OR of $b$ and all controls.

Take least $H$ with $\binom Hd\ge n$. Assign the $n$ literals to distinct $d$-subsets of $H$ selectors. Require exactly $d$ selectors. If a designated subset is selected, force its literal true and each earlier literal false in separate clauses. Forbid padded subsets. These clauses have width at most $d+1$. The selected subset identifies the first true literal, making the witness unique.

# A bound on local proof search

To implement exactly $d$ selectors with small overhead, lay $H$ indices on a square of side $\lceil\sqrt H\rceil$. Use $d$ ordered marks, each with a one-hot row and column. For a list $q_1,\ldots,q_s$, use tails $t_1=1,t_{s+1}=0$, $t_j\leftrightarrow(q_j\lor t_{j+1})$ and prohibit $q_j\land t_{j+1}$. These ternary constraints force exactly one choice and give unique tails.

Each mark's row and column imply its selector, with padding forbidden. Adjacent marks have nondecreasing rows by row-to-tail implications. A tie bit is forced on equal rows. A tie and a specified first row force that same second row. A tie and first column $j$ force the next column tail $j+1$. Thus positions strictly increase. Forbid all $(d+1)$-subsets of selectors being true. The marks now enumerate exactly the selected indices and are unique. This costs $O_k(\sqrt H)$ extra bits. Hence even with unique witnesses the optimum is $((k-1)!\,n)^{1/(k-1)}(1+o(1))$. Clause count is unrestricted.

## Unit refutation

For $k\ge 2$ fix a complete false visible row. Permit a binary decision tree on hidden bits with at most $L$ leaves. Each leaf must refute by unit propagation. No learned clauses are shared. If this works on every false row, then
$$
w(R)\le\min\{B_k(h),\ L[k+(k-2)h]\}.
$$
At a contradictory leaf trace only necessary reasons backwards. For $r$ propagated variables keep $r$ reasons and the final conflict. Each propagated variable occurs in its own reason and a later clause. At most $k(r+1)-2r$ visible occurrences remain. Pin their union over leaves. Every hidden assignment follows a branch on which the same conflict persists. This proves the bound.

For one swap with $L=1$ the optimum is $\max(0,\lceil(n-k)/(k-2)\rceil)$ for $k\ge3$. In the two-target construction replace groups of $k-1$ controls in the long guard by a forced OR bit until at most $k-2$ literals remain. Each step saves $k-2$ positions. Keep the per-control implications. Every helper is forced by the complete input, and a false pair is refuted. Small one- and two-bit swaps already use binary clauses. Hidden witnesses here are local to a row. They do not measure persistent working memory.

# Trading search for representation

**Proposition 11.** For a swap, fixed $k\ge3$ and leaf budget $L\ge1$, the optimal hidden-bit count as $n$ grows is
$$
\Theta_k\!\left(n/L+n^{1/(k-1)}\right).
$$
The two previous bounds give the lower order. In detail the degree bound gives the root term, and the leaf bound gives $(n/L-k)/(k-2)$ when positive. If $n/L$ is bounded, the root term absorbs it.

For the upper bound let $d=k-1$. Use the construction with $b$ and a long OR. Lay the $n$ literals on a $d$-axis grid. The first $d-1$ axes have size
$$
s=\max\{1,\lfloor\min(L^{1/(d-1)},n^{1/d})\rfloor\}.
$$
The last size is $\lceil n/s^{d-1}\rceil$. Give each axis one-hot choices and tails. A selected cell forces its literal true. For each real cell and axis $j$, if all earlier coordinates agree and the selected coordinate at $j$ is strictly greater than that cell's, force its literal false. Use the corresponding tail. This enforces the lexicographically first true cell. Forbid padding.

There are $O_k(n)$ clauses. The selector cost is $O_k(s+n/s^{d-1})=O_k(n/L+n^{1/d})$. Once a visible pair is fixed, $b$ is forced by XOR. Apart from immediate contradictions the only false case is the all-false OR. Branch in order on all but the last choice of each of the first $d-1$ axes, stopping an axis at its first true bit. If all earlier bits are false, its final bit is forced. This uses at most $s^{d-1}\le L$ leaves. Each prefix forces all final-axis choices false, contradicting the one-hot condition by propagation.

## What the finite checks establish

Enumeration on three bits gives 6, 16 and 0 conjugacy classes of minimum widths 2, 3 and 4. On four bits these counts are 9, 218 and 4. The four exceptions have a single nontrivial cycle of length 2 through 5. Certificates and an exhaustive exception search accompany the text. A separate checker counts completions and refutation leaves for 30 small encodings. These computations check finite instances. The asymptotic statements rely on the proofs above. Scanning the OR is easy for an unrestricted procedure.

# Description cost under a common code

Let $N=2^n$. For ordered systems $F,G$ with $a$ named permutation actions use the metric
$$
\rho(F,G)=\min_{P}\frac1{aN}\sum_{j=1}^a\sum_x
{\bf1}\{P F_j(x)\ne G_j(Px)\}.
$$
The minimum uses one bijection across all actions. On simultaneous conjugacy classes this is a metric. Composing alignments proves the triangle inequality. Let $K(\varepsilon)$ be the base-two logarithm of the minimum number of radius-$\varepsilon$ balls covering the family. It measures worst-case one-step description cost.

**Proposition 12.** For one action and sufficiently small $\varepsilon\ge0$, with $1/0=\infty$,
$$K(\varepsilon)=\Theta(\min(\sqrt N,1/\varepsilon)).$$

**Upper bound.** Write increasing distinct cycle lengths $d_i$ with multiplicities $b_i$ and gaps $g_i=d_i-d_{i-1}$, $d_0=0$, for $1\le i\le D$. Then $D\le\sqrt{2N}$ and both $\sum i b_i$ and $\sum(D-i+1)g_i$ are at most $N$. Arithmetic-geometric mean and $D!\ge(D/e)^D$ bound each sum of log multiplicities or log gaps by $D\log(eN/D^2)=O(\sqrt N)$. Encode each integer with its binary expansion prefixed by one fewer zero than its bit length. This gives the exact bound.

For $\varepsilon>0$ take $M$ the next power of two at least $(4/\varepsilon)^2$. If $M>N$ use the exact bound. Otherwise $t=N/M$ is integral. For $d\le\sqrt M$ keep $t\lfloor b_d/t\rfloor$ cycles. Fewer than $t\sqrt M$ short cycles and at most $N/\sqrt M$ long cycles remain. Their total mass is divisible by $t$. If nonempty, cut them once each, concatenate and split into $t$ equal cycles, changing at most $2N/\sqrt M+t\le\varepsilon N$ edges. The result is a permutation on $M$ labels times identity on $t$ labels.

**Lower bound.** Set $r=\lfloor c\min(\sqrt N,1/\varepsilon)\rfloor$ with $0<c<1/64$. For each length $2,\ldots,r+1$ choose zero or $\lfloor N/(2r^2)\rfloor$ copies and fill with fixed points. For $r\ge2$ they fit. Greedy deletion of Hamming balls of radius below $r/4$ leaves $2^{\Omega(r)}$ choices pairwise differing in at least $r/4$ positions. Changing $q$ edges destroys at most $q$ cycles and creates at most $q$. The separation is at least $1/(32r)>2\varepsilon$. For bounded small $r$, identity and a derangement suffice.

# Why two maps can cost much more

**Proposition 13.** For pairs of named full $N$-cycles under one common code and fixed $0\le\varepsilon<1/2$,
$$K_{\mathrm{pair}}(\varepsilon)=\Theta_\varepsilon(N\log N).$$
There are $((N-1)!)^2$ labeled pairs. A center has at most $N!$ labelings, and for each, at most $2^{2N}N^{2\varepsilon N}$ approximate tables by choosing changed positions and replacements. Taking logarithms gives at least $(1-2\varepsilon)N\log N-O(N)$ bits. Storing both tables suffices. At $\varepsilon\ge1/2$ align the first cycle and ignore the second. Individually, both actions are conjugate to increment.

## Conversion to hidden bits

With $v=2n+h$ variables, width $k$ gives $O_k(v^k)$ possible clauses and at most $2^{O_k(v^k)}$ conjunctions per action. Include only descriptions giving one output per input. The packing proof for one action permits even deterministic nonpermutation centers, by triangle inequality. The pair counting proof also permits these centers. Thus for fixed $k\ge3$ the worst exact one-action auxiliary count is $\Omega_k(N^{1/(2k)})$. The pair lower bound for fixed $\varepsilon<1/2$ is $\Omega_{k,\varepsilon}((N\log N)^{1/k})$.

Both orders are attainable. For a table of $T$ addresses and $W=O(\log T)$ output bits put $L=(TW)^{1/k}$. Round the address space up to a power of two. Divide address bits into $k$ chunks with about $L$ values on each of the first $k-1$ and $L/W$ on the last. Binary prefix gates compute all chunk indicators in linear cost in their alphabet sizes. For every last value and output position form indicators including the proposed output bit value. A width-$k$ clause for each address and output position forbids the matching first $k-1$ chunks together with the last indicator for a wrong value. Helpers are uniquely forced. This uses $O_k(L)$ bits. Apply directly to two successor tables.

For one action, pack whole gap and multiplicity records greedily in blocks of $10(n+1)$ bits. Each record costs at most $4n+2$, so all but the last block are at least half full. Consecutive cycles in sorted groups occupy consecutive label intervals. Add the starting length, interval, and count per block. Guess a unique valid block address, fetch its contents and check its interval, excluding padding. Parsing and incrementing within the relevant cycle take polynomially many gates in $n$. With $T=O(\sqrt N/n)$ padded blocks and $W=O(n)$ the cost has the required order. This counts arbitrary tables and unrestricted clauses. It gives no separation of P and NP.

# Latent features and the E2 family

An oriented feature is a binary function $D:X\to\{0,1\}$. For a library $D_1,\ldots,D_m$ write $Z(x)=(D_1(x),\ldots,D_m(x))$. A task $f$ factors through this library if there is a function $r$ with $f=r\circ Z$. The cost of learning and executing $r$ can dominate when $Z$ is sufficient.

**Proposition 14.** Simultaneous factorization of a family of tasks is possible exactly when equality of library values implies equality on all those tasks.

**Proof.** Necessity follows by applying each decoder. For sufficiency define each decoder at a realized code by evaluating the task on any representative. The condition makes this well-defined. Fill unused codes arbitrarily. One may permute or complement features and adjust decoders without changing any answer. More generally, any bijection of realized codes works if decoders are unrestricted. Semantic uniqueness needs additional assumptions.

## The experimental generator

Draw 18 uniform bits. Partition them into six disjoint triples. On each choose a balanced non-affine Boolean function. Of $\binom84=70$ balanced tables, 14 are signed nonconstant parities. The other 56 make 28 complement classes. The six resulting bits are independent and uniform. A source graph on six feature vertices supplies six edges. Each edge reads a pair of features with independent fixed complement flags and returns their AND.

In E2 the graph consists of two triangles. In E2+ it is a random spanning tree with one additional edge. Source examples supply a label for one head. E2+ takes each of the nine remaining pairs and generates two targets, signed AND and XOR. The graph and signs are withheld from the learner. For the connected graph's first archived world, counting input positions from one,
$$
A=x_{16}\oplus(x_3\land x_{12}),\qquad
C=\neg\big((x_5\land x_{14})\lor(\neg x_5\land x_{13})\big).
$$
The six source heads are $\neg A\land B$, $B\land\neg C$, $\neg B\land D$, $C\land\neg E$, $C\land F$, $D\land E$. New tasks include $A\land C$ and $A\oplus C$. Even perfect source predictions can omit information. When all other bits are fixed and $B=0$, varying $A$ changes no source head in this world, yet changes $A\oplus C$. Model logits may retain information that thresholded heads discard.

# Why the spectral control succeeds

For a uniform binary cube write $\chi_m(x)=(-1)^{m^\top x}$ over $\mathbb F_2$ in the exponent. The Fourier coefficient of a real function $f$ is $\widehat f(m)=\mathbb E[f(X)\chi_m(X)]$. Orthogonality follows by pairing inputs differing in a coordinate of the difference mask. These $2^n$ functions form a basis, so squared coefficients sum to mean squared magnitude.

**Proposition 15.** A balanced, non-affine three-bit sign gate has four nonzero coefficients of magnitude $1/2$. For disjoint such gates $g,h$ oriented so one means true, the signed AND $2{\bf1}\{g=h=1\}-1$ has, apart from the constant, eight coefficients of magnitude $1/4$ and sixteen of magnitude $1/8$.

**Proof.** Balance removes the constant. Two balanced three-bit signs disagree an even number of times, so correlations with nonconstant characters are multiples of one half. Magnitude one would be a signed parity. Parseval leaves exactly four nonzero terms. Now expand the signed AND as $(g+h+gh-1)/2$. The supports of the two main terms and their product are disjoint, and the product masks are distinct. Complementing a gate preserves coefficient magnitudes.

## Recovery and failure

In the population the eight leading nonconstant terms of each head belong to its two constituents. Group those masks by the heads in which they occur. In a simple connected graph on more than two vertices no two vertices have the same set of incident edges. Identical incidence would require an isolated edge or isolated vertices. Thus the groups identify the six supports in frequency space. Coefficient signs in one incident head give the feature up to complement. At finite sample size this ordering can fail. The reference keeps ties at the cutoff.

For $x'=Px$ with $P$ binary and invertible, mask $m$ becomes $P^{-\top}m$. The character agrees pointwise on corresponding samples. The empirical coefficient multiset therefore survives any such recoding. Recovering a full spectrum requires $2^n$ slots in the reference implementation. A generic nonlinear bijection need not send characters to characters. For example $z_1=x_1\oplus(x_2\land x_3)$, $z_i=x_i$ otherwise, converts that four-term gate to a single coordinate. Information survives while the simple extraction prior changes. A network retrained on recoded inputs also faces a different acquisition problem.

# A distinction through its consequences

Separate a partition of examples from a procedure for changing it. Let $h=e(x)$ be a model state and $r_q(h)$ a scalar answer. For candidate feature $i$, nominate maps $I_i^0,I_i^1$ on a declared intervention domain. They attempt to set opposite sides. In a known simulator the reference setting $S_i^b$ replaces a latent value and leaves the other latent coordinates fixed when this is feasible. A constrained world may have no such operation or many lifts to raw inputs.

For pre-edit context $C$ and supported values $c$, define
$$
\Phi_i(c,q)=\mathbb E\big[r_q(I_i^1h)-r_q(I_i^0h)\mid C=c\big].
$$
Store both branch means as well when offsets matter. A flip relative to the current state is a different estimand. Its sign depends on the starting side. A group sweep in the matching experiment compares uniform averages over two sets of raw inputs. An activation shift in the edit experiment proposes a single transition. They implement different tests.

**Proposition 16.** Let $P$ be a bijection on a state domain containing the original and intervened states. Transport the state distribution, context, decoder and intervention by $h'=P(h)$, $C'=C\circ P^{-1}$ for state-defined context, $r'_q=r_q\circ P^{-1}$, $I_i^{\prime b}=PI_i^bP^{-1}$. Then every response agrees pointwise and so does $\Phi$. Exchanging both side labels reverses the signed difference.

**Proof.** Substitute to obtain $r'_q(I_i^{\prime b}(Ph))=r_q(I_i^b h)$. Conditional expectations agree on the same supported cells. For $P(h)=Mh+a$ an additive direction $v$ becomes $Mv$. In general $P(h+v)-P(h)$ varies with $h$. Keeping the same intervention algorithm after a nonlinear reparameterization need not transport the edit.

## Cancellation and identifiability

For outputs $A\land B,A\oplus B,B$, setting $A$ from zero to one gives differences $(0,1,0)$ when $B=0$ and $(1,-1,0)$ when $B=1$. At uniform $B$ the mean XOR effect disappears. Marginal effects can miss essential structure. Even full signed differences omit common offsets. Equality of both interventional response tables pointwise on a complete interface specifies equivalence on those tests. It cannot confer unique physical identity on redundant circuits.

# Matching, estimation and rejection

Encode each candidate's supported context-by-query effects as a vector $v_i$, applying identical weights to corresponding cells. Fix answer units and align the query vocabulary independently of the test set. For common norm and permitted polarity changes use
$$
d_{\pm}(u,v)=\min\{\|u-v\|,\|u+v\|\}.
$$
This is a metric on sign orbits. For the triangle inequality compose minimizing signs and apply the ordinary triangle inequality. Zero distance means equality up to sign. It becomes a pseudometric on candidate features when different features can have the same vector.

**Proposition 17.** Suppose each fixed profile estimate has simultaneous norm error at most $\eta$. Then each estimated distance has error at most $2\eta$. If the observed nearest candidate beats the runner-up by more than $4\eta$, the population winner is the same. For assignments with exactly $m$ matched pairs a gap above $4m\eta$ suffices for minimum total distance.

**Proof.** Use the triangle inequality in each direction and minimize over signs. Each assignment's summed cost changes by at most $2m\eta$. Comparing two such costs doubles the bound. This statement concerns the specified metric. Normalizing tiny vectors can amplify noise. A cosine-based experiment needs bounds for its normalized features or scores.

For fixed profiles with $J$ scalar cells in total, each measured with at least $N$ independent samples of a difference in $[-1,1]$, the bounded-variable exponential inequality and union bound give simultaneous entrywise error at most
$$
\sqrt{2\ln(2J/\delta)/N}
$$
with probability at least $1-\delta$. This also bounds a normalized weighted root-mean-square norm. It assumes fixed cells and a fixed candidate list or fresh estimation data conditional on their selection. Repeated outputs on one input are correlated. Do not count them as separate worlds.

## What a successful match means

The experiment maximizes absolute cosine under a one-to-one assignment, infers orientation on calibration inputs and evaluates on new contexts. Mean head profiles alone may distinguish every feature because the task graph already gives it a unique set of readers. To test the value of context, deliberately create equal marginal signatures, polarity reversals, missing candidates and duplicate features. Permit unmatched features in a general harness. Fix rejection costs on development data. Pairing independently trained copies of one architecture is a first check. Cross-architecture equivalence remains a hypothesis.

# Measurement and training

Let $Y$ be a source answer, $Y^*$ its simulator counterfactual, and $\hat Y,\hat Y'$ pre- and post-edit model answers. Partition cells into required changes $M=\{Y^*\ne Y\}$, blocked cases $B$ where the head uses the edited feature but $Y^*=Y$, and unrelated cases $U$. The new campaign estimates
$$
\begin{aligned}
J_M&=\Pr(\hat Y=Y,\ \hat Y'=Y^*\mid M),\\
J_B&=\Pr(\hat Y=Y,\ \hat Y'=Y^*\mid B),\\
L_U&=\Pr(\hat Y'\ne\hat Y\mid U).
\end{aligned}
$$
Average within each gate and then across gates with defined denominators, finally across worlds. A missed gate gets a no-op. Also report coverage, initially wrong answers and all-head agreement. The historical changed-answer metric only required $\hat Y'=Y^*$. It can credit a model that was already wrong and never changed.

Use inferred bits $\widetilde D_i$ to fit a probe $\hat D_i$ and a direction $v_i=\mathbb E[h\mid\widetilde D_i=1]-\mathbb E[h\mid\widetilde D_i=0]$ on calibration data. An attempted flip uses $h'=h+(1-2\hat D_i(h))v_i$. If logits equal $Wh+b$, the induced change is exactly $(1-2\hat D_i(h))Wv_i$. This identity makes the last-layer logit control essential. Earlier-layer changes can also go off the activation manifold. Neither establishes necessity.

## A testable learning objective

Given source examples $(x,j,y)$, infer a library of $m$ functions solely from source observations. With binary cross-entropy $\ell$ and an auxiliary head for each inferred bit, train on
$$
\mathbb E\!\left[\ell(f_j(x),y)+
\frac{\lambda}{\max(1,m)}\sum_{i=1}^{m}\ell(a_i(h(x)),\widetilde D_i(x))\right].
$$
Compare $\lambda=0$, $\lambda=1$ and a control evaluating the same auxiliary functions on a fixed random permutation of input coordinates. Retain the same main architecture and data order. Freeze checkpoints. Fit a separate task decoder on 24 examples. The primary transfer endpoint averages balanced accuracy on nine novel AND and nine novel XOR tasks using the same degree-two kernel. An explicit two-feature truth-table search is a strong separate comparator. Measuring these answers separately distinguishes acquisition, accessibility, editing and reuse.

# What replicated in the small model

**Experiment.** After eight development worlds, the code and primary comparisons were fixed for 32 fresh draws from the same generator. Each used a two-hidden-layer network, 9,216 source labels, 1,296 updates, a frozen representation and 24 labels per new task. The teacher inferred small Boolean functions from the same source labels. The auxiliary heads were discarded before transfer.

![Mean transfer curves and final paired gains](learning.pdf)

*Each bar compares the inferred and base models in one world. The gain was positive in all 32. The right panel reports final differences in percentage points.*

The mean rose from 65.20 to 71.17 percent. The gain was **5.96 percentage points** with a paired world bootstrap interval of 5.23 to 6.71. The permuted-coordinate comparator reached 62.78 percent. The direct empirical library with pair search reached 99.80 percent. The generic readout benefit is therefore specific to what the learner can access under a fixed decoder. The teacher already has a strong structural prior.

## What failed to discriminate

Context-dependent effects and mean effects each matched every signed feature in two separately trained copies. The graph exposes enough information through which heads depend on which features. The comparison needs tasks where those signatures collide. Under dense linear mixing the direct spectral rule retained 99.87 percent in the separate discovery experiment, while the source network was near chance. Under nonlinear mixing both approaches were near chance. These outcomes distinguish a property of the estimator from one of arbitrary trained models.

# Reuse, sample cost and shared prediction

One reason to learn a library is to reduce the search faced by a new task. Suppose $m$ fixed binary features have been inferred without using any new task observations. Searching all Boolean functions on two distinct features gives at most $16\binom m2$ hypotheses. On six features this gives at most 240. Complemented AND alone gives at most 60.

**Proposition 18.** Suppose some hypothesis in a finite class $\mathcal H$ fits a deterministic task perfectly. For $r$ independent identically distributed labeled examples, the chance that any consistent hypothesis has population error greater than $\varepsilon$ is at most $|\mathcal H|\exp(-r\varepsilon)$. Each bad hypothesis survives all examples with probability at most $(1-\varepsilon)^r$. Sum these bounds. This result concerns ordinary population error, a fixed library and independent draws. It is not a prediction of the balanced-accuracy tables under filtered sampling or a bound on discovering the library.

If recovered bits disagree with two original inputs to a Boolean decoder with probabilities at most $e_1,e_2$, retaining the same decoder increases error by at most $e_1+e_2$ by union bound. Conversely a high transfer score can be achieved by another sufficient library. Neither direction identifies a unique latent mechanism.

## Shared state under a distribution of queries

The archived temporal studies use a second access measure. Suppose a centered whitened observation $X$ has covariance identity at every allowed age and reader. Center each vector target $Y_j$ and normalize total variance to one. Let $C_{ja}=\mathbb E[X_{t-a}Y_j^\top]$ for reader $j$ and age $a$, with clock independent of values and joint query weights $p_{ja}$. For a common orthonormal encoder $U$ of width $d$ and optimal age-aware linear readout, predicted variance is
$$
\operatorname{tr}(U^\top G U),\qquad G=\sum_{j,a}p_{ja}C_{ja}C_{ja}^\top .
$$
Indeed $U^\top X$ has identity covariance, so each optimal readout is its cross-covariance with the target. Squaring and averaging yields the trace. Maximization takes the top $d$ eigenvalues by diagonalizing $G$. An invertible linear change before whitening induces an orthogonal change afterwards on full-rank support. The spectrum survives. Regularization, clock dependence, nonlinear encoders and sampled covariances change the inference. This special case gives a representation-specific reason to track the query distribution.

# Limits, tests and provenance

**What follows mathematically.** Declared tests induce an observational quotient. With full action closure it can be updated. Exact affine dimension, capacity under short reads and local refutation cost admit precise statements for the models defined here. Faithful recoding transports actions and questions together. The same principle applies to a declared intervention algebra. An empirical match across independently trained networks lacks that guarantee until the correspondence is established.

**What remains open.** Can we discover interventions from behavior when input groups overlap? Can context-dependent signatures resolve otherwise indistinguishable features across architectures? Does their emergence predict later transfer after controlling for source skill? Can a learned auxiliary objective help under unknown coordinate transforms when the teacher's own prior fails? A convincing test must give competing methods equal access to the relevant evidence and report where the teacher fails.

**How to audit.** The accompanying package includes the source manuscript, finite examples, exhaustive small-instance checks, mathematical derivations and all historical E2 tables. Its experiment runner separates development, replication and untouched confirmation worlds. The experiment notes define the actual estimators and any deviations from idealized definitions.

## Context and further reading

The following sources locate the project in existing work. They are background for the definitions and methods. The propositions here carry their own arguments. No claim of novelty or recovery of an entire mathematical foundation is implied.

**Prediction.** Singh, James and Rudary, Predictive State Representations: A New Theory for Modeling Dynamical Systems, UAI 2004. The history-by-test view places the response matrix in a broader family of predictive representations.

**Constraints.** Gottlob, On Minimal Constraint Networks, Artificial Intelligence, 2012. Projection and join decomposability are the relevant comparison.

**Fourier analysis.** O'Donnell, Analysis of Boolean Functions, 2021 online edition. The influence, character and concentration arguments use this mathematical vocabulary.

**Interventions.** Geiger and colleagues, Causal Abstractions of Neural Networks, NeurIPS 2021, and Inducing Causal Structure for Interpretable Neural Networks, ICML 2022. These provide close comparisons for testing and teaching causal structure. The auxiliary baseline here predicts inferred bits. It has no interchange loss.
