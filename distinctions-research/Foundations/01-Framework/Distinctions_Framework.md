# Distinctions

**Computation, learning and recursive emergence from compatible answers**

Integrated research manuscript · Second edition · 18 December 2026  
For independent mathematical and scientific review

## The question

Imagine replacing part of a working system with a single bit. Every surrounding component still gives the same answers. Now let a user reach inside the replacement and change something. Will the bit still be enough?

Sometimes the answer is yes, even through many levels of replacement. Sometimes a single extra operation makes every discarded bit necessary again. Sometimes one can predict the exact set of possible results after the change, yet no choice of questions about the replacement lets it calculate those results by the rule that worked at the lower level.

Our starting intuition is that **an object emerges when multiple internal configurations become interchangeable with respect to their external relationships**. This manuscript asks what follows if the questions are specified first and the objects are built out of compatible answers. It follows the idea through three changes of scale. Answers become points. Collections of points become components. Processes, including trained models and learners, become objects that can themselves be tested and substituted.

## Abstract

We develop a finite framework in which equality is indexed by a specified set of interactions. The fundamental construction assigns to each candidate the row of answers it gives across all permitted contexts. We distinguish the number of different rows from the dimensions, probes, updates and proof resources needed to use them. A controlled register separates memory from linear prediction cost. A geometric version asks when a low-dimensional reader should reuse a direction exactly. The real planar problem has a formal development covering the monotonicity and limit of the first transition and its leading asymptotic rate.

For a block of binary variables, the set of legal exteriors gives its smallest exact static description. Under inclusion-minimal edits, replacing a block with a single bit naming its two exterior rows preserves all possible outcomes of every goal stated at the surviving level. This replacement composes. More general replacements can fail. We give a synthesis criterion, classify every deterministic autonomous summary under all elementary settings, and derive the exact hidden capacity needed to realize finite visible command systems reversibly over a bounded horizon. We then apply the same questions to representations in learned systems. A model's decisions, its interchangeable internal states and its responses to future lessons define different experimental tests of identity.

The manuscript combines established mathematics, project proofs and finite experiments. It makes no claim of priority. The common construction clarifies which assumptions carry a conclusion. Several of the strongest claims require substantial structure beyond the existence of a distinction.

## How to read the volume

| Chapter | Main question | Result to scrutinize |
|---|---|---|
| 1 | How do compatible answers become points? | Completion, closure, Boolean algebra and the universal property of an observable object |
| 2 | How much computation is hidden by a short description? | Response rank and spectrum, access, rewriting, refutation width and recoding |
| 3 | What makes a feature reusable? | Identification by effects, ambiguity, query costs and forecasts of learning |
| 4 | When does exact reuse beat distributing a representation? | Frame energy, higher dimension, signed graphs, critical behavior and recovering hidden comparisons |
| 5 | Can the boundary of a part be recovered? | Exterior rows, alternating trees and passive processes with different intervention costs |
| 6 | When must the hierarchy be chosen? | Communication, timing, approximation, quantum tensor links and discovery |
| 7 | What determines an intervention? | Minimal repair, product factors, reconstruction, binary substitution and open procedures |
| 8 | What survives re-description? | Stable cuts, quotient synthesis, the failure of pair tests and canonical reduction |
| 9 | What makes erasure possible? | Reachability, persistent records, reversible simulation and preparation |
| 10 | When are different models the same object? | Policy equivalence, attention, exchange, translation and learning trajectories |
| 11 | What happened in trained learners? | Selected findings, failed controls and limits on interpretation |
| 12 | What should be primitive, and what could falsify the program? | Boundaries, extensions and independent review questions |

For the shortest path into the emergence conjecture, read §§1, 5, 7 and 8. For learning and transfer, read §§2.2–2.5, 3, 6.2, 10 and 11. For the formal result, start with the three-vector calculation in §4 and then follow §4.2 into the [planar project](../../Planar/README.md). Chapter 9 only needs the edit definitions and the pairwise criterion in §7.

## A common language

| Object being compared | What the observer varies | What has to agree |
|---|---|---|
| Two configurations of a component | The rest of the configuration | Compatibility with each exterior |
| Two states of a machine | A continuation and a readout | The result after every permitted continuation |
| Two procedures | The preparation before and test after the procedure | The result of the composite experiment |
| Two candidate abstractions | The goal and permitted changes | Which outcomes survive, including all ties |
| Two neural states | The inputs supplied to the remaining computation | Downstream decisions or laws under a declared interface |
| Two learners | An adaptive teaching and measurement policy | The law of the full transcript |

The notation is local where necessary. $D$ generally indexes protected binary questions, $X$ is a set of legal profiles, $S$ a block, $C_S$ an exterior row and $\pi$ a proposed compression. A word $w$ denotes commands in execution order. $R_X(x,G)$ in §§7–9 is a set of minimal outcomes. A response matrix in §2 and a model response in §10 have different domains. Logarithms measuring bits have base two. Natural logarithms are written $\ln$. The symbol $p$ in the geometry chapter is a loss exponent.

**Evidence convention.** A proof in the text is an argument offered for checking. A proof outline points to a longer derivation when technical steps are deferred. “Formal” refers specifically to declarations in the supplied Lean development. The formal sources and prior verification records have been preserved, with their original hashes checked. The compiler was unavailable for a new build of this edition. Finite enumerations test the stated domains only. Measurements of learners are reported with the relevant comparison and limitation. A transfer proposal or an analogy to physics has no theorem status.

This text stands on its own for reading and review. The [proof guide](PROOF_INDEX.md) links supporting arguments, formal sources and verification programs. Model checkpoints and training runs are outside this collection.

# 1. From questions to objects

Three switches appear on a sealed device. You may ask whether each switch is on. The device allows precisely those simultaneous answers having even parity. Every pair of answers occurs. No pairwise inspection of which values can coexist discovers the constraint. Yet any two answers settle the third. There are four possible objects here, and they can be specified without first assigning names to four things.

We use ordinary finite sets, quantification, equality and composition in the surrounding mathematics. Within the description of the device there are **questions and a condition of joint possibility**. The second ingredient matters. A list of three unnamed cuts is compatible with the parity device, three free switches and many other worlds. If one insists on describing compatibility itself as a distinction, it is a predicate *on collections of answers*. Its argument type and its values must still be supplied.

## 1.1 Consistency, deduction and identity

Let $D$ index binary questions. Write a literal as $(i,b)$ with $b\in\{0,1\}$. A partial profile specifies at most one value per question. Identify a profile with the set of its literals. A family $\mathcal F$ of forbidden partial profiles defines

$$
X=\{x\in\{0,1\}^{D}\mid \text{no }f\in\mathcal F\text{ satisfies }f\subseteq x\},
\qquad [p]=\{x\in X\mid p\subseteq x\}.
$$

Except when discussing inconsistency, take $X$ nonempty. A profile is consistent when it has a completion in $X$. Merely evading the listed rules so far is weaker. If $a=0$ is forbidden with either value of $b$, then $a=0$ alone might break no listed rule and still have no completion. A **minimal prohibition** is a partial profile with no completion all of whose proper subprofiles have one. Later proofs use the actual minimal prohibitions. They can differ from the input list.

**Point theorem.** Maximal consistent profiles are precisely the points of $X$. Each is an intersection of answers,

$$
\{x\}=\bigcap_{i\in D}[(i,x_i)] .
$$

*Proof.* A consistent incomplete profile extends by any missing value taken from a completion. A consistent total profile has no further extension, and all its coordinates are fixed. A smaller description may already isolate the point. In the parity example, two literals suffice.

For any set of literals $S$, let $\operatorname{cl}(S)$ contain all literals true in every completion. This operation is extensive and monotone. Adding consequences leaves the completion set unchanged, which proves idempotence. An inconsistent set has all literals as consequences under the empty universal quantifier. Thus deduction is inclusion of extents. A second direction starts with a set of points, takes their common answers and then all points satisfying those answers. For a nonempty set of points the result is the smallest coordinate box intersected with $X$ containing them. In §8 the box on **two** points will suffice to reconstruct every minimal edit.

**Boolean representation.** Identify Boolean expressions with equal extents. This gives the power set $\mathcal P(X)$ with intersection, union and relative complement. The point theorem gives every singleton and finite union gives every set. Its atoms are the singleton completions. Conversely, any valuation of this algebra in $\{0,1\}$ preserving Boolean operations and the unit must assign one to exactly one atom, since the atoms partition the unit. The valuation is evaluation at that point.

An unoriented cut identifies a question with its complement. During a composition we choose consistent side labels. Flipping a feature's polarity requires transporting every operation that consumes its sign. If the primitive cuts are forgotten, the full algebra on four points cannot distinguish parity triples from two free bits. Both have sixteen predicates. Their elementary edits will differ.

## 1.2 The exact price of forgetting

Let $A$ be a finite set of candidates and let $c$ range over a specified collection of tests. A result $E(a,c)$ may be a bit, a full probability law, a set of permitted outcomes or a numerical score, provided equality of results is specified. Define the row map

$$
\eta(a)=(E(a,c))_c,\qquad a\sim b \iff \eta(a)=\eta(b).
$$

**Universal property of the observable object.** An encoding $s$ permits exact answers to all tests if and only if $\eta=d\circ s$ for some decoder $d$ on the image of $s$. Equivalently, every fiber of $s$ lies in a single row class. The row partition is unique up to renaming as the coarsest sufficient encoding. For $r$ distinct rows the least fixed-length storage with unrestricted decoding is $\lceil\log_2 r\rceil$ bits.

*Proof.* If $s$ merges two rows that differ, one test demands two different answers from the same input. Otherwise define the decoder by any representative of each code. Numbering the rows attains the counting bound. This result places no limit on the expense of finding a code, answering a test or updating the encoding.

Giving the observer more tests refines this partition. For two test families the partition for their union is their common refinement. If a system must support repeated operations, the tests may need to include *all continuations*. An encoding that answers today's test can fail at tomorrow's, even when the operation is deterministic. This is the first source of nontrivial structure in the program.

For an elementary example take three objects with answers $00,01,10$ to two questions. Asking only the first produces two rows. Adding the second produces three. A command that exchanges $00$ and $10$ while fixing $01$ exposes the hidden difference between $00$ and $01$ to the first question. Closing that single question under the command also produces three rows. The information can enter by enlarging the readout or by enlarging what can precede it.

## 1.3 Transformations and the limits of the construction

A deterministic map $F:X\to Y$ moves points forward and questions backward. For a predicate $q$ on $Y$, its pullback is $q\circ F$ on $X$. In set notation $(G\circ F)^{-1}=F^{-1}\circ G^{-1}$. Every unit-preserving Boolean homomorphism $\mathcal P(Y)\to\mathcal P(X)$ between finite spaces has this form. Images of the singleton predicates of $Y$ partition $X$ after discarding empty cells. Send $x$ to the unique $y$ whose image cell contains it. Preservation of finite unions proves the assertion and uniqueness.

The theorem tells us how to recognize a transformation in a calculus of questions. It does not choose a particular transformation, identify the same command at different starts, or choose which internal answers should stay unchanged. Sections 5 and 7 make those choices explicit.

With infinitely many questions, maximality still follows from actual extendibility. For finitary prohibitions on finite answer sets, compactness of the product implies that finite satisfiability of the rules suffices for a completion. Finitary expressions can inspect only finitely many coordinates. In an infinite free cube no such expression isolates a point. The power-set and coding conclusions therefore retain their finite hypotheses.

The rest of the manuscript follows the same quotient calculation into several different resource models. Whenever the tests change, the equality being studied changes with them.

# 2. What a machine must keep, read and explain

Imagine two machines with the same number of bits, each built from individually interchangeable operations. One needs ten real features to answer a certain family of future questions by linear readout. The other needs 512. Both can run exactly in eleven bits. The apparent paradox disappears once we ask *when the question becomes known and what the reader can do*. This chapter derives the separation and then changes the resource under scrutiny.

The labels P3–P13 refer to propositions in the [original framework](proofs/02_response/Framework.md). The linked derivations give constructions and checks. Logarithms are binary unless indicated otherwise.

## 2.1 Dynamics from constraints on two copies

On copies of the vocabulary called present and next, admissible joint profiles form a relation $R\subseteq X\times Y$. Compose relations by existentially identifying the intermediate profile. Associativity follows because either bracketing quantifies the same two intermediate profiles. Equality is the identity. Determinism with totality requires exactly one successor everywhere. Reversibility also requires one predecessor everywhere. A consistency specification alone permits branching, merging and dead ends.

Use the pullback of §1.3, $F^*q=q\circ F$. The identity $(G\circ F)^*=F^*G^*$ is the rule that lets us derive a present distinction from an answer observed many operations later.

A named action $a$ selects a transition. Words execute left to right, $F_\epsilon=\mathrm{id}$ and $F_{wa}=F_a\circ F_w$. This ordering and the choice of executable rules are additional structure. One can forbid every false row of any finite table. A more informative construction implements $z=\mathrm{NAND}(u,v)$ by

$$
(u\lor z)\land(v\lor z)\land(\neg u\lor\neg v\lor\neg z).
$$

In an acyclic circuit a topological sweep forces the unique completion. Every finite Boolean table has such a circuit by expansion over accepting rows. To go beyond finite state, supply a uniform rule, iteration and unbounded storage. A single-tape machine with unit moves has a radius-one update on well-formed configurations, encoding a symbol and an optional head state at each site. Initialize one head and a blank exterior. Each step extends the potentially affected finite interval by at most one cell at each end. Scanning the interval conversely simulates an effective local rule. The computational power depends on these commitments.

## 2.2 The response invariant

On a forward-closed state set with sensors $g$, let $Q$ specify allowed word–sensor pairs. Distinguish exactly $T$ actions, up to $T$, and all finite futures. Define

$$
H(x,(w,g))=g(F_wx),\qquad
x\equiv_Q y\ \Longleftrightarrow\ H(x,\cdot)=H(y,\cdot).
$$

**P3.** If $P$ recodes states and $F'_a P=PF_a$, $g'P=g$, induction gives $F'_w P=PF_w$. Every answer survives, including for injective encodings restricted to their image. The labeled table retains which query separates which pair.

If $Q$ is closed under prefixing by each action, equal rows have equal successor rows because every successor test is a prefixed test. Empty-word tests recover present sensors. With all futures and a fixed start, label rows by histories. Merge equal rows and append actions to update. Every reachable realization of the same tests assigns each history the same residual behavior. In a minimal realization each behavior has exactly one state, giving uniqueness up to renaming. An unordered set of rows can lose the association with histories.

With $m$ distinct rows, exact deterministic memory requires $\lceil\log m\rceil$ bits. A merger across rows fails on some query. A binary index suffices for static answers and, under the closure condition, for updates. Table sizes remain uncharged. A first-bit sensor sees $00$ and $01$ as identical until a swap. A static quotient may therefore fail as recurrent memory.

**Stochastic and quantum extension.** A stochastic row kernel pulls a real test back to $K_ag(x)=\sum_y K_a(x,y)g(y)$. Products compose conditional expectations. Two fair output bits that always agree have the same separate means as two fair bits that always disagree. Joint transcript tests resolve this ambiguity. Equality of selected means need not preserve transition probabilities into whole equivalence classes.

An elementary extension of the same calculation takes a finite-dimensional quantum state $\rho$, an effect $0\le E\le I$, and a channel $\mathcal E_a$. Define its trace adjoint by

$$
\operatorname{tr}(E\,\mathcal E_a(\rho))=\operatorname{tr}(\mathcal E_a^*(E)\rho).
$$

Two states agree on all declared terminal probabilities precisely when their difference is trace-orthogonal to the span of pulled-back effects. This follows by subtraction and linearity. For a measurement with outcomes use the outcome-specific trace-nonincreasing operations of an instrument. Pulling the identity back along a specified branch gives the probability effect for that transcript, including disturbance. This extension assumes states, effects and allowed operations. It supplies no derivation of quantum theory from Boolean consistency.

## 2.3 What can a reader access?

Choose independent state and query laws $\mu,\nu$ on finite supports. Center each column at $\bar H_q=\mathbb E_\mu H(X,q)$ and set $M_{xq}=\sqrt{\mu_x\nu_q}(H(x,q)-\bar H_q)$. Transporting the laws under relabeling preserves singular values. Splitting a row into identical copies sharing its probability leaves $M^\top M$ unchanged.

**P4.** Encode $x$ in an arbitrary real vector $z(x)$ of dimension $d$ before learning $q$. For a separate affine reader per query,

$$
\inf_{z,b,w}\mathbb E(H(X,q)-b_q-w_q^\top z(X))^2
=\sum_{i>d}\sigma_i(M)^2.
$$

Center the features and absorb the means in the intercepts. The weighted prediction matrix has rank at most $d$. Projection onto a $d$-space captures at most the leading $d$ squared singular values in sum. Truncated singular decomposition attains this bound. Its nonzero left directions are orthogonal to $\sqrt\mu$, so dividing out the positive weights yields centered features. Dependent sampling changes the approximation problem.

**P5.** For finite $X$ and all futures, the minimum dimension with affine updates and affine sensors is

$$
r=\dim\operatorname{span}\big(\{1\}\cup\{H(\cdot,q):q\in Q\}\big)-1.
$$

Every rollout in such a realization is affine in its initial features, giving the lower bound. Encode by a basis of response columns modulo constants. Pulling back a basis column by any action gives a prefixed column, hence an affine combination of the basis. Stacking these combinations implements the update. This exact closure argument gives no corresponding guarantee for truncated singular vectors.

For orthogonal balanced signs, each squared singular value is the probability mass of a distinct column after pooling repetitions. For a degree-$r$ polynomial reader on $d$ features, the spectral lower bound still applies beyond $\binom{d+r}{r}-1$ nonconstant monomials. Depth $L$ of degree-$b$ polynomial layers gives degree at most $b^L$. Other nonlinear readers require their own arguments.

## 2.4 A small register with exponentially many answers

**P6.** Let $x$ be $n\ge2$ bits indexed cyclically from zero, $(Rx)_i=x_{i+1}$, and read $(-1)^p$ from one extra bit. Define

$$
\begin{aligned}
A(x,p)&=(Rx,p\oplus x_0),\\
B(x,p)&=(Rx,p\oplus x_1),\\
C(x,p)&=(R^{-1}x,p\oplus x_{n-1})=A^{-1}(x,p).
\end{aligned}
$$

Rotation conjugates $A$ and $B$, reflection $i\mapsto n-1-i$ conjugates $A$ and $C$, and both preserve the sensor. From $n+1$ successive readings beginning at time zero under $A$, consecutive sign ratios recover every payload bit. Both pairs need exactly $n+1$ bits for all futures when every initial state is legal.

| Actions | Rank at length $0\le t<n$ | Rank over all lengths |
|---|---:|---:|
| $A,C$ | $t+1$ | $2n$ |
| $A,B$ | $2^t$ | $2^n$ |

*Proof.* Each column is an accumulator sign times a parity of the payload. Distinct masks are orthogonal under uniform states by pairing inputs across a differing bit. The powers of $A$ give successive prefixes and their complements since $A^n$ adds the global parity. The $2n$ masks repeat, with length-$t$ exponents $-t,-t+2,\ldots,t$ for $A,C$. For $A,B$, choosing $B$ at step $i$ instead toggles $x_i\oplus x_{i+1}$. The first $t<n$ path differences are independent by eliminating from an endpoint. At $n-1$ they span the even-weight masks. At $n$ the span persists while the base mask changes weight parity. Together the two lengths exhaust the masks.

At $n=10,t=9$ with uniform states and words the ranks are ten and 512. Sixteen affine features yield optimal squared losses zero and $31/32$. The unsigned outputs are linear over $\mathbb F_2$ in eleven bits. The cost depends on the scalar field and how answers are read.

Two [variants](proofs/02_response/response/response.md) separate arrival time from eventual rank.

- In $\mathbb F_{2^n}$, $n\ge3$, take primitive $a$, $A(x)=x^2$, $B(x)=ax^2$, $C=A^{-1}$ and read $(-1)^{\operatorname{Tr}(a^2 x)}$. Each action alone gives rank $n$, as does the pair $A,C$. Conjugating $B$ by multiplication by $a$ changes the coefficient to $a$. Both $a,a^2$ have full Frobenius orbit by their order. Each $A,B$ word gives $a^j x^{2^t}$, since $j$ starts at zero and doubles with an optional increment. The binary trace polynomial is nonzero of degree below the field size. Multiplication by a nonzero coefficient is bijective, so the trace pairing is nondegenerate. Distinct multipliers yield distinct orthogonal signs and rank $\min(2^t,2^n-1)$ through $t=n$.
- Let both actions toggle a phase bit. One leaves the payload alone, the other applies a full-period linear shift $L$ or $L^{-1}$ according to phase. Both are involutions. Reading a nonzero linear bit as a sign on $L^{\pm j}x$ with phase-dependent exponent gives columns indexed modulo $2^n-1$. Precomposition sends $j$ to $-j$ or $1-j$. Their compositions generate all residues, orthogonal within either phase. But each step increases absolute displacement by at most one before reduction. Full rank can take exponentially many steps, and rare directions can contribute little to expected loss.

## 2.5 Paying for a short read

Fix a canonical $d$-bit store $z(x)$, a function only of the current $n$ raw bits. The query asks for $\chi_S(x)=(-1)^{\sum_{i\in S} x_i}$, with independent uniform $x$ and uniform nonempty mask $S$. Permit unlimited computation and up to $s$ adaptive bit reads, $1\le s\le n$.

**P7.** Each decision-tree leaf indicator is a product of at most $s$ literals. Centered predictions thus share a space of dimension at most $D_s(d)=\sum_{j=1}^s\binom dj$. P4 gives mean squared error at least $\max(0,1-D_s(d)/(2^n-1))$. Sign errors cost four apiece. Exactness implies

$$
\max\{n,(s/e)2^{n/s}\}\le d_{\min}\le s(2^{\lceil n/s\rceil}-1).
$$

Injectivity and $\sum_{j=0}^s\binom dj\le(ed/s)^s$ give the lower bound. For the latter inequality expand $(1+s/d)^d$ and lower-bound the powers through degree $s$ by $(s/d)^s$. For the upper bound split the input evenly into $s$ blocks, store each block's nonempty parities and multiply the requested contributions. At $d=n$ every bit may be needed. At $d=n+1$, binomial symmetry forces $s\ge\lfloor(n+1)/2\rfloor$. Storing global parity lets the reader choose between $S$ and its complement plus one read, attaining equality.

**P8.** Let $u_i$ count expected changed entries after flipping raw bit $i$, and $u$ be the mean over raw coordinates. For exact sign trees,

$$
2^{n-1}\le u_i\sum_{j=0}^{s-1}\binom{d-1}j.
$$

Write stored bits as signs, $g_A=\prod_{j\in A}z_j$, and $\Delta_i f=(f(x)-f(x\oplus e_i))/2$. Extend every tree to all storage words with sign leaves. Its storage Fourier coefficients have squared norm one and degree at most $s$. For $S\ni i$, substitute its tree into $\langle\chi_S,\Delta_i\chi_S\rangle=1$ and apply Cauchy–Schwarz. This gives $1\le\sum_{|A|\le s}\langle\chi_S,\Delta_i g_A\rangle^2$. Summing over these masks bounds each inner sum by $\|\Delta_i g_A\|_2^2$, the chance the product changes. Union-bound its factors and count products containing each position. At conditional mean sign error $p_i$ the same proof via correlation and Jensen multiplies the left side by $\max(0,1-2p_i)^2$.

**Even unlimited storage requires $u=\Omega_s(2^{n/s})$ for fixed $s$.** Here is the key counting step. Put $\tau=2^{-s}$, choose $0<\delta<1/2$ with binary entropy $H_2(\delta)<1/s$, and set $c=\delta\tau^2/(4s)$. Call a stored bit heavy if its total raw influence is at least $cn$. There are $h\le u/c$ heavy bits. Each leaf indicator has Fourier coefficient absolute sum at most one, so every tree has sum at most $2^s$. Each parity must correlate in magnitude by at least $\tau$ with some product of at most $s$ stored bits.

Factor the product as heavy part $G$ and light part $J$. The total influence of $J$ is at most $scn$ by union bound and equals $\sum_T |T|\widehat J(T)^2$ by the derivative formula. Its Fourier mass above degree $\delta n$ is at most $\tau^2/4$. Therefore $|\langle G\chi_S,J\rangle|\ge\tau$ forces Fourier mass of $G$ at least $\tau^2/4$ within Hamming distance $\delta n$ of $S$. Sum the ball masses over centers. Each coefficient occurs at most $2^{H_2(\delta)n}$ times by the binomial bound. Products of $s$ heavy factors have $J=1$ and permit the sharper Parseval count $\tau^{-2}$. Consequently

$$
2^n-1\le\tau^{-2}\binom hs+
4\tau^{-2}2^{H_2(\delta)n}\sum_{j=0}^{s-1}\binom hj .
$$

For $h=O_s(2^{n/s})$ the second term is lower order, forcing the claimed scale. Larger $h$ suffices immediately. A block of size $b$ changes $2^{b-1}$ entries per flip, matching the exponent. A fixed positive average correlation $\alpha$ suffices too. At least $\alpha/(2-\alpha)$ of masks achieve $\alpha/2$, so use $\tau=\alpha/2^{s+1}$ on them. The proof charges canonical binary entries. History-dependent stores and real activations fall outside its scope.

## 2.6 How many facts refute a false transition?

A different cost arises when hidden distinctions exist only to explain *one* transition. For a nonempty binary relation $R$, let $C_k(R)$ contain the rows whose restriction to every set of at most $k$ positions occurs somewhere in $R$. Each restriction may use a different witness. The least $k$ with $C_k(R)=R$ is $w(R)$, equivalently the largest minimum size of a pinning certificate excluding a false row. Each forbidden pattern contributes one clause, proving equivalence to minimum CNF width without auxiliary variables. The full relation has width zero.

For an $n$-bit permutation use its graph on $2n$ visible bits. Checking each output against the input gives width at most $n+1$. Minimize over one common bijection at both times when state labels are free.

**P9.** In fixed coordinates width at most two, even allowing existential helpers, characterizes signed coordinate permutations. Indeed, on any two coordinates some one of three rows supports both majorities. Coordinatewise majority thus preserves all binary constraints, even after projection by taking majorities of witnesses. For each nonconstant output take adjacent inputs with opposite answers differing at bit $i$. Their majority with arbitrary $z$ picks the endpoint agreeing with $z_i$. The output majority equals the answer at $z$. Thus that output copies or complements $z_i$. Bijectivity uses each input once. Such equations have binary tests.

For a nonidentity permutation $F$, $\alpha(F)=\sum_C\lfloor |C|/2\rfloor$ over cycles is the largest set size avoiding every successor pair. At a moved $a$, pins excluding $(a,a)$ leave a subcube agreeing with $a$ on the pinned raw positions at either time. It has at least $2^{n-w}$ states and no successor pair. Thus $w\ge n-\log\alpha(F)$. For a nonidentity approximation $G$ disagreeing on fraction $\varepsilon$, delete the disagreeing states from its subcube to obtain $2^{-w(G)}\le\alpha(F)/2^n+\varepsilon$.

One swap needs width $n$ for $n\ge3$. To attain it, copy $n-2$ controls. Any true control forces both target bits to copy by ternary tests. With all controls zero impose $(u',v')=(\neg v,\neg u)$ by binary clauses guarded by the controls. Exactly $00,11$ exchange. For $2^r$ disjoint swaps with all other states fixed, take a swap on $n-r$ bits times identity, using inversion or coordinate exchange in dimensions one or two. The minimum is $\max(2,n-r)$ by the same bound and the impossibility of unary tests enforcing a bijection.

**P10.** If a width-$k$ formula defines $R$ with $h$ existential bits, then

$$
w(R)\le B_k(h)=\sum_{j=0}^{k-1}(k-j)\binom hj .
$$

Substitute a false visible row. Each clause of an inclusion-minimal unsatisfiable subset has a private hidden assignment violating only that clause. Their violation indicators are linearly independent by evaluation there. At most $\sum_{r=0}^j\binom hr$ involve at most $j$ hidden literals, by multilinear dimension. Pinning the original visible literals of these clauses suffices. Each clause with $j$ hidden literals costs at most $k-j$ pins. Summing cumulative counts gives the formula.

For a single swap and fixed $k\ge3$, put $d=k-1$. The sharp count is $(d!\,n)^{1/d}(1+o(1))$ even with unique witnesses. P10 gives the lower bound. Swap labels zero and one by XOR of the last bit with a flag $b$ indicating that all controls vanish. Copy controls, enforce that $b$ implies zero controls and require the long OR of $b$ and the controls. Assign its $n$ literals to distinct $d$-subsets of the least $H$ selectors with $\binom Hd\ge n$. Select exactly $d$ positions. Each selected subset forces its literal true and each earlier one false by separate width-$k$ tests. Forbid padding. The witness names the first true literal.

To force exactly $d$, mark $d$ increasing cells on a square grid of side $\lceil\sqrt H\rceil$. Each mark has one-hot row and column lists. Tails $t_j\leftrightarrow(q_j\lor t_{j+1})$ with true start, false end and $q_j\land t_{j+1}$ forbidden enforce unique choices. Require nondecreasing rows, and strictly increasing columns on equal rows, using tails and a row-tie bit. Each mark forces its selector. Forbid all $(d+1)$-subsets. This costs $O_k(\sqrt H)$ extra bits with unrestricted clauses. The [witness derivation](proofs/02_response/response/inference.md) gives the individual implications.

**P11.** Allow a hidden-bit decision tree of at most $L$ leaves for each complete false row, requiring contradiction by unit propagation at each leaf without shared learned clauses. Trace reasons back from a conflict. For $r$ propagated variables keep $r$ reasons and the final conflict. Each propagated variable occurs at least twice, leaving at most $k(r+1)-2r$ visible occurrences. Pinning their union across leaves preserves every refutation. Thus

$$
w(R)\le\min\{B_k(h),L[k+(k-2)h]\}.
$$

For one swap the exact $L=1$ optimum is $\max(0,\lceil(n-k)/(k-2)\rceil)$. Compress groups of $k-1$ controls in the two-target guard into forced OR bits, saving $k-2$ positions each time. For general $L$ the optimum is $\Theta_k(n/L+n^{1/d})$. The inequalities supply both lower terms. For the upper bound arrange the long OR on a $d$-axis grid with first $d-1$ sides $s=\max(1,\lfloor\min(L^{1/(d-1)},n^{1/d})\rfloor)$ and final side $\lceil n/s^{d-1}\rceil$. One-hot axis choices and tails select the lexicographically first true cell. A matching prefix and strictly later next choice force each skipped literal false. For an all-false OR, branch through the first $d-1$ choices with at most $s^{d-1}$ leaves. Each prefix forces every last-axis choice false. Other conflicts propagate directly. This uses $O_k(n)$ clauses and $O_k(s+n/s^{d-1})$ helpers.

The [finite certificates](proofs/02_response/width/README.md) count conjugacy classes of minimum widths two, three and four. The counts are $(6,16,0)$ on three bits and $(9,218,4)$ on four bits. The four exceptions have a single nontrivial cycle of length two through five. The separate [formula checks](proofs/02_response/response/README.md) verify unique witnesses and refutations on small instances. The asymptotic bounds depend on the arguments above.

## 2.7 The price of a common description

For $a$ named permutations on $N=2^n$ states define

$$
\rho(F,G)=\min_P\frac1{aN}\sum_{j,x}\mathbf1\{PF_j(x)\ne G_j(Px)\}.
$$

Composing alignments proves the triangle inequality. This metric on simultaneous conjugacy classes measures one-step disagreement. Let $K(\varepsilon)$ be the binary log covering number at radius $\varepsilon$, a worst-case codebook cost.

**P12.** For one permutation and sufficiently small $\varepsilon\ge0$, $K(\varepsilon)=\Theta(\min(\sqrt N,1/\varepsilon))$, with $1/0=\infty$. A permutation up to recoding is its cycle histogram. Write $D$ increasing distinct lengths with successive gaps $g_i$ from zero and multiplicities $b_i$. Then $D\le\sqrt{2N}$ and $\sum i b_i,\sum(D-i+1)g_i\le N$. Arithmetic–geometric mean and $D!\ge(D/e)^D$ bound each sum of log gaps or log multiplicities by $D\log(eN/D^2)=O(\sqrt N)$. Self-delimiting binary codes preserve that order.

For positive tolerance take the next power of two $M\ge(4/\varepsilon)^2$, using the exact code if $M>N$. Otherwise round multiplicities at lengths through $\sqrt M$ down to multiples of $t=N/M$. Cut each remaining cycle once, concatenate and split any remainder into $t$ equal cycles. At most $2N/\sqrt M+t$ edges change. The result repeats an $M$-state permutation $t$ times. Conversely set $r=\lfloor c\min(\sqrt N,1/\varepsilon)\rfloor$, $0<c<1/64$. For lengths $2,\ldots,r+1$ choose zero or $\lfloor N/(2r^2)\rfloor$ copies and fill with fixed points. Greedy removal of Hamming balls gives exponentially many choices in $r$ separated by $r/4$ positions. Each changed edge destroys and creates at most one cycle each, giving distance at least $1/(32r)>2\varepsilon$ for $r\ge2$. Identity and a derangement cover the bounded lower-bound case.

**P13.** Two named full cycles already cost $\Theta_\varepsilon(N\log N)$ for fixed $\varepsilon<1/2$. There are $((N-1)!)^2$ labeled pairs. A center covers at most $N!2^{2N}N^{2\varepsilon N}$ by choosing a common labeling, changed positions and replacements. Taking logs leaves at least $(1-2\varepsilon)N\log N-O(N)$ bits. Store both tables for the upper bound. At tolerance $1/2$ one center suffices by aligning the first cycle.

For fixed $k\ge3$ there are $O_k((2n+h)^k)$ possible width-$k$ clauses. Counting conjunctions and allowing arbitrary deterministic centers gives worst-case auxiliary costs $\Theta_k(N^{1/(2k)})$ for one exact permutation and $\Theta_{k,\varepsilon}((N\log N)^{1/k})$ for pairs at fixed tolerance below half. For the matching construction a $T$-row, $W=O(\log T)$-bit lookup uses $O_k((TW)^{1/k})$ helpers. Split addresses into $k$ chunks with about $(TW)^{1/k}$ values each except the last, smaller by a factor $W$. Compute chunk indicators and conjoin last-chunk indicators with each proposed output bit. One width-$k$ clause excludes each wrong bit at each address. Use direct tables for pairs. For one permutation pack whole histogram records into $O(\sqrt N/n)$ blocks of $O(n)$ bits with label intervals. The unique containing block supports successor calculation in polynomially many gates in $n$. The [description proof](proofs/02_response/response/description.md) applies the same scheme to the smaller permutation in P12 and copies the remaining bits. With $m=\min(\sqrt N,1/\varepsilon)$ this uses $O_k(m^{1/k})$ helpers, while counting requires $(2n+h)^k=\Omega_k(m)$ in the worst case. The latter bound may say little about $h$ when the visible bits already dominate.

These are separate prices for maintaining a state, extracting an answer, refuting a transition and specifying dynamics. A swap admits an easy direct algorithm. Counting arbitrary tables or restricting unit refutation cannot settle P versus NP.

# 3. When can a learner reuse a distinction?

Suppose a learner answers every training question correctly. A new question asks for a different combination of the same underlying facts. Which facts must the model have kept? Which can we find, change or teach? The answers can differ even on a completely known Boolean world. P14–P18 refer to the [original framework](proofs/02_response/Framework.md). The final two sections extend the response table to the timing of requests and to learning itself.

## 3.1 The difference between a sufficient code and a discoverable feature

**P14.** For a library of oriented binary functions $Z=(D_1,\ldots,D_m)$, every task $f$ in a family admits $f=r_f\circ Z$ exactly when

$$
Z(x)=Z(y)\quad\Longrightarrow\quad f(x)=f(y)\text{ for every task } f.
$$

Applying each decoder proves necessity. For sufficiency evaluate each task on any representative of a realized code and extend arbitrarily elsewhere. With unrestricted decoders every bijection of realized codes is equally sufficient. Even a term as basic as “the same feature” needs restrictions on readers, operations or the distribution of tasks.

The E2 family makes this precise. Start with 18 independent fair bits in six disjoint triples. On each triple choose a balanced non-affine Boolean function. Of $\binom84=70$ balanced tables, 14 are parities or their complements. The remaining 56 give 28 unoriented cuts. The six feature values are independent fair bits. Six edges on those six features specify source heads. Each head ANDs its two features after fixed endpoint-specific complement choices. E2 uses two triangles. E2+ uses a spanning tree with an extra edge. Its nine unused pairs each give a new signed AND and a new XOR.

In one archived world, $A=x_{16}\oplus(x_3\land x_{12})$ and the only source head using $A$ is $\neg A\land B$. Hold all other features fixed with $B=0$. Both sides of $A$ give identical source answers but opposite answers to $A\oplus C$. Thus a learner can solve every source head and discard something necessary for transfer. The entire function table over *other inputs* can nevertheless reveal how $A$ was built. This is the distinction between retaining a value in a state and discovering a reusable rule from examples.

**P15.** On the uniform cube write $\chi_m(x)=(-1)^{m^\top x}$ and $\widehat g(m)=\mathbb E[g(X)\chi_m(X)]$. These signs form an orthonormal basis by cancellation. For a balanced non-affine three-bit sign function the constant vanishes. Its disagreement count with any nonconstant character is even, so coefficients are multiples of $1/2$. Magnitude one would mean signed parity. Parseval therefore leaves precisely four coefficients of magnitude $1/2$.

Orient two disjoint gates $g,h$ so $+1$ means true. Their signed AND is $(g+h+gh-1)/2$. Disjoint variables separate the two main spectra from all product masks, which are pairwise distinct. Hence eight nonconstant coefficients have magnitude $1/4$ and sixteen have magnitude $1/8$. The leading eight in each head reveal its constituent masks. Group them by the heads where they occur. In a simple connected graph on more than two vertices, two vertices with identical incidence would have to be isolated or form an isolated edge. Thus groups identify individual features, and signs from one incident head recover each up to complement.

This population argument explains a strong comparator. Finite samples can scramble the ordering. Under $x'=Px$ for invertible binary $P$, masks become $P^{-\top}m$, preserving the empirical coefficients sample by sample. A nonlinear bijection can instead make $x_1\oplus(x_2\land x_3)$ a single coordinate while retaining every other coordinate. Information survives but the spectral prior changes. The reference full transform allocates $2^n$ slots. Any claim of automatic discovery must specify what the estimator knew and paid for.

## 3.2 Matching features by their consequences

For model state $h=e(x)$ and answer $r_q(h)$, nominate two operations $I_i^0,I_i^1$ that attempt to set a candidate feature. A simulator might hold all other latent values fixed. Constraints may permit several such raw edits or none. A sweep averaging over inputs on each side and a shift of a single activation test different operations.

For pre-edit context $C$ on supported cells define

$$
\Phi_i(c,q)=\mathbb E[r_q(I_i^1h)-r_q(I_i^0h)\mid C=c].
$$

Keep both branch means when offsets matter. A flip depends on the starting side. A setting compares fixed sides. For queries $A\land B,A\oplus B,B$, setting $A$ from zero to one produces $(0,1,0)$ at $B=0$ and $(1,-1,0)$ at $B=1$. Averaging over fair $B$ hides the entire XOR response.

**P16.** A bijection $P$ covering original and edited states preserves every branch answer when the decoder becomes $r_qP^{-1}$ and each intervention becomes $PI_i^bP^{-1}$. Indeed the inner $P^{-1}P$ cancels twice. Transporting context and probability then preserves $\Phi$. Swapping side labels negates the contrast. An additive edit $v$ becomes $Mv$ under $P(h)=Mh+a$, whereas $P(h+v)-P(h)$ generally depends on $h$ under nonlinear recoding. Reapplying the same fitting procedure may change the operation.

**P17.** Fix common query meanings, units, supported cells and weights. Flatten the effects into vectors and use $d_\pm(u,v)=\min(\|u-v\|,\|u+v\|)$. Composing minimizing signs proves the triangle inequality. This is a metric on sign orbits and a pseudometric on candidates. Simultaneous vector errors at most $\eta$ perturb each distance by at most $2\eta$. An observed nearest-neighbor gap above $4\eta$ certifies the same population winner. For a minimum-sum assignment with exactly $m$ pairs use $4m\eta$, since each total changes by at most $2m\eta$.

With $J$ fixed scalar cells, at least $N$ independent observations per cell of differences in $[-1,1]$, a bounded-variable tail bound and a union bound give simultaneous entrywise error at most

$$
\sqrt{2\ln(2J/\delta)/N}
$$

with probability at least $1-\delta$. This also bounds a normalized weighted root-mean-square error. Freeze candidates first or obtain fresh estimation data. Correlated outputs on one input do not multiply the independent sample count. Cosine matching needs separate normalization control near zero. A correct assignment can exploit a unique list of reader heads alone. Force marginal collisions, duplicates, missing candidates and polarity reversals, allow rejection, and reserve new contexts for testing.

## 3.3 Changing a feature and teaching a feature

Let $Y,Y^*$ be factual and simulator-edited labels and $\hat Y,\hat Y'$ the corresponding model answers. Separate required changes $M$, heads using the edited feature whose correct answer stays fixed $B$, and unrelated heads $U$. Report

$$
J_T=\Pr(\hat Y=Y,\hat Y'=Y^*\mid T),\quad T\in\{M,B\},
\qquad L_U=\Pr(\hat Y'\ne\hat Y\mid U).
$$

The joint condition prevents credit for an initially wrong model that never moved. Average within gates, then across gates with support, then across worlds. Count missing edits as no-ops and disclose coverage. Include whole-output agreement and baseline errors.

A calibrated probe $\hat D_i$ for an inferred bit $\widetilde D_i$ can drive an attempted flip by adding $(1-2\hat D_i(h))v_i$, where $v_i$ is the difference of conditional activation means. At a linear head $Wh+b$ the exact logit change is $(1-2\hat D_i(h))Wv_i$. A direct logit control is therefore essential. An earlier edit may leave the set of naturally occurring states. Successful manipulation alone cannot establish necessity.

For teaching, infer a library from source observations only. With source example $(x,j,y)$, auxiliary heads $a_i$ and binary cross-entropy $\ell$, minimize

$$
\mathbb E\!\left[\ell(f_j(x),y)+
\frac{\lambda}{\max(1,m)}\sum_i\ell(a_i(h(x)),\widetilde D_i(x))\right].
$$

Use the same architecture and data order with no auxiliary weight and with the same functions on permuted coordinates. Freeze checkpoints. Compare access by a fixed new-task decoder with direct use of the inferred library, including two-feature truth-table search. These controls separate discovery, accessibility, editing and reuse.

**P18.** For $m\ge2$ fixed bits, all Boolean rules on two distinct features yield at most $16\binom m2$ hypotheses, at most 240 for six features or 60 for endpoint-complemented AND alone. For a realizable deterministic task and $r$ fresh independent identically distributed examples, the chance that any consistent hypothesis has population error above $\varepsilon$ is at most $|\mathcal H|e^{-r\varepsilon}$. Each bad hypothesis survives with probability at most $(1-\varepsilon)^r$, then take a union bound. Using the same Boolean decoder on two recovered bits with error rates $e_1,e_2$ adds at most $e_1+e_2$ error. These bounds concern a fixed library and ordinary population error. They leave its discovery cost and class-balanced evaluation open.

## 3.4 Which distinctions should persist?

Different readers ask at different times. Let $X_{t-a}$ be a centered observation with identity covariance for every allowed reader $j$ and age $a$. Center each target $Y_j$ and give it total variance one. With a clock independent of values, query weights $p_{ja}$ and $C_{ja}=\mathbb E[X_{t-a}Y_j^\top]$, define

$$
G=\sum_{j,a}p_{ja}C_{ja}C_{ja}^\top .
$$

For common orthonormal encoder $U$ of width $d$, the best age-aware linear reader is $C_{ja}^\top U$ on $U^\top X$ by identity covariance. Averaging its explained variance gives $\operatorname{tr}(U^\top GU)$. Diagonalization shows that the largest $d$ eigenvalues in sum give the optimum. Invertible linear changes followed by whitening act orthogonally on full-rank support. Clock dependence, nonlinear encoders or regularization can change the result.

A proposed resource-aware objective for a maintained library $L_t$ is

$$
\mathbb E\sum_t\gamma^t
[\ell(r(L_t,q_t),y_t)+\lambda_rR_t+\lambda_wW_t+\lambda_bB_t+\lambda_c C_t].
$$

Charge reads, rewrites, rebuilds and selection computation separately, with an explicit storage cap. The pre-query state can depend on history. Supplying a future query early changes the problem. The coefficients express an operational budget and require calibration before interpreting an objective gain as a speed gain.

## 3.5 What a learner would do next

Let $s$ include optimizer state, weights, memory and any environmental state affecting future answers. An adaptive policy $\pi$ chooses lessons, edits and measurements from its observed history. For transcript law $P_s^\pi$ and a shared budgeted policy class define

$$
D_B(s,s')=\sup_{\pi\in\Pi_B}d_{\rm TV}(P_s^\pi,P_{s'}^\pi).
$$

Each fixed-policy triangle inequality survives the supremum. Zero distance gives an equivalence relation. Nested budgets can split these classes. A positive tolerance need not be transitive. Exact total variation on noiseless real readouts can saturate on arbitrarily small differences, so specify resolution or noise. The population discrepancy of any tested policy lower-bounds the supremum. Agreement on a sample leaves untested policies open.

A concrete bridge to Chapter 4 uses the summed signed-graph loss with squared half-distances. At a binary assignment write $C,U$ for satisfied and violated edges. In sign-adjusted orthonormal tangent coordinates, moving endpoints by $v_i,v_j$ changes the edge loss to second order by $+\|v_i-v_j\|^2/4$ or its negative, respectively, times the weight. Hence for weighted Laplacians and encoder tangent Jacobian $J$,

$$
H_{\rm out}=\tfrac12(L_C-L_U)\otimes I,\qquad
H_\theta=J^\top H_{\rm out}J .
$$

The tangent gradient vanishes here, canceling the encoder's second-derivative term. A negative output direction may lie beyond the learner's range. For constant positive definite preconditioner $P$, the linearized step in rescaled parameter coordinates is $I-\eta P^{1/2}H_\theta P^{1/2}$. Growth depends on which modes are excited and observed. Away from stationarity, include encoder curvature. Stateful optimizers require their own enlarged update. For $c|a|^p$, $1<p<2$, a gradient step can even increase distance to a true minimum when $|a|^{2-p}<\eta cp/2$, directly by substitution.

The practical question is whether a forecast changes a choice under equal information and compute. Compare a task-only prediction, one using the initialized learner and one using early updates. Clone the full learner, offer matched lessons and compare later behavior against recent progress and short rollouts. For discrete learners use actual transitions. Equal measured profiles with different conditional futures give a constructive witness to a missing distinction.

# 4. When does it pay to reuse a distinction?

Three items share two coordinates. Give each item a unit vector and use that vector to recognize it by inner product. Each item receives the desired response of one from its own reader. What should the other readers say?

One solution repeats a coordinate direction and leaves the other direction to the third item. Counting each unordered pair once, the absolute responses are $1,0,0$. Another solution spaces the three lines evenly in a plane. Its responses are $1/2,1/2,1/2$. If an unwanted response of magnitude $a$ costs $a^p$, the two bills cross at

$$
1=3\,2^{-p},\qquad p=\log_2 3.
$$

A comparison of two examples gives a candidate crossing. Proving a first transition requires ruling out **every** other arrangement up to that point. This chapter traces that argument from three lines to large systems, then asks how much of the arrangement can be reconstructed from relations alone.

**Reading the evidence.** The real planar theorem in section 4.2 has a Lean development with independent build instructions. Sections 4.3–4.7 summarize mathematical arguments offered for independent review, including their assumptions and the steps where a reviewer could challenge them. Finite checks have narrower scope. Paths in this chapter start in the [planar project](../../Planar/README.md). Read the [short overview](../../Planar/Distinctions_Mathematics.pdf) first. The [first transition paper](../14-CampaignReadings/research/sources/first-transition.pdf) develops the general rank bound in section 01, the planar proof in 02–07, eventual rigidity and the series expansion in 08–10, and the counting application in 11. Throughout this chapter $\ln$ is natural, $\ell=\ln 2$ and $0\ln0=0$.

## 4.1 Which resource is scarce?

If the only requirement is to assign $N$ distinguishable labels, $\lceil\log_2 N\rceil$ freely chosen bits suffice. A representation frozen before the question arrives faces a different requirement. With affine readers and squared loss under independent state and query sampling, the best $d$-feature error is the squared singular-value tail of the weighted, centered response table. This follows by optimizing the intercepts, then taking the best rank-$d$ approximation.

Here the desired response table is the identity matrix. Require the diagonal to be **exact**, use linear readers without intercepts, and charge all unwanted responses. With reader columns $u_i$ and item columns $v_j$ in $d$ coordinates, write

$$
A_{ij}=u_i^*v_j,\qquad A_{ii}=1,\qquad
E_p(A)=\sum_{i,j}|A_{ij}|^p,\qquad F_p(A)=E_p(A)-N .
$$

Allowing separate readers and items gives precisely the unit-diagonal matrices of rank at most $d$ by rank factorization. Tying them gives Gram matrices of unit vectors. A single response table can have many implementations. In the separate case, $v_j\mapsto T v_j$ and $u_i\mapsto(T^{-1})^*u_i$ preserve every entry for invertible $T$.

For $N=qd+r$, $0\le r<d$, reusing orthogonal axes in integer occupancies $n_i$ gives $E_p=\sum_i n_i^2$. Moving one copy from an axis to another holding at least two fewer lowers that sum. Thus the balanced cost and its excess above the continuous bound are

$$
B=(d-r)q^2+r(q+1)^2,\qquad B-N^2/d=r(1-r/d).
$$

Indeed $N=|\operatorname{tr}A|\le\sqrt d\,\|A\|_F$ by projecting onto the column space and using Cauchy–Schwarz. The excess is the entire possible saving at $p=2$. At $0<p<2$ a fractional response costs more than its square. How much fractional overlap is needed to escape the integer constraint? This connects the counting problem to geometry.

## 4.2 Real planar lines and the first transition

**Formal result.** Let $m=2q+1$, $q\ge1$, with $m$ real unit vectors in $\mathbb R^2$, repetitions allowed. For their Gram matrix define $J_p=F_p/2$, the unordered cost. A balanced orthogonal pair has $E_p=B_q=q^2+(q+1)^2$ and $J_p=q^2$. Set

$$
p_q=\sup\{b\in\mathbb R\mid \text{for every }0<u<b
\text{ and every such frame, }E_u\ge B_q\}.
$$

Each overlap magnitude lies in $[0,1]$, so costs decrease weakly with $p$. Continuity at positive exponents includes zero overlaps. The repeated pair remains optimal at $p_q$ and a strict improvement at $p$ implies $p_q<p$. The formal conclusions are

$$
p_q<p_{q+1},\qquad p_q\longrightarrow 2,\qquad
(2q+1)(2-p_q)\longrightarrow 1/\ell .
$$

The first two conclusions give the archive's translation of Ben Av, Chen, Goldberger, Kang and Okoudjou, Conjecture 3.3. Their ordered off-diagonal convention subtracts $m$ from Lean's energy. The final limit resolves the scale of the gap. These statements leave uniqueness at the transition and the sequence of later minimizers open.

### Why the gap is of order one over the number of lines

For $v_i=(x_i,y_i)$ double its angle by putting $w_i=(x_i^2-y_i^2,2x_iy_i)$. Reversing the line's representative changes nothing. Write

$$
u_{ij}=w_i\cdot w_j,\quad z_{ij}=(1+u_{ij})/2=|\langle v_i,v_j\rangle|^2,
\quad S=\sum_i w_i,\quad \delta=1-\|S\|^2 .
$$

Then $2E_2=m^2+\|S\|^2$. Applying $e^x\ge1+x$ to $z^{p/2}$ gives

$$
2(E_p-B_q)\ge (2-p)H-\delta,\qquad
H=-\sum_{i,j}z_{ij}\ln z_{ij}.
$$

This entropy sum measures the first-order price of fractional overlaps as $p$ falls below two. Its entries need not sum to one. The greatest possible saving in this inequality is $\delta=1$.

Choose principal axes $w_i=(a_i,b_i)$ with $\sum a_i b_i=0$ and $t=\sum b_i^2\le m/2$. The function $(\sum a_i)^2+\sum(1-a_i^2)$ is affine in each coordinate separately. Round each coordinate to a sign without increasing the function. At the resulting corner it is the square of an odd integer. Thus $\delta\le t$. The other ingredient is the scalar support inequality for $z=(1+u)/2$, $-1\le u\le1$,

$$
-z\ln z\ge(1-u^2)
\left[\frac{\ell}{2}-\frac{1-\ell}{2}u+
\left(\frac34-\ell\right)u^2\right].
$$

Summing uses $\sum(1-u_{ij}^2)=2t(m-t)$ and, when $\|S\|\le1$, $\sum u_{ij}(1-u_{ij}^2)\le2\min(t,1/8)$. Dropping the nonnegative fourth-order contribution gives $H\ge t[\ell(m-t)-(1-\ell)]$. For $t\le1$ use $\delta\le t$. For $t\ge1$ use $\delta\le1$ and $(t-1)[\ell(m-t)-1]\ge0$. In either case with positive deficit, $H\ge\delta(m\ell-1)$.

For the opposite bound take one $(1,0)$ and $q$ copies each of $(b,\pm\sqrt{1-b^2})$, where $s=2q$, $a=1/s$, $b^2=(1-a)/2$. Counting gives $E_p=2q^2+1+2q^2a^p+4qb^p$. Put $K=(s-1)\ell+2\ln s+1$. For $a\le v\le1$ the exponential tangent bounds $v^{2-1/K}$ by $v^2(1-\ln v/(K-\ln s))$. Substitution and $\ln(s/(s-1))<1/(s-1)$ give a strict improvement. Combining both sides yields

$$
\frac{1}{K}<2-p_q\le\frac1{m\ell-1}.
$$

Multiplying by $m$ squeezes the gap to the stated coefficient. The development also proves the simpler estimates $1/(4q)\le 2-p_q\le4/m$.

### Why the threshold increases at every step

The bounds overlap at successive sizes. A deletion argument supplies the missing strict inequality.

1. The equiangular triple and the entropy bound at five give $p_1<1.59<p_2$. For $m\ge7$ suppose $p_q\le p_{q-1}$. A tuned three-direction competitor at size $m-2$ gives $p_{q-1}<2-1/k$, with $k=23/5$ at seven and $k=0.797(m-1)$ above seven.
2. Strict winners approaching $p_q$ from above have $H<k\delta$. Keeping the fourth-order contribution in the support inequality excludes $t\le1/100$. Compactness now gives a tie at $p_q$ with positive spread. This step needs such a tie only under the contradiction hypothesis.
3. Set aside $X=w_j$ with least $|a_j|$. The concentration estimates in sections 6–7 of `Notes/planar-details.md` show that the other rounded axial signs split evenly. If $D=\sum_{i\ne j}(1-|a_i|)$ and $R=S-X$, they also give $\|R\|^2>(12/5)D$. These quantitative inequalities are the demanding part of the proof.
4. Let $M$ be the shortfall from unit cost within both groups, and $C$ the between-group cost, counting unordered pairs. Summing squared overlaps gives $C-M\ge\|R\|^2/4$ and $M\le qD/2-\|R\|^2/8$. Thus $(q-1)(C-M)-M>0$ for $q\ge3$. Delete one uniformly chosen member from each group independently. Within-group, between-group and singleton edges disappear with probabilities $2/q$, $2/q-1/q^2$ and $1/q$. Since the total was $q^2$, the expected saving is

$$
2q-1+\frac{(q-1)(C-M)-M}{q^2}>2q-1.
$$

Some deletion leaves less than $(q-1)^2$ at an exponent where the smaller repeated pair is still optimal. This contradicts the supposition, including the case of equal thresholds.

### What the proof checker covers

Read [the definitions](../../Planar/Lean/Basic.lean) for the quantifiers, [Conjecture](../../Planar/Lean/Conjecture.lean) for `Distinctions.ben_av_conjecture_3_3` and [Rate](../../Planar/Lean/Rate.lean) for `Distinctions.critical_first_order`. The [mathematical argument](../../Planar/Notes/planar-details.md) explains the translation to the formal definitions. Use the [build instructions](../../Guide/Formalization.md) to reproduce the check with Mathlib.

## 4.3 Why the first challenger might be planar even in a large space

**Analytic extension.** On the real sphere $S^{n-1}$ for $n\ge2$, take $m=2q+1\ge3$ points and minimize

$$
J^{(n)}_p=\sum_{i<j}\left\|\frac{x_i+x_j}{2}\right\|^p.
$$

Let $p_n(m)$ denote the last exponent through which a balanced antipodal pair minimizes this cost. The circle is the doubled-angle problem. The sphere in $\mathbb R^3$ also describes *complex* lines in $\mathbb C^2$ via $(a,b)\mapsto(2\Re(a\bar b),2\Im(a\bar b),|a|^2-|b|^2)$. The map is onto and preserves squared overlap as $(1+x_i\cdot x_j)/2$. Ordinary projective energies in higher dimension require a separate argument.

`Notes/geometryRates.md` proposes strict increase in odd $m$ and the same limit $m(2-p_n(m))\to1/\ell$ uniformly in $n$. In the principal splitting $x_i=(a_i,b_i)$ the transverse $b_i$ are now vectors. With $t=\sum\|b_i\|^2$, the extra term $t^2-\|\sum b_i b_i^\top\|_F^2$ enters the second and fourth moments with opposite signs. Its net coefficient in the entropy bound is nonnegative. This enables the concentration and deletion argument in arbitrary dimension.

The analytic argument also supplies a nonbinary tie at every first transition. Suppose strict winners converge to the repeated optimum while their exponents remain below a fixed $p'<2$. For the two emerging groups let $T$ be the sum of squared cross-group chord sums $\|x_i+x_j\|^2$ and let $R$ be the largest cross-group $\|x_i+x_j\|$. The variance identity bounds within-group savings by $T/2$. Cross-group costs are at least $2^{-p'}R^{p'-2}T$ for $0<R\le1$. As $R$ tends to zero the costs dominate, excluding that limit. Compactness supplies a distinct minimizer.

`Notes/rigidity-cutoff.md` proposes more for odd $m\ge1001$. Up to orthogonal transformations and reordering, every nonbinary minimizer at the transition consists of one $(-1,0)$ and $q$ copies each of $(c,\pm\sqrt{1-c^2})$ in one plane. The bound is sufficient and may be loose. Near equality forces almost all transverse spread into one point. Replacing the two remaining groups by normalized centroids strictly improves any positive within-group variance, using a curvature bound on $\|w/2\|^p-\|w/2\|^2$ for small cross-group sums $w$. Strict concavity in the singleton's projected location forces it onto the plane. Angular curvature fixes its orientation.

Equality and stationarity then select the unique small root $0<c<0.002$,

$$
\epsilon(c)=\frac{2\ln(1-c/2)}{\ln((1-c)/2)},\qquad
c^{1-\epsilon(c)}(1-c/2)=\frac1{2q},\qquad p_n(m)=2-\epsilon(c).
$$

Consequently the proposed thresholds agree across dimensions there. With $s=2q$, series inversion gives

$$
2-p_n(m)=\frac1{s\ell}+
\frac1{s^2}\left(\frac3{4\ell}-\frac{\ln s+1}{\ell^2}\right)
+O\left(\frac{\ln^2 s}{s^3}\right).
$$

Independently, `Notes/QuantUpper.md` obtains a one-sided planar bound at every size using just the explicit competitor. For $a=s-1$ it gives $2-p_q>1/[a\ell+\ln s+1+\ell/4+2((\ln s)^2+1)/a]$, whose expansion has the same two terms. The reverse second-order estimate depends on control of arbitrary challengers.

## 4.4 Separate readers and items in higher dimension

**Analytic results.** Return to $F_p$, the ordered off-diagonal response cost. Both arguments here cover real and complex fields. They address different parts of Glazyrin and Park, Conjecture 5.1.

### Low multiplicity and simplex blocks

Take $1\le d<N$ and write $r=N-d$ in this subsection. Put $p_0=\log_2 3$ and $L_k=(kI_k-\mathbf1\mathbf1^*)/(k-1)$, the Gram matrix of a regular simplex of $k$ unit vectors. Each block uses $k-1$ dimensions and saves one rank. `Notes/nullity.md` proposes, for every unit-diagonal matrix of rank at most $d$,

$$
F_p(A)\ge 2r,\qquad 0<p\le p_0.
$$

Equality below $p_0$ requires exactly $r$ blocks $L_2$ and an identity on unused coordinates. At $p_0$ each block may independently be $L_2$ or $L_3$, subject to fitting. Equivalence permits simultaneous permutation and diagonal unitary conjugation, with signs over the reals. Conversely each listed matrix attains equality.

When $d<N<2d$ at least one singleton accompanies the repeated pairs. Replace a pair and singleton by a triangle. The cost changes by $6\,2^{-p}-2$. Hence the first transition in this range is exactly $p_0$, including the opening example. At $N=2d$ the replacement lacks a singleton. For $N>2d$ the lower bound above cannot be attained.

**Proof mechanism.** Choose a rank-$r$ orthogonal projection $Q$ into $\ker A$. The diagonal and $AQ=0$ imply $|\sum_{i\ne j} A_{ij}Q_{ji}|=r$. With $\alpha=p_0/(p_0-1)$ the key proposed lemma is

$$
\sum_{i\ne j}|Q_{ij}|^\alpha\le r\,2^{1-\alpha}.
$$

An active row gives probabilities $z_{ij}=|Q_{ij}|^2/Q_{ii}$ because $Q^2=Q$. Cauchy–Schwarz gives $z_{ij}\le Q_{jj}$. Symmetrize the edge terms, subtract the diagonal exactly, and maximize the resulting scalar envelope over probability vectors. Lemmas 1 and 2 of `Notes/nullity.md` identify uniform supports of sizes two and three and force rank-one constant blocks up to phases. Hölder applied to the trace identity gives $r\le F_{p_0}(A)^{1/p_0}(r2^{1-\alpha})^{1/\alpha}$, so $F_{p_0}(A)\ge2r$. Equality fixes the off-diagonal phases and $AQ=0$ fixes each common entry to $-1/(k-1)$.

Below $p_0$, entrywise comparison needs care because a separate reader may produce a response larger than one. A minimizer exists by closed constraints and bounded sublevel sets. Scaling row $i$ by $e^t$ and column $i$ by $e^{-t}$ shows their sums of powered moduli agree, say at $h_i$. For $a=|A_{ij}|^p>0$, replacing column $i$ by column $j$ divided by $A_{ij}$ gives $h_i\le h_j/a$. A row replacement similarly gives $h_j\le h_i/a$. Thus $a\le1$ at a minimum. Monotonicity now applies and equality at a smaller exponent excludes any fractional entries.

`Notes/nullity-extra.md` extends the projection envelope. For $1<p<2$ it proposes

$$
F_p(A)\ge r\min_{2\le k\le N} k(k-1)^{1-p},\qquad
\gamma_k=\frac{\ln((k+1)/(k-1))}{\ln(k/(k-1))}.
$$

Here $\gamma_k$ is the crossing for sizes $k,k+1$. Equality uses exactly $r$ minimizing simplex blocks plus singletons, with the same equivalences. It is achievable precisely when $r$ copies of the smallest minimizing size fit. Thus if $3r\le N$, triangles minimize immediately above $p_0$ through $\ln 2/\ln(3/2)$, where tetrahedra can join if space allows. The envelope alone leaves the optimum unresolved when the blocks do not fit.

### High multiplicity and the cost of rounding

Now let $d\ge2$ be fixed, $N=qd+r$, $0<r<d$, with $r$ allowed to vary. Define $p^*$ separately in each field and matrix class as the last exponent of optimality of balanced repetition. `Notes/higherRate.md` proposes

$$
1\le p^*<2,\qquad \lim_{q\to\infty}q(2-p^*)=\frac{1}{2\ell}.
$$

The original campaign gives a useful finite guarantee for every $q\ge1$ and $0\le r<d$. Throughout $0<p\le2q/(q+1)$ the minimum is $F_p=B-N=dq(q-1)+2qr$. To see why, let $P$ project onto the column space of a minimizing matrix. Column $i$ with sum of powered moduli $s=s_i=a+u$ for integer $a=\lfloor s\rfloor$ has squared norm at most $a+u^{2/p}$ by convexity and the modulus bound. Cauchy–Schwarz gives

$$
P_{ii}\ge\frac{1}{a+u^{2/p}}\ge\frac{2q+1-s}{q(q+1)}.
$$

Inside $[q,q+1]$ the key comparison is $u^{1/q}(q+1-u)\le q$. Outside, use $1/s$ and $(s-q)(s-q-1)\ge0$. Summing proves the bound. Equality forces $s_i\in\{q,q+1\}$, only zero and unit moduli, and $Ae_i=s_iPe_i$. Nonzero entries force equal endpoint sums, so the diagonal of column sums commutes with $P$. Thus equality forces a Gram matrix of balanced repeated orthogonal lines up to phases.

For the opposite comparison change just two orthogonal groups of sizes $q,q+1$ by the planar competitor. At $p=2-\beta/q$ the energy change is $-1/2+\beta\ell+o(1)$.

For the hard direction take $\beta>1/(2\ell)$ and suppose a sequence of minimizers strictly improves. Write $\Delta_A=B-\|A\|_F^2$ and $H(A)=-\sum |A_{ij}|^2\ln |A_{ij}|^2$. The tangent estimate forces $0<\Delta_A$ and $H(A)<(2q/\beta)\Delta_A$. First let $A$ be a Gram matrix. In any orthonormal basis assign each vector independently to a random axis with probabilities $w_{ij}=|\langle v_i,e_j\rangle|^2$. Every outcome has integer occupancies with squared sum at least $B$. Taking expectations bounds the potential saving by the total variance,

$$
\Delta_A\le I=\sum_i\left(1-\sum_j w_{ij}^2\right).
$$

The difficult estimate is $H(A)\ge(4\ell-o(1))qI$ in an adapted basis. Entropy per pair tends to zero and the limiting second moment is isotropic. The limiting support therefore consists of equally weighted orthogonal lines. Select representatives near those lines and orthogonalize by the polar factor. Small overlaps between different groups pay a logarithmic penalty. For outliers count both orientations against the groups and use $-\sum w_j\ln w_j\ge2\ell(1-\sum w_j^2)$. Together these contradict $2/\beta<4\ell$.

With different readers the comparison Gram matrix $G_{ij}=P_{ij}/\sqrt{P_{ii}P_{jj}}$ satisfies $\Delta_G\ge\Delta_A$ and $\|A-G\|_F^2\le2(\Delta_G-\Delta_A)$. Section 4 of the note transfers entropy separately on the two sets of pairs at scale $qI$. This relative estimate matters when $I$ itself vanishes along a sequence. The result leaves growing $d$, the boundary $\beta=1/(2\ell)$ and finite universality unresolved. For $r=0$ the trace bound already gives optimality at two.

## 4.5 Relations on a graph

**Analytic results.** A finite simple graph carries requests $\sigma_{ij}=+1$ for equality and $-1$ for opposition, with weights $w_e\ge0$. Write $B$ for the minimum total violated weight over signs. Give each vertex a unit vector in $\mathbb R^n$, $n\ge2$, and define

$$
V_{p,n}=\min_x\sum_{e=ij} w_e
\left\|\frac{x_i-\sigma_e x_j}{2}\right\|^p,\qquad p>0 .
$$

The binary assignments embed along a line. Complete opposition with equal weights recovers the sphere objective. `Notes/cuts.md` develops the following conclusions.

**Universal regime.** If $\theta_e$ is the angle between $x_i$ and $\sigma_e x_j$, random hyperplane rounding errs with probability $\theta_e/\pi$. This is at most $\sin(\theta_e/2)$, strictly so at intermediate angles. Hence $V_{p,n}=B$ for $p\le1$ and every optimum is collinear on each positive-weight component. For $p\ge1$ and total weight $W>0$, Hölder gives $V_{p,n}\ge B^p/W^{p-1}$. Equality of optimal values supplies no general algorithm for finding an optimal sign assignment.

**Inconsistent cycle.** A cycle is inconsistent when $\prod_e\sigma_e=-1$. For a unit-weight cycle of length $k\ge3$,

$$
V_{p,n}=\min\{1,k\sin^p(\pi/(2k))\},\qquad
\tau(k)=\frac{\ln k}{-\ln\sin(\pi/(2k))}.
$$

Transporting the signs along the cycle produces a path joining antipodes. Half the successive angles must sum to at least $\pi/2$, and a semicircle realizes any allocation summing to $\pi/2$. Minimize $\sum\sin^p a_i$ on this simplex. For $p>1$, the derivative increases then decreases, allowing at most one larger angle at an unequal interior minimum. The derivative-ratio test in section 2 rules that case out, leaving the corner and equal split. Their crossing $\tau(k)$ decreases to one. Thus a long sparse cycle loses binary optimality close to one, even though the equal-weight complete graph of the same odd order keeps it nearly to two.

**All weightings.** For each inconsistent simple cycle impose $\sum_{e\in C}y_e\ge1$ and require $y_e\ge0$. When this polyhedron has integral vertices, its minimum weighted cost is $B$. Deleting a hitting set leaves consistent signs. If $L$ is the longest inconsistent cycle, the cycle result makes every vector loss feasible up to $\tau(L)$. Conversely concentrating all weight on that cycle proves sharpness. With no inconsistent cycle both optima vanish. This integrality property, called weak bipartiteness for signed graphs, holds for every signing of a planar graph by Guenin’s signed-minor theorem cited in the note. For an individual weighting a matching fractional cycle packing also suffices, using its longest supported cycle.

Two extensions sharpen the statement. On complete graphs with positive weights and $0<p<2$, any local minimum spanning $a$ dimensions needs at least $a(a+1)/2$ distinct lines. Otherwise a nonzero symmetric perturbation preserving all squared lengths splits the Gram matrix into two nearby alternatives, and strict concavity lowers one cost. Thus three and five points have planar minima. The all-weight threshold also extends to **all** simple signed graphs on at most five vertices. For the additional case of all-negative $K_5$ up to switching, the cover polyhedron is fractional. Section 5 instead examines the vertices of the weight polyhedron normalized to binary cost at least one. Proper supports reduce to the integral case. A fully positive vertex must have all ten two-against-three cuts tight, forcing equal weights, where the five-point bound suffices.

## 4.6 How a binary optimum gives way

**Analytic results.** Fix a finite connected signed graph with positive weights, an inconsistent cycle and embedding dimension $n\ge2$. Let $G(p)=B-V_{p,n}$ and $p_*=\sup\{p>0\mid G(p)=0\}$. Choose an optimal sign assignment $s$. Its satisfied edges $C$ connect the graph, since flipping a disconnected component would improve every crossing edge. Let $U$ contain the violated edges. Define

$$
Q_A(f)=\sum_{ij\in A}w_{ij}(f_i-f_j)^2,\qquad
\lambda=\max_{f\ \mathrm{nonconstant}}\frac{Q_U(f)}{Q_C(f)} .
$$

This generalized eigenvalue depends on a binary optimum. Computing that optimum can itself be hard. Put $y_i=s_ix_i$, $d_e=\|y_i-y_j\|/2$, $S=\sum_Cw_ed_e^2$ and $T=\sum_Uw_ed_e^2$. The gain of a configuration is

$$
g_p=\sum_Uw_e[1-(1-d_e^2)^{p/2}]-\sum_Cw_ed_e^p.
$$

At two this is $T-S\le(\lambda-1)S$ by summing over coordinates. A small angular perturbation along a maximizing scalar field realizes the quadratic sign. For $p>2$ the saving on $U$ can be quadratic while the cost on $C$ is higher order. `Notes/spectral.md` and `Notes/boundary.md` distinguish the following regimes.

**Finite departure.** If $\lambda>1$, then $1<p_*<2$ and a nonbinary minimizer ties at the threshold. Every such tie obeys $\max_C d_e\ge\lambda^{-1/(2-p_*)}$ relative to each binary optimum using its own ratio. Indeed for $p<2$ the saving is at most $T$ while the cost is at least $S(\max_C d_e)^{p-2}$ for $S>0$. Compactness excludes strict winners tending to a binary arrangement at a subquadratic transition. The same inequality shows each optimal sign assignment remains a strict local minimum modulo rotations for fixed $p<2$, even after it loses globally.

**Exponential gain.** If $\lambda\le1$, then $p_*=2$. Set $p=2+2\epsilon$ with $\epsilon\downarrow0$. Extend quadratic forms to vector fields by summing coordinates. Consider centered fields $v_i\in\mathbb R^{n-1}$ with $Q_C(v)=1$, $Q_U(v)=\lambda$. Put $a_e=\|v_i-v_j\|^2$. For $0<\lambda<1$ the proposed law is

$$
G(2+2\epsilon)\sim \epsilon\,\lambda^{1+1/\epsilon}M_n,\qquad
M_n=\max_v\exp\left(-\sum_C w_e a_e\ln a_e\right).
$$

Normalize by $S$, optimize the free scale, and expand the powered costs of the normalized edge differences. Competitive fields must approach the top eigenspace to retain the exponential rate. Lifting a maximizing field onto the sphere matches the bound.

**Critical gain.** At $\lambda=1$, the right slope in $\epsilon$ is the maximum of $-\sum w_e z_e\ln z_e$ among optima at two, where $z_e$ is the squared edge loss. Uniform Taylor expansion and compactness give this formula. A nonbinary optimum there gives linear gain. If all optima there are binary, write $P=Q_C-Q_U$ and $\kappa=\min_v P((\|v_i\|^2)_i)$ on the same field set. When $\kappa>0$,

$$
G(2+2\epsilon)\sim\frac{\epsilon^2\ln^2(1/\epsilon)}{4\kappa}.
$$

The unit-length correction costs $\kappa S^2$ to leading order against an entropy gain $\epsilon S\ln(1/S)$. Simplicity of the top eigenvalue modulo constants suffices here. In that case each eligible field is a scalar eigenfunction $f$ times one fixed unit vector. Vanishing $P(f^2)$ would force $f^2$ affine in $f$ and therefore $f$ two-valued. Assigning orthogonal directions to its two level sets gives a nonbinary optimum at two, contrary to hypothesis. For higher multiplicity, if $\kappa$ vanishes and only binary optima occur, the leading term remains open.

An opposition triangle with path weights $1,1$ and closing weight $w\le1$ has $\lambda=2w$ for $w>0$. At $p=2.02$ the high-precision calculation gives gains $0.260325$ for $w=1$, $0.001113$ for $w=1/2$, and $3.28\times10^{-20}$ for $w=1/3$. The last saving is smaller than the spacing of ordinary double-precision numbers near the binary bill. An experiment reporting unchanged loss must distinguish local trapping, numerical resolution and genuine global equality. These calculations concern freely chosen embeddings. A shared encoder and an optimizer introduce additional constraints.

## 4.7 Recovering the objects behind the comparisons

For $N$ records divisible by four, consider balanced binary columns. Each pair report contains each joint answer $N/4$ times and permits independent row reordering. If the proposed master columns disagree on $D$ records, the minimum correction is $|D-N/2|$ bits. Each bit changes at most one disagreement. Swapping appropriate opposite entries in the second column meets the bound by balance. For normalized sign columns the bill is $(N/2)|\langle x_i,x_j\rangle|$. These columns live in dimension $N-1$ perpendicular to constants. A Hadamard matrix of order $N$, normalized to have a constant column, supplies the orthogonal directions attaining the rank bound for equally priced complete reports. Fifteen questions on eight records then require 36 bit corrections.

**Analytic reconstruction law.** Suppose instead the identities of all balanced questions are hidden. Set $N=2h$ with $h$ even and identify each half-set with its complement. Two divisions are partners if their representatives intersect in $h/2$ records. There are $v=\binom{2h}h/2$ divisions and each has $D=\binom h{h/2}^2/2$ partners. An unknown bijection labels them. Sample $r$ named questions independently and uniformly, observing each **complete** partner list. Write $\rho=D/v$ and let $C$ count unordered pairs of names with identical $r$-bit signatures.

`Notes/recoverExtension.md` proposes that as $h\to\infty$ with $r\rho-\ln v\to t$ finite,

$$
C\Rightarrow\operatorname{Poisson}(\mu),\qquad
\mu=\tfrac12\exp\left(-2t+\frac{32\ln2}{3\pi}\right).
$$

Unique recovery up to a common permutation of records has limiting probability $e^{-\mu}$. Sampling without replacement gives the same law. The success probability tends to zero or one as the centered quantity tends respectively to minus or plus infinity. The leading random threshold is $\sqrt{\pi/8}\,(\ln2)N^{3/2}$ lists.

The proof counts factorial moments. Exchange-distance estimates control nearby divisions, and a lattice local limit estimate reduces typical joint hits to nearly independent tests. Disjoint pairs survive. The cubic term in $\ln(1-2\rho+2\rho^2)$ contributes the constant shift. Identifiability needs another argument because sampled names also lack meanings. Estimate the single-exchange graph by shared hits. A correct local neighborhood is an $h\times h$ grid of removed and inserted records. Propagating its labels along randomized images of fixed paths gives enough correct names to decode sampled lists by nearest match. With no collisions, signature lookup finishes. A collision outside the sample allows an invisible transposition.

The proposed randomized decoder runs in polynomial time in $v$, which is exponential in $N$. Designed probes face an entropy lower bound of order $N^{3/2}/\ln N$ lists. Closing that logarithmic gap and treating partial noisy lists are separate problems.

## 4.8 Where to press first

For formalization, isolate the projection inequality in `Notes/nullity.md`. For geometry, test dimension independence below the rigidity cutoff and seek a graph whose all-weight threshold is earlier than its longest inconsistent cycle predicts. For learning, compare binary and random initializations against the computed optimum before introducing a shared network.

The companion scripts in `Notes/` are `sphere_check.py` and `cutoff_check.py` for scalar margins, `triangle_check.py` for high-precision optima and `check_landmarks.py` for shell counts, simulations and grid transport. The checks omit an end-to-end recovery test. None certifies the full analytic extensions.

# 5. How parts acquire an exterior identity

The frame problem priced the errors made by a restricted reader. Return now to exact answers, but change what is being encoded. Suppose a device has thousands of internal configurations. To replace it inside a larger device we may only need to know which exteriors will accept it. How small is that information, and can an observer recover the boundaries between parts without seeing a diagram of the device?

## 5.1 Static emergence

For $S\subseteq D$ and an occurring interior assignment $s$ define

$$
C_S(s)=\{e:(s,e)\in X\},\qquad
r(S)=|\{C_S(s):s\in X|_S\}|.
$$

Equal rows are exactly the coarsest partition preserving all exterior membership tests. Unequal rows have a witness in their symmetric difference. A fixed-length message needs $\lceil\log_2 r(S)\rceil$ bits, ignoring decoder size. Each row class times its permitted exteriors forms a rectangle contained in $X$.

If $S,T$ are disjoint, substitute equivalent assignments first in $S$, then in $T$. Membership is unchanged at each step. The class of a feasible union is consequently a function of its child classes, independent of bracketing. This works along a nested or disjoint hierarchy. Arbitrary overlapping replacements need separate justification.

## 5.2 Can a table reveal its own hierarchy?

Consider a full binary tree on distinct bits, with AND at the root and alternating AND and XOR down every path. Keep precisely those leaf strings giving root zero. Erase the tree and every intermediate answer.

**Proposition S.** For a nonempty proper subset $S$ of leaves, $r(S)=2$ exactly when $S$ consists of all leaves under one node.

**Proof.** Before imposing the root constraint, count distinct residual functions on free leaves after fixing $S$. Each leaf is essential by neutral sibling settings. For a proper selection at least one residual is nonconstant, since some leaf remains free and essential. The whole subtree gives two constants. A selection in a single child preserves its residual count by setting the other child to the neutral value.

For the induction step let a proper selection touch both children. At an AND gate, a partially touched child has an XOR root. It supplies two distinct nonconstant residuals. If one branch is untouched, take the XOR of that free branch with two different residuals of the touched branch. If both are touched, hold one nonconstant residual of a partial branch and vary the other between two different residuals. Write $A,B$ for the resulting nonempty proper one-sets. The other child has two distinct one-sets $C,E$ with $C$ nonempty. Then $A\times C,B\times C,A\times E$ are distinct proper one-sets.

At an XOR gate, three residuals in either child already suffice. Otherwise induction places the selection in the partial AND child in just one of its branches. Its two residuals vanish together when the untouched branch is zero, so they are not complements. All four XOR pairings differ, since equality across disjoint variables forces both differences modulo two to be the same constant. This proves the residual count assertion. Finally, at the root AND, a one-child selection has every row live by setting the other child to zero and separates rows by setting it to one. The crossing case has three distinct nonempty complements of the rectangles just exhibited. This proves S.

For the complete tree of height four, uniform independent leaves give each lowest XOR probability $1/2$ of being one, the next AND probability $1/4$, and the next XOR probability $3/8$. Thus $2^{16}(1-(3/8)^2)=56,320$ strings give root zero. Pinning a lowest XOR takes two leaves. Pinning the next AND to one takes four and to zero takes two. Pinning the upper XOR to one takes six. Forcing the root to one therefore requires twelve fixed leaves. **Every assignment to any eleven leaves occurs**, yet the full exterior tests recover all thirty proper subtrees. This concerns support. With uniformly sampled legal strings a pair statistic may reveal siblings, while rearranging sibling pairs higher in the tree leaves all pairwise marginals unchanged. For nonsiblings flipping the two members of one bottom pair randomizes one of the observed bits without changing the other or the root.

Free bits give one row everywhere. A single even-parity constraint gives two rows on every proper nonempty block. Neither singles out a tree. The positive example is a recovery theorem for a specified family. The simple negative controls rule out universal uniqueness.

## 5.3 One versus $n$ bits for the same passive process

Consider $n$ hidden binary switches with parity $P$ as the only visible answer. Command $(i,b)$ in machine A toggles position $i$ if $b=1$. In B it writes $b$ there. With a fresh fair hidden $b$ at every step, conditional on the same choice of $i$, the **entire state transition kernel** is identical. In both cases that position becomes a fair bit and everything else stays fixed. Under matching initial laws and position policies that cannot see $b$, induction gives equal trajectory laws.

Now record or control $b$. A one-time encoding must support every possible continuation from the original state, including doing nothing. A needs one bit, since $P'=P\oplus b$. For B the answer after writing zero at $i$ is $P\oplus x_i$. Together with the current answer this recovers every $x_i$ through alternative tests. B needs exactly $n$ bits. A single destructive run need not reveal them all.

**Classification.** A nonconstant binary question is self-contained if every command updates its answer from that answer alone. Under single-bit toggles these questions are exactly nonempty subset parities and their complements. Flipping twice restores the answer, so each induced binary map is identity or exchange. Starting at zero and following the flips proves the formula. Under all single-bit writes only individual bits and their complements work. Choose a cube edge with different answers. Writing its coordinate to a fixed value collapses both endpoints, so the answer update is constant. That write fixes its whole destination slice, forcing the answer there to be constant. Do this for both values. The converses follow by direct evaluation.

## 5.4 Groups defined by their responses

Now a named command clears some specified subset of bits. Give position $i$ the signature $S_i$ of commands that clear it. With arbitrary continuations the exact memory cost is one bit per distinct occurring signature, including the empty signature if present. Store the parity of each group. Every command either preserves or zeroes a whole group. For necessity, compare two vectors of group parities and choose an inclusion-minimal signature $S$ where they differ. Issue every command outside $S$. Only groups with signatures contained in $S$ survive. All strict subgroups in this ordering have equal parities in the two vectors, leaving a different observable answer. Every vector occurs because the groups are disjoint and nonempty.

With $m$ commands and one independent bit for every possible signature, the price for at most $h$ commands is exactly

$$
\sum_{j=0}^{\min(h,m)}\binom mj\quad\text{bits}.
$$

The distinct possible command sets give the upper bound by storing one answer each. Index the hidden bits by sets $Z$ of commands that **spare** them. The answer for command set $S$ is $\bigoplus_{Z\supseteq S}x_Z$. Fix all $x_Z$ with $|Z|>h$ to zero. In descending order of size each remaining answer determines a fresh bit, proving the lower bound. A bounded observer can therefore see a sequence of increasingly fine objects even when the system has no preferred physical partition.

The two examples specify the controls. In §6 the timing of a choice will change the best possible representation. In §7 we ask how much of the control vocabulary can itself be recovered from distinctions.

# 6. Which hierarchy, for which question?

For a finite table $X$ of allowed profiles, the **exterior row** of an occurring assignment $s$ on a block $S$ is $C_S(s)=\{e\mid(s,e)\in X\}$. Write $r(S)$ for the number of distinct such rows. It is the minimum number of messages that preserve compatibility with every exterior. An exterior in the symmetric difference witnesses any mistaken merger. Equal rows permit substitution, first in one child and then in the other, so the child labels determine the parent label or incompatibility.

This leaves several choices open. Which blocks should we form? How early must we decide? Does an exact summary remain adequate after an action, or under a different measurement? The following results separate those choices. Page references follow the original reports. The archive contains page-indexed text exports. We use **E** for `Recursive_Emergence.txt`, **C** for `Recursive_Cuts.txt`, and **Q** for `When_the_Question_Arrives.txt` in `proofs/06_hierarchy/`. The proofs here are mathematical arguments with supporting finite checks.

## 6.1 Symmetry, autonomy and the choice of vocabulary

**A hierarchy from symmetry** (E, pp. 6–7, 9). Give $n\ge5$ worlds one cut per neighboring pair of a ring, separating the pair from the rest. The smaller side of each cut recovers an edge even after scrambling labels and polarities. Seek partitions of **worlds** preserved as families of blocks under every symmetry. This differs from grouping the questions themselves.

Number the worlds cyclically. If $H$ is the block containing zero and $a\in H$, the translate $H+a$ meets $H$ at $a$, hence equals $H$. Thus $H$ is a subgroup, all blocks are cosets, and the resulting partitions are exactly residues modulo divisors $d$ of $n$. Reflections preserve each such partition too. For $n=16$ the possible class counts form the chain $16,8,4,2,1$. The antipodal merger destroys every original pair test as a function of the class. The two-class level still distinguishes alternating positions, a global bit up to polarity. For prime $n$ only the trivial levels remain.

A strict compression of a finite state set must terminate. Across systems, rings of size $2^m$ allow arbitrarily long finite chains. The vocabulary matters. With only the full unmarked Boolean algebra, every permutation is a symmetry. Merging one distinct pair forces every pair together. Compatibility also need not pick a tree. Free bits give one row per block, while even total parity gives two for every proper nonempty block.

**Autonomy.** Given a deterministic action $F$ and a surjection $q$, a law $G$ satisfying $qF=Gq$ exists exactly when

$$
q(x)=q(y)\ \Longrightarrow\ q(Fx)=q(Fy).
$$

Necessity follows by substitution. For sufficiency define $G$ using any representative. Commuting equations compose, so an entire tower may evolve autonomously. Rotation descends to addition modulo every $d$. In a complete binary tree of alternating symmetric AND and XOR gates, read paths with the first choice least significant. Adding one cyclically to leaf indices permutes every depth's prefix classes, since they are residue classes modulo powers of two. Thus the vector of gate values at each depth evolves by a permutation.

On the four-bit support $a=b$ or $c=d$, let $q=(a\oplus b,c\oplus d)$. Swapping only $0000$ and $1000$ sends two worlds $0000,1100$ of summary $00$ to summaries $10,00$. The static summary fails. For any given action alphabet the unique coarsest stable refinement identifies $x,y$ when $q(wx)=q(wy)$ for every finite word $w$, including the empty word. Prefixing an action proves stability. Induction on words proves every stable refinement separates every pair this test separates. Iterative splitting by successor classes terminates on finite tables and may recover all microscopic detail. The action supplied the temporal structure.

## 6.2 Three times at which a question can arrive

**Exact compilation** (Q, pp. 1–2). A full rooted binary tree has one leaf per input bit, fixed wiring independent of input values, one fixed-length upward message per non-root node, free local tables and a root that answers directly. For total tasks $f_j$ on $N$ bits put

$$
R_j(s)=(f_j(s,e))_e,\qquad
c_j(S)=\left\lceil\log_2|\{R_j(s)\}_s|\right\rceil .
$$

Include every input and every constant row, even an always-false row. Define $c_*$ by counting **tuples** $(R_j(s))_j$ before taking the logarithm. Let $W(c)=\min_T\max_{S\in T}c(S)$ over edge blocks. The same substitution proof attains every edge minimum simultaneously. Thus the exact peak widths depend on when the task is revealed.

| When the selector becomes available | Optimal bits |
|---|---|
| Before choosing the tree | $\max_j W(c_j)$ |
| After wiring, before sending messages | $W_{\rm fixed}=W(\max_j c_j)$ |
| Only at the root, after messages | $W(c_*)$ |

The maximum inside $W$ is pointwise. For two tasks the last cost is at most twice the middle one by concatenation. The middle can exceed the first by an unbounded factor. The same physical grouping of bits must now support two ways of summarizing them. For small systems set the full-set cost to zero, initialize singletons with $w(S)=c(S)$ and compute

$$
w(S)=\max\left\{c(S),\min_{A\sqcup B=S}\max(w(A),w(B))\right\}
$$

over nonempty children. Every tree has such a split, and optimal subtrees can be joined. This takes $O(3^N)$ split trials after costs are available.

### Exact separation on a grid

For $n\ge6$, ask whether all rows of an $n\times n$ bit grid have even parity, or ask the corresponding column question. The three optima have closed forms.

$$
1,\qquad \lfloor 2n/3\rfloor+1,\qquad n+1 .
$$

They are **1, 41 and 61 bits** at $n=60$ (Q, pp. 3–4, 11). A task-specific tree computes each line parity and ANDs the pass bits. For a block splitting $r$ rows, each inside parity pattern is attainable and externally distinguishable. A complete row adds one possible failure residual. Hence row cost is $r+\mathbf1_{\{\text{some full row}\}}$ bits. Transpose for columns.

**Shared wiring.** Divide each axis as evenly as possible into three nonempty groups $A,B,C$, with $A$ largest. Assign each cell to a branch named by neither of its groups. Each line meets both other branches, forced by cells with distinct group labels. Inside any branch no line is full and at most $\lceil2n/3\rceil$ lines per axis are touched. Join $B,C$ first. Their union splits $n-|A|$ lines per axis and adds a failure bit.

Conversely span each line by its minimal connecting subtree. Disjoint row subtrees force an intervening edge splitting all columns, and conversely. Otherwise all line subtrees meet pairwise and share a vertex. Indeed the deepest subtree top lies on a path from every other top to a point of intersection. Every row meets at least two incident branches there. Degree two splits all rows. At degree three some incident edge splits at least $\lceil2n/3\rceil$ rows. If $3\mid n$ and none exceeds $2n/3$, all counts equal $2n/3$ and every row touches exactly two branches. The union of the two child branches contains $n/3$ complete rows, forcing the extra bit.

**Late choice.** Group whole rows, sending raw bits inside a row and $n$ column parities plus a row-failure bit across unions of rows. For necessity set $M=\lfloor(n+1)^2/4\rfloor$. A minimal subtree exceeding $M$ cells has at most $2M<n^2$ cells. Regard its block as edges joining row and column vertices. Attainable parity vectors are exactly those of even total within each connected component. Pair odd vertices and XOR paths between them to realize any such vector.

1. With no complete line, every parity difference has an exterior witness for one task. A component on $t+1$ vertices contributes $t$ dimensions and at most $(t+1)^2/4$ edges. This bound is superadditive for positive integer $t$. Therefore dimension at most $n$ would allow at most $M$ cells.
2. With full rows only, a full row supplies all $2^n$ column patterns. A pair of ones in one column, one in that row and one in another touched row, preserves zero column parity while killing the row answer. This gives an extra label. Transpose for full columns only.
3. With both kinds of full line the graph is connected. For $r,c$ split rows and columns, $rc\ge n^2-2M>n^2/4$, so $r+c\ge n+1$. Holding full-line parities zero leaves $2^{r+c-1}$ distinguishable patterns. One lit intersection of two full lines kills both tasks and adds another label.

Every case requires more than $2^n$ labels. Locally, with no full lines and $h$ nonisolated components, the joint cost is $r+c-h$. Under fair independent bits the linear parity map has equal-size fibers. Its separate entropies are $r,c$, so $h$ is also the mutual information in bits. On a $6\times6$ diagonal versus a diagonal plus its cyclic shift, separate costs stay $6,6$ but joint cost changes from $6$ to $11$. At size $60$ these joint costs become $60$ and $119$. These are particular blocks.

## 6.3 A separation that survives errors

The grid admits a shortcut (Q, p. 5). Give each row a fresh independent uniform public $k$-bit tag and XOR the tags of lit cells on any tree. Any odd row leaves a uniform contribution, so a false pass has probability $2^{-k}$ for each fixed failing input. Run a second sketch for columns. With $k=8$, sixteen bits support both with simultaneous success at least $1-2/256$.

**Broken triples** (Q, pp. 5–7). On $N=3m$ independent fair bits let each task partition positions into ordered triples and return the XOR of $b(a\oplus c)$ over triples $(a,b,c)$. One task alone needs one bit per edge. Let $k_j(S)$ count triples crossing a cut, and put $K=\min_T\max_{S,j}k_j(S)$ for two tasks. Then

$$
K\le W_{\rm fixed}\le K+1 .
$$

Indeed, over $\mathbb F_2$ the function across a cut is $L(x)\oplus R(y)\oplus u(x)\cdot v(y)$. Each broken triple contributes one cross product, either the middle bit times the opposite parity or a lone outer bit times the middle bit, leaving a local term. Disjointness gives independent uniform $k$-bit vectors on the two sides. Varying $v$ separates all $u$ even with local signs. Sending $u,L$ suffices.

**Why $K$ is typically linear.** Fix the first partition and uniformly permute positions for the second. With $h$ binary entropy, $a=1/20$, $F=h(a)+a\log_2 3$,

$$
\Pr[K\le N/60]\le (N+1)^2 2^{-\gamma N},
\qquad \gamma=(h(1/3)-2F)/3\approx0.0623352 .
$$

Following larger children until size first falls to at most $2N/3$ finds a block of size $s\ge N/3$. Put $x=s/N$, $z=(x/(1-x))^{1/3}$. For one partition the number $A$ of size-$s$ blocks breaking at most $am$ triples satisfies

$$
Az^s\le(1+z^3)^m\sum_{i\le am}\binom mi3^i
\le(1+z^3)^m2^{mF}.
$$

An intact triple contributes $1+z^3$, a broken one $3z+3z^2\le3(1+z^3)$. The binomial count follows by assigning Bernoulli$(a)$ weights, each eligible string having probability at least $2^{-mh(a)}$. Thus $A\le2^{m(h(x)+F)}$. Expected shared easy blocks number $A^2/\binom Ns$ at this size. The binomial mode gives $\binom Ns\ge2^{Nh(x)}/(N+1)$. Sum over sizes using $h(x)\ge h(1/3)$. The bound is below one from $N=300$ onward for multiples of three.

**Prediction and advance information.** Fix a tree and all random coins. For a hard task and cut with $k\ge K$, normalize its sign matrix by $2^{-N/2}$. Removing row and column signs leaves equally repeated characters $(-1)^{u\cdot v}$. Orthogonality gives $2^k$ singular values $2^{-k/2}$. A similarly normalized predictor using $b$ bits has Frobenius norm one and rank at most $2^b$. Projecting the target onto the predictor's row space captures squared norm at most $2^{b-k}$. Cauchy–Schwarz bounds correlation, twice accuracy minus one. Average over coins.

Let the fair task $J$ be revealed after wiring. With a prior hint $Z$ before wiring, $(J,Z)$ independent of the input, and Bayes task forecast error $e$, optimal accuracy for $b\ge1$ obeys

$$
1-e/2\le A\le 1-e/2+(e/2)\min\{1,2^{(b-K)/2}\}.
$$

Wire for the likelier task and guess on the other for the lower bound. At least the smaller posterior mass is hard for the upper bound. Without a hint $e=1/2$, giving a limiting $75\%$ as $K-b$ grows. Perfect hints reach $100\%$. The tasks differ by a permutation, so the hint alone is independent of the answer. If $I(J;Z)\le R$, then $1-R\le H(J\mid Z)\le h(e)$ by concavity. A symmetric flip channel attains equality. Limiting $90\%$ thus needs only $1-h(0.2)\approx0.278$ bits of advance information.

**Reuse and scale** (Q, pp. 8, 10). If $d$ distinct positions can each be copied arbitrarily at design time, replace $b$ by $b+d$ in the upper bound. Prune to one representative per position, suppress unary nodes and lift a hard edge back to the original tree. Condition on all repeated bits. At least $K-d$ split triples remain unaffected. Their normalized sign factors each have operator norm $1/\sqrt2$, and all remaining factors have norm at most one. Tensor multiplication gives the claimed projection bound.

Conversely form a cubic bipartite multigraph of triples, with bits joining their two owners. Degree counting gives Hall's condition and a perfect matching. Duplicate its $N/3$ bits, one copy per endpoint. Remaining edges form cycles. Walk each cycle alternating edge bits and private bits at visited vertices. Ignoring the other task's private copies, triples are consecutive cyclically. Concatenate cycles and merge prefixes. At most two active triples cross a prefix, giving three bits for known tasks or six for late choice.

For two equally likely tasks without hints the full bound becomes

$$
A\le\tfrac34+\tfrac14\min\{1,2^{(b+d-K)/2}\}.
$$

At $N=6000$, except with probability below $9.3\times10^{-106}$, $K\ge101$. Without hints, $90\%$ accuracy requires $b+d\ge100$, since a budget of $99$ gives at most $87.5\%$. These bounds use a counting argument independent of any tree search.

For $M$ independent random partitions multiply the failure bound by $\binom M2$. Even $M=\lfloor2^{0.02N}\rfloor$ works asymptotically. Then each tree has at most one task with every cut breaking at most $N/60$ triples. For $b\ge1$, $b+d=o(N)$ and best forecast accuracy $p$, conditioning on the hint gives optimum $(1+p)/2+o(1)$ by the same argument.

## 6.4 What a tensor link preserves

**Rank and phase** (C, pp. 1–3). The minimum exact link dimension across a cut is the complex rank of the amplitude matrix, its Schmidt rank. A link factors the matrix through that dimension and a rank factorization attains it. Uniform positive amplitudes on $X$ give rank at most $r(S)$, exactly two if $r(S)=2$ because distinct live binary rows cannot be proportional.

For the four-bit support above take $\omega=e^{i\pi/3}$. In lexicographic $ab,cd$ order each digit $j$ denotes $\omega^j/\sqrt{12}$ and a dash denotes zero amplitude. Triples below follow splits $ab|cd,ac|bd,ad|bc$.

| Four rows of exponents | Unnormalized determinants | Ranks |
|---|---|---|
| `0000 / 0--0 / 0--0 / 0000` | $(0,-3,-3)$ | $(2,4,4)$ |
| `3013 / 3--0 / 5--5 / 0313` | $(-4,0,4)$ | $(4,2,4)$ |
| `3220 / 4--4 / 4--1 / 0250` | $(4,4,0)$ | $(4,4,2)$ |

Using $\omega^2=\omega-1$ and $\bar\omega=1-\omega$ gives unnormalized Gram matrix $12I$. At each zero determinant all order-three minors vanish and an order-two minor survives. Identical bit-basis laws conceal three orthogonal states distinguishable with one promised copy by a joint basis measurement.

**Tree recovery.** Give the alternating AND-rooted tree's zero outputs equal positive amplitudes. Suppress the degree-two root. Rank two characterizes precisely the unrooted edge splits. Write the support as $1-GH$ for root children $G,H$. If one side lies in $G$, setting $H=0$ supplies a common ones column. Three distinct binary rows are then independent, since dependence would imply three collinear cube vertices. Setting $H=1$ distinguishes residuals. The recovery theorem (E, pp. 3–4) gives two rows exactly for descendant blocks. Otherwise both XOR-rooted children are split. Each has two distinct nonconstant residuals by varying a touched branch against an untouched one, or holding a partial branch nonconstant while varying the other. Disjoint variables prevent cancellation. Thus $J-G\otimes H$ with all-ones $J$ has rank at least $2\cdot2-1=3$. Compress a sibling pair's reduced support isometrically to a qubit. Surviving ranks are preserved, so iteration recovers the unrooted tree. The checks found 29 rank-two splits among 32,767 at sixteen leaves and verified all 625 ordered shapes through eight leaves.

**Coherent selector** (Q, pp. 9–10). Let $|G_j\rangle=2^{-N/2}\sum_x(-1)^{f_j(x)}|x\rangle$. Each is a product of three-qubit path graph states with optimal tree bond dimension two. For $(|0\rangle|G_0\rangle+|1\rangle|G_1\rangle)/\sqrt2$, optimal peak dimension satisfies

$$
K\le\log_2 D\le K+1 .
$$

Root at the selector. Each data cut concatenates branch matrices of ranks $2^{k_j}$, yielding between their maximum and sum. All edge ranks are simultaneously attainable. For each block span the conditional vectors obtained by fixing its exterior. Parent vectors lie in both child-support restrictions, hence in the product of the supports. Expanding recursively in their bases supplies the tensors.

A normalized pure approximant of width $D$ has squared fidelity at most $(1+\min\{1,D/2^K\})/2$. Projecting onto a selector value cannot increase rank. The hard branch captures at most $D/2^K$ squared overlap by the flat spectrum. Bound the other by one and apply Cauchy–Schwarz to the branch norms. At $K\ge101$, $90\%$ requires $D>2^{100}$. Measuring the selector permits separate trees at the expense of coherence. A linear number of controlled phase operations prepares the coherent state. These tree bounds impose no unrestricted circuit lower bound.

## 6.5 Scheduling and the price of discovery

**Independent sets** (C, p. 4). For a feasible selection $I$ inside a conflict graph block, keep the exterior neighborhood union $B(I)$. Unequal unions have a singleton completion witness. For additive rewards retain a best representative per union and merge compatible representatives by union, dropping newly internal vertices. On a path of $4k$ jobs a proper prefix uses two classes, while the odd positions admit at least $2^k$ by varying jobs $1,5,9,\ldots$ and testing their right neighbors.

At most one bit suffices exactly when all nonzero cross-adjacency rows coincide, since singleton selections and the empty selection are feasible. This is binary cut rank at most one. Across a hierarchy this is rank-width at most one, equivalent to distance heredity by Oum's characterization (C, p. 5, ref. 3). Only feasible selections count here. The positive legal-state encoding passes the same rank-at-most-two test by the common empty-exterior column. The signed graph state has Schmidt rank $2^{\text{binary cut rank}}$ by orthogonal characters after removing local signs. The checks cover 2,063,284 oriented cuts on 33,866 labeled graphs through six vertices.

**Existence versus discovery** (E, p. 8 and C, p. 5). Start with forbidden indicators $(a\oplus b)(c\oplus d)$ and $(a\oplus c)(b\oplus d)$. Apply $r$ stages $h\mapsto(h\oplus z)t$ with fresh bits. Disagreement starts at $1/4$ and halves each time. Each support occupies $3/4$ by balance of the XOR. The exclusive fraction of either support is $q=1/(6\cdot2^r)$. For two known candidates with equal priors and $L$ independent copies,

$$
P_{\rm bits}=\tfrac12(1-q)^L,\qquad
P_{\rm collective}=\tfrac12\left(1-\sqrt{1-(1-q)^{2L}}\right).
$$

Common samples leave equal likelihoods. The positive kets have overlap $1-q$, giving the second expression by pure-state Helstrom discrimination. At $r=0,4,8,12,16$, reaching $5\%$ error takes respectively 13, 220, 3,536, 56,588 and 905,413 bit samples or 5, 80, 1,276, 20,407 and 326,513 optimal quantum copies. A noiseless membership query with $abcd=0101$, every $z=0$ and every $t=1$ separates this promised pair.

**Reproduction and open tests** (Q, p. 12). In [the hierarchy directory](proofs/06_hierarchy), use `python3 recursive_cuts.py` for the phase, tree and graph calculations and `python3 hierarchy_cost.py --full` for the compiler checks. The hierarchy compiler reports early, fixed and late widths $(1,2,2)$ and $(1,3,4)$ on grids of sides two and three. Aligned nine-bit triples give $(1,1,1)$ with $(K,D)=(1,2)$. The six-bit pair gives $(1,2,3)$ with $(2,4)$, and the nine-, twelve- and fifteen-bit pairs give $(1,3,4)$ with $(2,8)$. The signed-character calculation counts used columns minus sign-consistent connected components, since each two-entry row ties two kernel coefficients up to sign. Modular elimination checks six-bit cuts and direct truth tables check classical costs through nine bits.

The scripts verify small instances. Whether an optimizer discovers the predicted tree is a separate question. A learning test can vary hint quality, width and reuse independently, freeze the grouping before revealing the true selector, and compare against explicit wiring and the grid sketch. Above the bound, inspect extra information paths and distribution assumptions. Below it, measure the cost of finding a grouping. The optimal copying fraction, price of bounded depth and propagation of approximate substitution errors remain open here.

# 7. Which interventions can be derived?

The toggle and write example supplied the commands from outside. Here we run the construction in the other direction. Choose which distinctions have standing when two candidate outcomes are compared. Hold on to every old answer that can be preserved without sacrificing another. This yields a relation for each request. A separate construction in §7.6 identifies procedures by the substitutions an observer can make around them.

## 7.1 A convention for counterfactual change

Fix $x\in X$ and a nonempty goal $G\subseteq X$. Define

$$
\Delta_x(y)=\{i:x_i\ne y_i\},\qquad
R_X(x,G)=\{y\in G:\nexists z\in G,\ \Delta_x(z)\subsetneq\Delta_x(y)\}.
$$

This is inclusion-minimal change, the single-start possible-models rule with legality incorporated in the goal [1]. Every incomparable minimal alternative survives. Minimizing the number of changes would give a different theory. For example, the supports $\{1\}$ and $\{2,3\}$ are incomparable by inclusion. For any literal $\ell$ with nonempty extent $[\ell]$, let $P_\ell(x)=R_X(x,[\ell])$. A relation is a yes/no question on ordered pairs, once two slots and their roles are given. The diagonal of the goal relation recovers $G$ because $x\in R_X(x,G)$ iff $x\in G$. For sequential actions take the union over all intermediate outcomes.

**Frame dependence.** On two free bits setting the first to one at 00 selects 10. Add the protected answer $c=a\oplus b$ and the same four worlds are coded by even-parity triples. At 000, the target $a=1$ admits 110 and 101. Exchanging $b,c$ fixes the input and goal and exchanges the outputs. No deterministic, symmetry-respecting successful choice exists here. If all Boolean questions are protected equally then any two alternatives distinct from the start are incomparable, as their singleton indicators witness.

## 7.2 Conflict duality and parts

**T1.** For a false feasible literal $\ell$ on $i$, take the minimal sets of old literals on other coordinates inconsistent with $\ell$. The extra coordinates changed by the minimal repairs are exactly the inclusion-minimal hitting sets of these conflicts.

**Proof.** Releasing an old answer in each conflict is necessary. If the remaining protected answers still precluded $\ell$, they would contain a missed conflict. Every member of a minimal release must actually change. Binary values then fix the result. Conversely any successful change must hit every conflict. Dualizing recovers the conflicts [2]. Indeed a set containing no conflict has complement containing a minimal hitting set. Every nonunary minimal forbidden pattern can be seen by targeting one of its literals from a completion of the rest.

**T2.** Join two coordinates when some feasible target on each gives different sets of outcomes in opposite orders from some start. The connected components are the finest Cartesian product factors on these coordinates.

**Proof.** First join coordinates sharing a minimal forbidden pattern. No constraint crosses these components, and any product splitting such a pattern would allow combining separate extensions into an impossible world. This identifies the finest factors.

Suppose $\ell,k$ on distinct coordinates occur in a common minimal forbidden pattern. Start at an extension of the pattern with $\ell$ omitted. The rest is a conflict $C$ for setting $\ell$. Take $k$ and every old literal outside $C$, excluding the target coordinate. This set hits all conflicts by minimality of the conflicts. Prune it to a minimal hitting set. It must retain $k$. Thus some setting of $\ell$ destroys $k$. Conversely any disrupted $k$ in a minimal hitting set is its unique hit on some conflict, giving a joint minimal forbidden pattern. This proves symmetry of *possible direct disruption*.

Setting $k$ first does nothing at the chosen start, and setting it last guarantees $k$. The orders therefore differ. Conversely across independent factors a minimal edit cannot change a foreign factor, since that change can be undone. Options are independent, so the orders commute. This proves equality of components, even though the order graph can have extra edges within components. Retaining all outcomes matters.

## 7.3 When settings are forced

**T3.** The following conditions are equivalent.

1. Every feasible literal has a unique minimal edit from every start.
2. All minimal forbidden profiles have size at most two.
3. $X$ is closed under coordinatewise majority of triples.
4. Every feasible literal has a total successful setting, stable on starts already satisfying it, with jointly feasible pairs of settings commuting. The settings in this clause may even be nonempty relations.

**Proof.** Under condition 2 all conflicts for a feasible target are singletons. Overwrite the target and exactly what it forces, retaining all other values. Compatible settings agree on overlap by taking any joint realization as a witness. A larger minimal prohibition gives a target and a start satisfying the remaining literals. Each of those literals individually can survive, while the whole collection cannot. In a finite order a unique minimal element would be least. Commutation in 4 would also preserve each old compatible literal, by setting it before the target and commuting it to the end. Both are contradictions. A majority satisfies every unary and binary restriction because the two majorities share a witness. For a larger minimal prohibition take three completions each omitting a different one of its literals. Their majority violates it. The majority characterization is standard [3].

**T4.** Under T3 the abstract multiplication table of all distinct elementary-setting words, including identity, recovers $X$ and its primitive cuts up to point relabeling, polarity, duplicates and constants.

**Proof.** Use chronological products $AB$. A word overwrites a fixed mask, with the last write winning. Fixed points are the feasible worlds agreeing with those writes. Conversely every feasible partial-assignment fiber is a fixed set, by setting its literals. Each omitted nonconstant coordinate realizes both values in the image, and the image equals the fixed set. Thus fixed sets identify words as transformations.

Elements $c$ with $Ac=c$ for all $A$ are precisely the constant maps. All constants exist by setting complete profiles, and taking $A$ constant proves the converse. These elements recover the points. Compute $\mathrm{Fix}(B)=\{c:cB=c\}$ and pair complementary nonempty fixed sets. Both sides of each primitive cut occur. Conversely for two complementary fibers defined by partial assignments $P,Q$, either a coordinate is directly opposed or some $p\in P,q\in Q$ conflict by condition 2. In the direct case let $p$ be the opposed literal in $P$. The first fiber is contained in $[p]$ and the second is disjoint from it. They cover $X$, so the first fiber equals $[p]$. This requires the whole product table, including extensional equality of actions.

## 7.4 Which abstractions survive editing?

Let $\pi:X\to Y$ be onto. Give each space its own protected coordinates. Call the map exact for goals if for every $x$ and every nonempty $G\subseteq Y$,

$$
\pi\big(R_X(x,\pi^{-1}G)\big)=R_Y(\pi x,G). \tag{1}
$$

Images of outcome sets are ordinary sets. This statement ignores multiplicities, probabilities, resource costs and arbitrary microscopic goals.

**T5. Binary replacement.** If the block $S$ has two nonempty completion rows, replace it by their one-bit label, keeping all exterior coordinates. Equation (1) holds. One row also works.

**Proof.** If a detailed minimal edit keeps the label it leaves the entire interior untouched, since restoring that interior is legal. If a strictly smaller macro change achieved the goal, keep the edited interior when the label must still change and otherwise restore the old one. Binary labels ensure the destination label is correct. The exterior retains the changes of the proposed smaller outcome. The rectangle property gives a strict detailed improvement, impossible.

Conversely choose a minimal macro outcome and lift its label using minimal interior changes, retaining the old interior if possible. Any strict detailed improvement either improves the macro support or keeps it. In the latter case binary coordinates give the same macro result, contradicting the choice of interior. This proves (1). Exact maps compose by successive preimages, and (1) iterates for sequences of goals at the retained scale.

**Example.** Let $P$ assert that every one of $k$ pairs of bits disagrees. Forbid just $P=1,e=1$ with $e$ the exterior bit. From all internal zeros and $e=1$, setting $P=1$ has $2^k$ minimal realizations, all with macro result $(1,0)$. No probabilities were used.

**Failure.** Take $X=\{000,100,011,110,111\}$ with the last bit exterior. The first two interiors 00 and 10 share row $\{0\}$, while 01 has $\{1\}$ and 11 has $\{0,1\}$. Requiring exterior one selects only 011 from 000 and only 111 from 100. These images differ from the same starting macro state. No rule on this quotient alone can match both.

**T6. General criterion.** Fix $x$ and $v\in Y$. Write

$$
L(v)=\{w:\Delta_{\pi x}(w)\subsetneq\Delta_{\pi x}(v)\},
\qquad B(z)=\{\pi t:\Delta_x(t)\subsetneq\Delta_x(z)\}.
$$

Equation (1) holds exactly when, for all $x,v$, every $z$ over $v$ has $B(z)\supseteq L(v)$ and at least one has equality.

**Proof.** If $w\in L(v)$ is missing from $B(z)$, choose a lift $z'$ of $v$ minimal among lifts changing a subset of $\Delta_x(z)$. No lift of $w$ improves $z'$, by transitivity. Hence $z'$ survives the goal $\{v,w\}$ although $v$ is dominated. This proves coverage. For attainment take the goal $Y\setminus L(v)$. Some lift of $v$ must survive so its improvements project into $L(v)$. Conversely every goal containing $v$ either meets $L(v)$, excluding all lifts, or misses it, allowing the lift attaining equality.

## 7.5 The cost of exposing a smaller part

**T7.** Let the interior projection satisfy T3. Remove constants and bundle equal or complementary coordinates into one representative. For any output $f$ call a bundle active when some feasible pair differing only there has different outputs. Under all elementary settings of this projected interior, the exact equivalence for predicting $f$ after all words is agreement on the active bundles.

**Proof.** To expose one differing active bundle, set all others to their shared values in a witnessing pair. Both values of the test bundle are compatible with every setting and so survive. For the reverse direction, connect two profiles agreeing on active bundles by single-bundle steps. Among still mismatched target literals choose one whose setting changes the fewest bundles. It changes only mismatches. If it changes another bundle, that literal is implied and its setting changes a subset, strictly smaller since mutual implication would put both in one bundle. This is impossible. Each step is inactive and preserves $f$. All settings overwrite fixed masks so agreement on active bundles persists through every word.

For free interior bits, let exterior one be possible only at all zeros. The row label is OR, and all bits are active. Clearing all but one exposes that bit. The all-ones input and the input missing only that bit need $n-1$ writes in the worst case. T5 allowed only macro goals. Here the observer acts inside the object and reads its completion row.

## 7.6 A second route to operations

Assume a repeatable rule for joining records, modeled by the free monoid of strings, and one binary observable $O$ on strings. Define

$$
h\sim k\iff \forall v,\ O(hv)=O(kv),\qquad
a\equiv b\iff\forall p,v,\ O(pav)=O(pbv).
$$

Appending $a$ induces $[p]\mapsto[pa]$ on the first quotient. Two strings induce the same function exactly when equivalent in the second. These are the residual states and syntactic monoid of automata theory [4]. If $O$ asks whether 101 has appeared, 0 and 00 are the same state but different procedures as witnessed by 101 versus 1001. Meanwhile 00 and 000 act identically.

This requires a rule for putting the same piece into different slots. An unlabelled transition relation omits it. With $s$ named starting states, $k$ distinct successors at each, and $k$ shared commands assigned bijectively to each row, $(k!)^{s-1}$ assignments remain up to global command renaming. Already on a single bit, identity and flip generate the same unlabelled possibilities as writing zero and writing one.

## 7.7 Recursing on open procedures

Take a finite monoid $M$. Form $B(M)$ of distinct functions $x\mapsto axb$ with $a,b\in M$, using ordinary function composition (right argument first). This is closed by associativity. Iterate $M_0=M$, $M_{k+1}=B(M_k)$. Each level permits independently variable lower-level arguments. These are open procedures. A closed one-bit register retains only one bit.

**T8.** For chronological products at the base and $n=2^k$, the numbers $|M_k|$ for the base monoids generated respectively by flip, by both constant writes, and by flip and both writes (each including identity) are respectively

$$
2,\qquad 2n+1,\qquad 3\cdot2^n-2.
$$

**Proof.** At level $k$, describe an element by $n$ constants interleaved with $n-1$ arbitrary probes from $M$. Identify two descriptions iff they give identical products for every gap filling. The product of descriptions multiplies odd slots in order and even slots in reverse order. This holds for one slot. For a wrapper $u x v$, test against arbitrary tuple $x$ and old probes $y$. Expansion starts $u_1 x_1 v_1 y_1 v_2 x_2 u_2 y_2 u_3 x_3 v_3\cdots$. The $2n$ constants occur freely in a fixed permutation and the $2n-1$ probes vary independently. Composition with a wrapper $(r,s)$ gives $(ur,sv)$ in old products, which yields exactly the claimed alternating rule. This proves induction.

Flips retain parity alone. For writes, remember the last nonidentity slot and its value, or all empty. Opposing writes between different final positions separate them. For both, without fixed writes there are $2^n$ strings of flips or identities. With last write at $j$ there are $2\cdot2^{n-j}$ possibilities, since earlier contents are erased. Empty probes distinguish permutations from constants. Varying a gap write between different last writes is erased only by the later one. A zero write in any gap following the last write measures the remaining suffix parity, so differences recover each subsequent flip. The empty-gap result recovers the written bit. The analogous suffix tests and total parity recover the no-write case. Summing proves T8.

**T9.** Keep the unknown slots restricted to identity and writes. One experiment chooses an initial bit, fills gaps and reads one final bit. With fixed, nonadaptive experiments, writes and identity as probes require exactly $2n$ tests. Adding flip probes reduces this to $k+2$.

**Proof.** To distinguish a last write of value $c$ in positions $j$ versus $j+1$, the last external write must occur in gap $j$ and supply the opposite value. At $j=0$ use all empty versus first-slot write, counting the initial bit as gap zero. Both values are needed for each gap. Those tests suffice because the pair of readings agrees before the last write and disagrees thereafter. With flips available, run both initial values with no probes to identify all empty or the written bit. Assign positions distinct $k$-bit codes ending with the zero code. For each code bit flip exactly in gaps where adjacent codes differ in that bit. The flips after the last write telescope to its code bit. XOR away the known written value. Counting $2n+1$ possibilities proves optimality.

The storage requirement, cost of probing a hidden procedure and cost of evaluating one are different resource questions. See [5] for related work on products revealed out of order.

**Boundary of the derivation.** The first construction needs a marked family of answers and the inclusion rule. It can leave genuine branching. The second needs a notion of repeatable composition and a test on the result. An action there is itself a row class. In both settings we can ask exactly which distinctions separate interventions. Neither construction infers a unique physical mechanism from observed possibilities alone. Proof labels S and T1–T9 preserve the earlier manuscript's numbering. Its numbered references [1]–[5] are collected at the end of this volume.

# 8. What survives a change of vocabulary?

There are three different demands on a summary. A command might have a unique next label. It might instead have several possible labels that are predictable as a set. Even in that case it is a further requirement that the summary generate the right set by applying minimal change to its *own* questions. This chapter classifies the first demand and gives a synthesis test for the last. The distinction between them is essential for recursive emergence.

## 8.1 From pairs of options back to questions

A vocabulary is now a separating family of nonconstant binary cuts on a given finite point set, with polarity and duplicates ignored. Define the interval

$$
I(x,z)=\{y\mid\Delta_x(y)\subseteq\Delta_x(z)\}.
$$

It consists of the points that agree with $x,z$ wherever they agree with one another. This definition is symmetric in the endpoints. It is also the closure of two points under the common-answer construction in §1.

**A1.** The result of every two-option request from every start determines all intervals, and conversely. For distinct $y,z$, only $y$ survives the request $\{y,z\}$ from $x$ precisely when $y\in I(x,z)$. Equal change sets would imply equal destinations in a separating binary vocabulary. Knowing the intervals gives every strict improvement and thus the survivors of any goal.

**A2.** A cut is admissible when each side contains every interval between two of its points. A family realizes the observed intervals if and only if all its cuts are admissible and every exclusion $y\notin I(x,z)$ has a witness, a selected cut agreeing on $x,z$ and disagreeing on $y$. Include $x=z$ for separation. Indeed the first condition keeps required points in every box and the second removes all the others. There is a unique largest vocabulary whenever representation is possible. Finding a smallest one is set cover on the exclusions. In a realizable system a cut is mandatory precisely when it is the sole possible witness of some exclusion.

For five points with no third point between any pair, all five singleton tests work. So do four tests with positive sides $\{0,j\}$ for $1\le j\le4$. Three cannot work. An adjacent pair in the cube together with any other point would give a between-point, and the three-cube contains at most four independent vertices by matching along one axis. No four-cut solution is invariant as a family under all permutations, whose orbits here have sizes five and ten.

More generally the cheapest permutation-invariant realization of this example on $N\ge5$ points uses $N$ cuts, by counting orbits of subsets up to complementation. Independent random binary questions exclude a specified third point with probability $1/4$ each. A union bound yields a realization with $k$ cuts if $N\binom{N-1}2(3/4)^k<1$. Counting distinct profiles gives the logarithmic lower bound. Full symmetry can therefore cost a factor of order $N/\log N$. The [technical appendix](proofs/08_structure/Appendix.md) also gives a sufficient condition for unique recovery using paths that flip each differing bit exactly once.

## 8.2 A Boolean lattice of deterministic abstractions

**A3.** Call a cut *stable* if requesting either side has a unique minimal outcome from every start. Stability is recognized from the menus. Every stable cut belongs to every realizing vocabulary. Among pairs crossing it choose a pair $u,v$ with inclusion-minimal change set. Each endpoint is the other's least edit into the opposite side. Thus every coordinate on which they differ is fixed throughout each side and opposed across the two. Each such coordinate is exactly that cut up to polarity. In a reduced vocabulary this gives an edge differing only on that cut.

For a primitive cut, stability is equivalent to absence from all minimal prohibitions of arity at least three. T1 proves sufficiency because every relevant conflict is then a singleton. Conversely target its literal in a larger minimal prohibition from a start realizing the others. Each old literal in the prohibition can individually be retained, but all cannot be retained together. No least repair exists.

A stable coordinate changes under a different elementary setting only if the target forces its new value. Indeed T1 gives a conflict hit only there. The corresponding minimal prohibition is binary since it contains the stable coordinate. Conversely every forced change is necessary. Hence every command either retains the coordinate or writes a specified constant. The projection to all stable coordinates is itself pairwise determined, since any minimal prohibition in this projection would be minimal on the same literals in the original world.

**A4. Classification theorem.** Fix all feasible elementary settings in a given vocabulary, retaining all minimal outcomes. Write $K$ for the $m$ distinct stable cuts. A surjection $q$ is autonomous and deterministic if for every command $\ell$ there is a function $g_\ell$ with

$$
\{q(y)\mid y\in P_\ell(x)\}=\{g_\ell(q(x))\}\quad\text{for every }x.
$$

The resulting partitions are exactly the projections onto subsets of $K$. With the order of increasing information they form a Boolean lattice with $2^m$ members. Constraints may couple the stable bits. The theorem counts distinct partitions, irrespective of how many patterns each partition realizes.

*Proof.* The preceding retain-or-write law supplies every listed projection. Three steps prove necessity.

1. **Every unstable bit is forgotten somewhere.** Choose a larger minimal prohibition containing it and request a different literal in that prohibition from a start realizing the rest. A minimal repair keeping the bit exists because it can coexist with the target. Another repair breaks it. To construct the latter, hit the designated conflict at that bit, include all coordinates outside the conflict except the target and prune to a minimal hitting set. No other minimal conflict lies strictly inside the designated one. Its unique hit must remain. Determinism makes both outcomes share a label.

2. **One forgotten difference propagates.** Suppose two equally labeled starts differ at $i$. Choose any $u,v$ differing at $i$ with $I(u,v)=\{u,v\}$. Match the starts to these endpoints by their $i$-values. Issue the same settings for all coordinates common to $u,v$. On each branch choose a minimal outcome changing only mismatches with its own destination. The destination is feasible, so a minimal option inside that box exists and is globally minimal. Already matched bits persist. The final states lie in the two-point interval and differ at $i$, so they are $u,v$. Their labels remain equal.

3. **Split intervals.** Keep every coordinate constant within each label class. By step 1 these are stable. Any two points agreeing on these retained answers can be joined inside their interval by splitting at third points until only two-point intervals remain. The change sets decrease strictly at each split. Every resulting edge changes some forgotten coordinate, so step 2 collapses it. The label is exactly the retained projection. The one-cut edges constructed in A3 distinguish all different subsets and witness the refinement order. $\square$

**Consequences.** If a readout varies within a full $K$-fiber, some edge there changes the readout. Apply step 1 to a differing coordinate, then step 2 to that edge. A single start and a fixed word of at most $|D|$ commands admit branches with different final answers. A function of $K$ has a uniquely determined answer given the initial *whole* $K$ pattern and word. Its current answer alone need not suffice.

Stable projections also lift every retained goal exactly, with one minimal detailed realization per surviving macro outcome. For a fixed feasible pattern of retained answers, every extra change is forced by a single requested literal. Otherwise a minimal conflict with that pattern would yield a larger prohibition touching a stable coordinate. Consequently nested retained changes give nested least detailed changes, and incomparable retained changes remain incomparable. This proves the claim, including where the detailed world has branching elsewhere.

Change the command alphabet to **all two-point goals** and only the constant deterministic partition survives on three or more points. If $x,z$ have one label and $y$ another, requests $\{x,y\}$ and $\{z,y\}$ force each of $x,z$ between the other and $y$, impossible. An injective partition fails because a triple has at most one middle point, so some start faces a tie. A theorem about what emerges must specify the operations available to an observer.

## 8.3 Can a quotient generate its own menus?

**C1.** For a surjection $\pi:X\to Y$ and $u=\pi x$, form

$$
\mathcal J_x(v)=\{\pi I(x,z)\mid \pi z=v\}.
$$

An exact binary recoding of $Y$ for every lifted goal exists precisely when the following tests pass.

1. Each family has an attained least member under inclusion. Merely computing an intersection is insufficient.
2. That least member is independent of $x$ in the fiber over $u$. Call it $J(u,v)$.
3. The proposed intervals $J$ pass A2 on $Y$. If some coordinates must be retained, enforce their admissibility and restrict the remaining cuts to the allowed family.

*Proof.* In a goal containing $v$, that label survives if some interval image misses every other offered label. To remove a possible improvement of the *same* label, take a minimal lift of $v$ within that interval. This only shrinks the image. A binary macro rule has just one interval for $(u,v)$. Testing one competitor at a time identifies its required contents as the intersection of all images. Offering every competitor outside this intersection together forces an image attaining it. Conversely an attained least image decides the test for all sets of competitors, and A2 realizes it. This solves the inverse version of T6. It can require exponential enumeration.

**C2. Three or more atomic row labels.** Write the live rectangles as $B_i\times C_i$, with distinct exterior rows $C_i$. Changing an indivisible categorical label always changes the same single coordinate. Exactness then requires pairwise disjoint $C_i$ when there are at least three labels.

Suppose $A,B$ share $e$ and a third row $C$ admits $d\ne e$. Choose interiors $s$ in $A$ or $B$ and $t$ in $C$ at minimum Hamming distance between those sets. Say $s$ is in $A$. From $(s,e)$ offer $(B,e)$ and $(C,d)$. The categorical rule keeps only the former. Yet $(t,d)$ survives in detail. A strictly improving $C$ lift would be closer to $s$, while an improving $B$ lift would be strictly closer to $t$. Thus every third row must equal $\{e\}$. One of the distinct original rows has another exterior, and can now serve as the third row against the other two, a contradiction. Disjointness alone is insufficient. The appendix gives the exact additional box condition.

In the finite survey of 350,460 three-label cases in three and four bits, only 432 passed with one categorical coordinate. Keeping the exterior bits fixed, the smallest successful binary label codes required two cuts in 137,364 cases and three in 2,352. The remaining 210,744 had no exact binary label code. The categorical test is separate. These counts include named worlds and relabelings. For a working recode take $000,011,101,110,111$ with the last bit exterior. Give interiors $00$, $\{01,10\}$ and $11$ the codes $00,01,11$ respectively. Contrast the representative-dependent failure in T5.

**C3. Storing a count versus editing it.** On $n$ free interior bits let weight $i$ admit a common exterior symbol and a private one for $i$. Use fixed distinct exterior bit strings. The completion row is the count, requiring $\lceil\log_2(n+1)\rceil$ storage bits. Exact binary edit semantics with label cuts and the fixed exterior need **all $n$ thresholds** $[i\ge j]$.

Every box between weights $i,j$ contains an interior of every intervening weight by a path of single-bit flips. A lift flipping bits in one direction alone realizes just those weights. Combining with legal exterior values in the exterior box proves C1 with the threshold intervals. Using the common exterior at both ends, each protected label question must keep all intermediate answers whenever the endpoints agree. It switches at most once along the chain. Adjacent counts need a separating switch, hence one threshold per gap. For instance from count one, choosing two versus three favors two. Ordinary integer codes $001,010,011$ reverse that preference. Thresholds can be generated from the stored integer as needed. Group counts also add recursively, since unit paths visit all intermediate sums and monotone paths realize exactly those sums.

## 8.4 The smallest warning about pair tests

**C4.** Around an eight-cycle, use these successive profiles and labels.

| Profile | 0000 | 0001 | 0011 | 0111 | 1111 | 1110 | 1100 | 1000 |
|---|---|---|---|---|---|---|---|---|
| Label | U | B | V | C | U | B | V | C |

Complementation preserves the labels, so the entire projected choice rule is independent of the hidden representative. From $U$, both $B,V$ survive when offered together. Both $C,V$ survive when offered together. Offering $B,C,V$ leaves only $B,C$. One lift of $V$ is blocked by $B$, the other by $C$. Each competitor alone leaves one route. Together they block both. In any fixed strict dominance relation an option undominated on two menus stays undominated on their union. No single such relation on labels works here.

The [appendix](proofs/08_structure/Appendix.md) gives a seven-point witness, smallest under representative independence. Briefly, a violation requires two incomparable minimal interval images for the same endpoints. These images are recoverable from which competitor sets permit the destination, by taking minimal sets of excluded competitors. They are shared across starting representatives, and reversing endpoints yields the same family by symmetry of intervals. Both endpoint fibers therefore require at least two points. Two competing labels require two more. At six, the four cross boxes must contain the two singleton competitors $B,C$ in a checkerboard, each box containing exactly one. In a coordinate distinguishing $B,C$, these four inclusions force both source endpoints to have one value and both destination endpoints the other. To see this, the two diagonal boxes must admit the bit of $B$ and the off-diagonal boxes its opposite. Equal bits at any source and destination force a contradiction in the other three boxes. In all other coordinates $B,C$ agree. Hence any box containing $B$ also contains $C$, impossible.

The basic object that survives here is a **family** of minimal interval images. Keeping it yields the exact projected choice rule. Replacing it by the intersection discards the multiplicity of routes that matters on unions. This clarifies why A1 works on the original binary worlds and can fail after compression.

## 8.5 Is the result of greedy compression canonical?

**C5.** Fix exterior observer bits and a positive block bound $b$. Delete any nonempty internal block of size at most $b$ with one live completion row. Replace a block of size two through $b$ with its row bit when it has two live rows. Allow the entire current interior when it fits. Every maximal sequence ends at the same map up to permutation and polarity of the surviving bits, retaining multiplicities. Trees of intermediate mergers can differ.

*Proof.* Each step decreases the number of bits. Disjoint moves commute by substitution, and nested moves rejoin by finishing the larger block. Consider an overlap $AB,BC$ with all three parts nonempty. If $ABC$ has at most two rows, either branch can finish it because consuming the overlap leaves a block within the bound.

Otherwise color each $ABC$ assignment by its exterior row, using zero for impossible assignments. Fixing $B$ gives an $A$-by-$C$ matrix. Across all such matrices at most two nonzero row vectors and two nonzero column vectors occur. There are at least three live colors. Some matrix has more than one live color, since otherwise the two row types could carry at most two colors. It must use both row types or both column types, hence contains every live color. It therefore uses both types of each kind.

A monochromatic live matrix would supply a row and column with just that color and zeros. In the rich matrix after removing duplicate and empty rows and columns these cover three of the four cells, allowing at most two live colors. Thus every live matrix uses both dictionaries. Its empty and duplicate row classes are determined by the column dictionary, and conversely. On the two-by-two core the matrices agree up to a row permutation and also up to a column permutation. A nontrivial swap of both would give half-turn symmetry, allowing at most two colors. All live matrices therefore coincide. The overlap is an independent factor. The two replacements reduce to the row bit of $A$ alone and of $C$ alone. Finish the other exclusive side on either branch, retaining its bit if it is already a singleton. These steps join as maps on the original points. Termination and local joining give confluence by induction on the remaining number of bits. $\square$

For a total nonconstant Boolean output, the least sufficient block bound for reduction to one bit is the smallest maximum fan-in of a read-once formula after dropping irrelevant inputs. Each merge supplies a gate. Conversely, each gate exports at most one bit and can be reduced bottom-up. For parity two suffice. For “exactly one of $n$” on $n\ge3$ free bits, every proper block of at least two inputs has three rows corresponding to weights zero, one and larger. The first merge needs all $n$. If one forbids the last full-block reduction, even three-bit parity without a fixed exterior has different terminal maps depending on the first pair. The boundary convention is part of the theorem.

# 9. Time, preparation and the price of erasure

What would let an outside observer say that a device has a past? Here are two different ways of adding structure to a static world. One designates an origin and restricts permissible histories. The other asks a reversible machine to implement a visible rule that forgets the past. The second construction places a precise price on preparing such a machine.

## 9.1 Which direction?

**B1.** Under the full elementary menus, every point can reach every other on some branch. Given current $x$ and desired $y$, request a mismatched answer of $y$. Since $y$ is feasible, some minimal edit changes only mismatches with it. Each step strictly decreases the number of mismatches. Run the same argument from $y$ to $x$. Any quantity nondecreasing along every permitted edge has to be constant. This is possible reachability. It gives no strategy for success against an adversary who chooses the branch.

**B2.** Specify a preparation $o$. Forbid an answer that has departed from its value at $o$ from returning to it. Then possible persistent reachability from $x$ to $y$ is exactly

$$
x\le_o y\quad\Longleftrightarrow\quad x\in I(o,y)
\quad\Longleftrightarrow\quad \Delta_o(x)\subseteq\Delta_o(y).
$$

Persistence implies inclusion. For the converse, B1 changes only old mismatches with $y$, which by inclusion have not yet departed from $o$. On the stable projection, record each departure as an event. No forbidden pair consists of two initial values. A prohibition can therefore say that two events conflict or that one requires another. The feasible sets are exactly the prerequisite-closed sets without a conflicting pair, since the projection is pairwise determined. Simultaneous departures are allowed.

In $X=\{00,10,11\}$, starting from $00$ makes the second departure require the first. Starting from $11$ reverses that dependence. Starting from $10$ makes the departures conflict. The same table supports three histories.

**B3.** Take a finite monoid of distinct state transformations containing every constant. Hide the order of each product, retaining only $\{AB,BA\}$ for each pair. The constants are exactly the elements which always appear in their own unordered entry against every partner. A nonconstant fails against a constant. Against the constant for point $x$, the products with $A$ are the constants for $x$ and $A(x)$. If the set has one member, $A(x)=x$. This reconstructs every transformation on points and hence composition up to the global choice of order convention. The procedure recovers functional roles without a clock.

## 9.2 Exactly how much hidden space?

**B4.** Commands $a$ act by deterministic maps $f_a:Q\to Q$ on a finite nonempty visible state space. A simulator has a finite hidden space $\Omega$, a fixed readout onto $Q$, one designated start per visible value and **one fixed permutation per command**. Starting from any designated state, every word through length $H$ must give the right answer at every prefix. The machine gets no fresh space or external record during a word. It may be designed for the specified horizon.

Define $n_0(r)=1$ and update simultaneously by

$$
n_{t+1}(r)=(Tn_t)(r)
=\max\left\{n_t(r),\ \max_a\sum_{q:f_a(q)=r}n_t(q)\right\}.
$$

Then the exact least cardinality is $W(H)=\sum_r n_H(r)$.

*Proof of necessity.* Count the distinct hidden states reached in each class through step $t$. They remain counted at step $t+1$. For each command separately, injectivity requires distinct destinations in class $r$ for every reached source mapped visibly to $r$. Different commands can reuse destinations. This gives the recurrence as a lower bound.

*Proof of sufficiency.* In each class allocate nested sets of sizes $n_0(r),\dots,n_H(r)$. For a command, inject the initial sets into the required next sets. Extend that partial injection from the next domain layer into the following destination layer, preserving all earlier assignments. For every destination, earlier images use exactly the places already counted for the earlier sources. The recurrence leaves enough room for the new sources. Repeat, then match unused domain and codomain points arbitrarily to complete the permutation. Repeat independently for every command. Induction on word length verifies every prepared trajectory. The maximum over commands in a row of $T$ is a capacity constraint. One actual step still applies the same named command to every hidden state.

If correctness were required on **all** hidden starts, each visible command would be surjective because its hidden permutation is onto. It would then be a bijection. Restricting starts makes apparent erasure possible.

## 9.3 Removing a state can increase the cost

| Commands | $W(0)$ | $W(2)$ | $W(4)$ | $W(8)$ |
|---|---:|---:|---:|---:|
| Flip one bit | 2 | 2 | 2 | 2 |
| Write zero only | 2 | 4 | 6 | 10 |
| Flip or write zero | 2 | 5 | 13 | 89 |
| Write either value | 2 | 8 | 32 | 512 |
| Two free bits, write one | 4 | 16 | 64 | 1,024 |
| Two bits, forbid $11$, set one | 3 | 21 | 144 | 6,765 |

**B5.** In the final row, commands use the unique minimal feasible setting from T3. Let $p$ count places over $00$ and $r$ those over each outer state. Clearing a bit merges one outer state with $00$. Setting a bit to one can force the entire system to the corresponding outer state. Thus $(p',r')=(p+r,p+2r)$, starting at $(1,1)$. By the Fibonacci recursion $W(H)=F_{2H+4}$, with $F_0=0,F_1=1$. The growth factor is $\varphi^2=(3+\sqrt5)/2$, or about $1.388$ additional bits per command.

**B6.** In a nontrivial T3 world with every elementary setting, drop constants and duplicate cuts. A free $d$-cube has $W(H)=2^{d+H}$ by doubling each destination class. Otherwise some pair misses an assignment. The pair realizes exactly three configurations because a smaller projection would imply a constant or duplicate. After polarity changes this is B5. Setting either retained bit projects to its setting on the pair because logical forcing of its partner is unchanged by projection. Selecting one initial lift per pair value turns any simulator into a pair simulator. There is consequently a gap between one bit per command and at least $\log_2(\varphi^2)$ in this class. Allowing simultaneous writes changes the rate.

## 9.4 The preparedness of the starting state

**B7.** Let $\rho=\lim_{h\to\infty}W(h)^{1/h}$. The operator $T$ is monotone, homogeneous for nonnegative scalars and subadditive. Comparing $T^t\mathbf1$ with $W(t)\mathbf1$ gives $W(s+t)\le W(s)W(t)$, so subadditivity of the logarithms gives the limit. Now allow any finite capacity and any nonempty set of correct starts per visible class at horizon $H$. Let $\alpha$ denote the smallest fraction of correct starts over those classes. Then

$$
\sup_{\text{finite simulators}}\alpha=\rho^{-H}.
$$

*Proof.* For $H>0$ let $s$ count good starts per class. The necessity argument with initial counts $s$ gives $T^Hs\le s/\alpha$. Iterating and comparing with $\mathbf1\le s$ gives $\rho\le\alpha^{-1/H}$. Conversely for $\lambda>\rho$, the positive vector $w=\sum_{t\ge0}\lambda^{-t}T^t\mathbf1$ converges and satisfies $Tw\le\lambda w$ by subadditivity and continuity. Approximate large multiples of $w$ by positive integer initial counts. The construction in B4 gives final capacities $T^Hs$. By continuity and homogeneity the worst fractions approach at least $\lambda^{-H}$. Let $\lambda$ decrease to $\rho$. The case $H=0$ is immediate.

For twenty writes of either value, the best fraction in the worst readout class is one in $2^{20}$. With only a zero write $W(H)=H+2$ and $\rho=1$. A huge zero class lets the worst fraction approach one for fixed $H$, although equality remains impossible for $H>0$. Minimum total size and the largest permitted fraction of starts are different optimizations. No distribution of physically realized states or thermodynamic law enters this calculation.

**Growth and products.** In the directed graph of commands an in-component merge of two distinct sources by one command forces exponential growth. Carry a destination count around paths to both sources and merge again, doubling within bounded time. Otherwise each preimage sum has at most one term from its own strongly connected component. Give a component $C$ degree zero initially. In topological order maximize over incoming sources in an earlier component $B$ the value $d(B)+1$ if that sum also has an internal term, and $d(B)$ otherwise, retaining zero as a candidate. Then $n_h(r)=\Theta((1+h)^{d(C)})$ in $C$. A fresh sum has at most this order. An internal sum adds at most one degree less each step, and recirculating a maximizing such sum along a bounded return path attains the extra degree. Thus hidden bits grow at bounded, logarithmic or linear order for a fixed finite machine.

Independent parallel commands including idle multiply growth factors. On product vectors their preimage sums separate. Editing one factor per step gives the larger factor instead. Projection gives necessity. For sufficiency take the product of the two series vectors above for a common $\lambda$ above both rates. The one-factor operator expands this product by at most $\lambda$. Take roots and then decrease $\lambda$. The [technical appendix](proofs/08_structure/Appendix.md) spells out both arguments.

The same mathematics now applies to a trained model considered as a stateful participant. A readout can hide distinctions in the weights, optimizer or cache. A later input, intervention or lesson may bring those distinctions back into view.

# 10. When two models are the same object

Give two networks every legal input to a small lookup problem. They agree on every answer. Now stop the first halfway through and ask the second to finish. It fails. One network marks the address it wants. The other marks every address *except* the one it wants. A single extra operation lets each read the other's message. After a change to the problem, that same operation faithfully transfers a mistake.

This example separates four possible goals for a student. It may reproduce decisions, preserve the distinctions between inputs, take over part of a computation, or learn like its teacher after further instruction. Each goal gives the observer different powers.

## 10.1 Identity under interaction

Let $\mathcal P$ specify permitted policies, including inputs, resets, adaptive interventions, stopping rules and recorded observations. Write $T(M,p)$ for the visible transcript of interacting with model $M$ under policy $p$. Define

$$
M\equiv_{\mathcal P}N
\quad\Longleftrightarrow\quad
\mathcal L(T(M,p))=\mathcal L(T(N,p))\quad\text{for every }p\in\mathcal P.
$$

Equality of laws is an equivalence relation. Each class is one object at this interface. Enlarging the policy set refines the partition, with a canonical map back to the old classes. Joint transcripts matter. A fair bit sampled once and repeated agrees in every one-time marginal with fresh fair bits, but two consecutive observations distinguish their laws.

For a deterministic cut inside a model, let $R(h)=(D(h,c))_{c\in C}$ list downstream decisions for internal state $h$ and legal continuations $c$. On aligned inputs, write $A(x)$ and $B(x)$ for two such profiles. A translator $B=f\circ A$ exists exactly when every pair merged by $A$ is merged by $B$. Pick any representative per $A$-class to prove sufficiency. A violating pair and one separating column refute it. Mutual translation gives a bijection of classes. Even reversing all visible bits preserves those classes, so named outcomes deserve a separate check.

To reuse a translated state, require agreement of readouts and, for every action $a$,

$$
F(U_A(h,a)) \equiv_B U_B(F(h),a).
$$

Here $F$ realizes the translation in the receiver and $\equiv_B$ respects future actions. Induction transports any finite action sequence. On the disjoint union of two finite closed machines, start with equal readouts and split each block by the successor blocks for each action. Each round adds one step of foresight. With $n$ states at most $n-1$ strict rounds are possible. At stability, substitution preserves all finite continuations. Multiple substitutions follow one at a time when every intermediate combination is legal. Otherwise the joint substitution needs its own check.

## 10.2 A complete example in learned attention

Sixteen employees have desks given by a deterministic table $P$ with one-hot rows. We also use $P(i)$ for employee $i$’s assigned desk. Each desk holds a bit in $x$. For employee $i$, the following rule uses a shared learned score matrix $W$ twice.

$$
L_W(q)=\operatorname{softmax}(qW),\qquad
q=L_W(e_i)P,\qquad r=L_W(q),\qquad D(q,x)=\mathbf1\{rx>1/2\}.
$$

The decision equals $x_t$ for every payload precisely when $r_t>1/2$. Necessity follows by lighting only desk $t$. Sufficiency follows because all other desks together have less weight. Under permutations of desks the certified models below realize exactly 16 decision profiles. A four-bit index suffices and is necessary. For independent fair payloads sampled independently of the index, the index carries zero mutual information about the answer. It determines **which distinction to ask of the payload**. An encoder told the index can send one answer bit. An encoder that must support every later index needs 16 bits since any changed position can be queried.

The following are sufficient inequalities on the saved matrices, checked as rational comparisons on their stored entries. The deductions use real arithmetic. These learners were small tied attention systems trained on the final bit.

**Direct read.** In 17 matrices each diagonal exceeds every rival in its row by at least $8.6$, and row ranges are at most $11.3$. If $q_t\ge0.8$, the target beats every rival by at least $0.8(8.6)-0.2(11.3)=4.62$ in score. Its probability exceeds $0.8$ because $(1+15e^{-4.62})^{-1}>0.8$. A deterministic table carries at least that mass to the next intended address, including when addresses collide. Induction from a one-hot query proves correctness at every finite depth.

**Exclusion read.** In 15 matrices each off-diagonal exceeds the diagonal by between $59$ and $62$, and off-diagonal spread within a row is at most $0.2$. The first read gives employee $i$ less than $e^{-59}$ mass and every other employee more than $0.055$. On a permutation there is one gap $g=P(i)$. Move another employee onto $P(i)$ and the unique gap moves to the vacated desk. In either case the second read favors $g$ over any rival $k$ by at least

$$
59q_k-62q_g-0.2>3.04.
$$

This follows by isolating rows $k,g$ and bounding the remaining spread. The gap receives more than $0.58$ probability, so the edited model reads the vacated bit, correct half the time under fair independent bits. Even without the edit, inserting another permutation before a third read exposes the method. The intended address now has mass above $0.58$ and each rival below $0.42$. Exclusion makes every rival beat it by more than $7.9$ in score.

An ideal complement code $C(q)=(\mathbf1-q)/15$ explains why the original restriction helped. For row-stochastic $P$,

$$
C(q)P-C(qP)=(\mathbf1 P-\mathbf1)/15.
$$

Thus recoding commutes with pooling exactly when the column sums are one. The trained exclusion weights approximate this construction. The inequalities above establish their actual decisions.

## 10.3 Exchanging a computation and pricing the missing information

Hand the first model's $q$ to the second. Within each family the same bounds preserve the donor's selected bit. Across families an exclusion receiver suppresses a direct peak. A direct receiver gives an exclusion gap less than $0.35$ mass because its off-diagonal spread is at most $2.7$ and each rival's score exceeds the gap score minus $2.08$. Lighting the donor's selected desk witnesses both failures.

Insert one extra exclusion read for cross-family exchanges only, using supplied family labels. For a gap it produces mass above $0.58$ there and below $0.048$ on each rival. The direct receiver's score advantage exceeds $11.3(0.58)-8.6(0.048)-2.7>\ln 15$. For a direct peak, the donor puts over $0.9972$ on target and at most $e^{-8.6}$ on each rival. The extra read leaves less than $e^{-58}$ on target and more than $0.054$ elsewhere. The final exclusion advantage again exceeds $\ln 15$, sufficient for a majority. All ordered pairs now preserve the donor on permutations and the specified edit. This includes the donor's errors. With two vacancies, even two exclusion receivers can disagree on the same message.

What survives if only the selected desk labels remain? Form a bipartite graph with one edge per attainable pair $(A(x),B(x))$. The finest common deterministic summary is the connected component. Any common value must agree across each edge and hence along paths. Conversely either endpoint gives its component.

**Two-way recovery with a helper.** The helper sees both labels and broadcasts one message. Each receiver knows one label and must recover the other. If $\Delta$ is maximum degree, the exact fixed-length cost is $\lceil\log_2\Delta\rceil$ bits. Incident edges need distinct messages. Pad the two sides to equal size and fill degree deficits with edges, allowing repeats. In this regular bipartite multigraph, counting edges from any subset proves Hall's condition. Repeatedly removing perfect matchings gives $\Delta$ colors, hence a sufficient message. With only $m$ symbols, maximize the probability mass of a subgraph of degree at most $m$. The same coloring argument makes this attainable.

Permutations give only diagonal pairs and cost zero. Targeted sharing gives all off-diagonal pairs, one connected component and degree 15. It costs four bits. Under uniform sharing, $m$ cyclic shifts achieve the degree bound $\min(1,m/15)$ for joint success. Allowing both domains gives degree 16. This prices the two discrete profiles. A floating-point state could contain extra clues.

## 10.4 Recovering and teaching an operation

Suppose the answer is the bit at $M_P(i)=v(P(u(i)))$ for unknown permutations $u,v$. Four payloads encoding the bits of desk indices reveal one selected address. Singleton payloads alone would require 15 fixed probes to distinguish all 16 possibilities. In general a minimum fixed panel is a set cover of unequal profile pairs by separating columns.

Use the identity $I$, the cycle $R=(0\,1\,\ldots\,15)$ and the swap $S=(0\,1)$. For 192 binary answers we learn three complete maps. With composition acting right to left,

$$
M_R M_I^{-1}=v R v^{-1},\qquad M_S M_I^{-1}=v S v^{-1}.
$$

The swap identifies the unordered pair $v(0),v(1)$. The directed cycle orders it and reveals the rest. Then $u=v^{-1}M_I$. Two complete views $P_0,P_1$ cannot identify arbitrary untied maps. Choose a nonidentity $h$ commuting with $P_1P_0^{-1}$, for instance that permutation when nontrivial. Replacing $(v,u)$ by $(vh,P_0^{-1}h^{-1}P_0u)$ preserves both views. This establishes a view count under the stated promise, leaving the optimal bit budget open.

In the trained setting $u=v=s$. Every permutation-only binary transcript is identical for direct and exclusion teachers with the same dictionary $s$, even adaptively, by induction on the common history. One additional targeted edit and a payload lighting only the direct answer suffice to separate the two promised families. Row-relabelled $10I$ and $-60I$ give behavioral representatives on those two domains. Alternatively one can deliberately teach the direct rule even from an exclusion teacher. That extension comes from a structural prior.

**A smaller student.** Let the rows of $H$ enumerate all four-sign vectors. Learn $W=UH^\top$ with 64 free scalars and rank at most four. For each $t$ check the score advantage of $s(t)$ over each rival at every vertex $0.8e_t+0.2e_i$ of the region $q_t\ge0.8$ in the probability simplex. Linearity extends the bound throughout. An advantage of at least three over each address differing by a single sign suffices. Softmax over the full sign cube factorizes, so correct mass is at least $(1+e^{-3})^{-4}>0.8$. The same induction as for direct reads applies even when different certified students sharing $s$ implement successive reads.

All 32 fresh starts taught one fixed recovered operation passed. Fitting the same designed answers end to end rarely passed in the separate varying-dictionary comparison. The extraction algorithm already solves the discrete task. This tests compilation and reuse under a known factorization. It leaves open how to find that factorization.

## 10.5 When the observer can teach

For fixed keys and arbitrary scalar values, equal attention outputs for every value vector imply identical probabilities by testing basis vectors. Log probability ratios give the equivalent condition $(q-q')\cdot(k_i-k_1)=0$ for every $i$. Similarly, with all one-hot queries visible, two score matrices give identical probabilities exactly when $W'=W+c\mathbf1^\top$. Row constants cancel. Thresholding the output can identify many more states.

Even equal functions on all inputs can diverge after one lesson. For $f(x)=a\max(0,bx)$, parameters $(1,1)$ and $(10,0.1)$ agree everywhere and induce the same hidden partition. One simultaneous gradient step on $f(1)^2/2$ with step size $0.01$ sends $(a,b)$ to $(a-0.01b,b-0.01a)$. Their predictions become $0.9801$ and $0$. To compare learners, include optimizer state, randomness and memory, and let lessons be actions in the transcript test. For deterministic learners, equality under every finite lesson sequence requires equal current readouts and equivalent successors after every allowed lesson. A distinguishing test after a lesson would separate the original pair by prefixing that lesson. Conversely these conditions suffice by induction.

A code $G$ supports a deterministic target exactly when that target is constant within its groups. With discrete outcomes its optimal accuracy is $\sum_g\max_y\Pr(G=g,Y=y)$ by choosing a majority per group. Under log loss the optimum is $H(Y\mid G)$, so a refinement $J$ saves $I(Y;J\mid G)$. Richer codes can still need more labels to interpret. One noiseless contradiction disproves sufficiency of a code alone. If a pair witnesses such a contradiction with probability $p$, then $m$ independent pairs miss every witness with probability $(1-p)^m$. Pairs formed from a shared batch need not be independent. A student receiving raw inputs as well can retain additional detail.

On handwritten digits, a shared-encoder neural teacher answered same-class comparisons. A smaller feedforward student and a kernel ridge student learned responses to reference images. Choosing previously unmatched references improved coverage. The kernel student's accuracy came within half a percentage point of the teacher's despite nearly seven percent disagreement. The neural student kept a low-label advantage after discarding the head and optimizer. The advantage shrank with more labels. This was relational class supervision with a known class count on one small dataset.

## 10.6 The transformer question

Can a learner discover **what may be exchanged, where, and under which future questions** without a provided task decomposition? Propose spans or internal cuts from opaque traffic. Estimate responses to legal substitutions. Freeze the boundary, encoder and predicted successes and failures before testing unfamiliar combinations. Separate passive observations, hard answers, distributions and internal access. For causal swaps recompute all affected keys and values under the original mask and positions.

Give competing students the same purchased transcript. Compare direct distillation, simple tables, inferred groups and shuffled memberships within matched bins. Globally renaming groups preserves the partition. Remove teaching aids, reset heads in a separate comparison and test tasks that preserve and split the proposed groups. An equally likely pair of worlds with identical legal transcripts and opposite hidden outcomes bounds forced prediction at one half. Granting the missing intervention supplies a direct test of whether discovery tracks what has become observable. The remaining practical question is whether that discovery improves a decision *before* paying to train the student.

**Proof sources.** [Attention bounds](proofs/10_models/Attention.md), [exchange and extraction details](proofs/10_models/Lookup.md) and [the original model study](proofs/10_models/Same_Abstraction.txt), especially pp. 7–13. The weight certificates combine numerical checks with analytic arguments. The transformer tests are proposals.

# 11. What survived in trained learners?

A learner can forget how to give an answer while retaining enough information for a different reader to recover it. A second possibility is that the learner retains something useful only after the next lesson.

The local synthetic pilots E0–E6b asked what makes a distinction useful. Pooling uncertain examples helped discover shared parity rules. Cache experiments showed why an often-used rule can cost too much to maintain when inputs change quickly. In the E2+ audit, linear probes of a ReLU network’s second hidden layer read Boolean features at 99.56% balanced accuracy, versus 82.90% for the best single units. Targeted edits changed answers selectively, but the audit reused 24 worlds and required thousands of queries. Mixing input coordinates could defeat extraction. In memory and control simulations, delay and stronger local histories could erase the advantage of sharing.

## 11.1 Three generations of external evidence

The first campaign used synthetic worlds with known hidden rules. Dynamics moved to images and decisions about spending labels. Self-study added continuing learners, including language and speech models. Its morning release extends the earlier decision packet and shares experiments with it. The harness developed Self-study independently of the proposed transformer transfer study. These releases do not count as independent replications of one another.

| Test | Main observation | Limit on the conclusion |
|---|---|---|
| Structured memory after a task returns | Keeping the earlier switch identities gave 24.54 percentage points more balanced accuracy than scrambling them. | The learner searched a specified family of rules. |
| Neural scores on hidden switch groups | With all familiar binary answers preserved, reassigning small score changes cut transfer from 72.90% to 60.89%. | The reader had 50 intervention calls and 48 labels per new task. |
| Quick, Draw! sketches | A frozen vision encoder with neighbor averaging reached 78.76% after 192 replies. The original representation reached 78.49% after 768. | Identifying the visiting teacher fell from 85.91% to 81.82%. Both learners used 1,024 unlabeled references and three visitor replies. |
| Street View House Numbers | Small convolutional networks learned faster in all 22 groups when practicing guesses near 80% confidence instead of the safest guesses. | The mean teaching advantage was 0.69 points. A simple delayed practice schedule tied the adaptive policy to two decimals. |
| AG News | Using two-layer BERT guesses on the same articles helped a trainable word-average reader by 1.98 points during teaching. | Reversing the direction gave 0.013 points across the same 16 pairs. |
| Spoken word recognition | After 12 replies, using guesses saved before feedback to weight memory gave 84.50% versus 67.81% for grading after study. | Both used fixed speech Transformer features. Final scores were 92.03% and 91.74%. |

The first two rows were among five prospectively specified tests across two cohorts of 32 matched worlds. Their adjusted paired intervals were [19.55, 29.24] and [10.01, 13.98] points. In the second test a separate reader inferred which switches belonged together. Reassigning responses preserved the distribution of scores but broke their association with the switch that caused them. The informative quantity was the **relation between a change and its effect**. This advantage depended on how queries were priced. At equal reply bits, 200 one-bit calls beat 50 four-bit calls per panel.

The sketch experiment used real drawings and simulated teachers. A forecast for allocating extra lessons beat a lottery by 0.33 points but beat confidence alone by just 0.058 points, with a paired interval spanning zero. The practical question is how much a proposed distinction adds to a decision someone could already make cheaply.

## 11.2 A controlled change of observer

For a fixed conclusion, human editors supplied three versions of the evidence. One supports the conclusion, one contradicts it and one leaves it open. BERT scored each independently. One grader counted a trio as solved only if all three individual choices were correct. Another knew the grouping and that every label occurred once. It tried all six assignments and required the correct sum of scores to win strictly.

With twelve layers and separate emphasis on each correct label against its rival, final trio success was **8.80% with independent answers and 60.35% with the joint constraint**. A class-specific offset can change every individual answer while adding exactly the same constant to all six assignment totals. This explains how the two tests can diverge. It leaves open which mechanism caused the observed gap.

A retrospective recount paired two learners per teaching set. At lesson four both failed the individual test on the same family, but only one passed jointly. By lesson eight the earlier joint winner solved 76 of 929 cases independently, versus 18 for its partner. Neither solved 838. The same 396 families recur across seven teaching sets. Requiring identical earlier answer triples in a narrower comparison left just three later successes versus zero. The larger result concerns matched failure. It cannot establish a reliable prediction for learners making identical choices.

The intervention test was sobering. Comparing true rewrite pairs during training averaged 4.87% independent success across lessons, versus 5.05% after exchanging partners within the same label transition and 5.46% for separate emphasis. The latter cost 0.54 points on ordinary questions relative to grouped cross-entropy. Recovering a relation with a privileged grader and teaching a learner to use it alone remain separate problems.

## 11.3 Source trail and open test

The campaign review *Which distinctions survive?* covers notes 183 and 245–254. Dynamics notes 233–235 cover sketches. The decision packet's Self-study note 12 covers street numbers. The morning release's notes 28, 68, 98 and 99 cover news, rewrites and speech. *What did the reader keep?* supplies the later recount of study 78. These are reported benchmarks and a retrospective analysis of saved grades.

The next test should hide the answer key and grouping, predict future independent success on fresh families, and compare against confidence, prior success and item difficulty. Then charge for the probes and remove the teacher before evaluating retention.

# 12. What the framework needs, and where it can break

The phrase “from distinctions alone” has a careful interpretation. Within a fixed vocabulary, much of what looks like additional ontology can be recovered as answers to questions about answers. An object is a maximal consistent assignment. A property is a predicate of assignments. A process can be distinguished by the preparations and continuations that separate it from another process. Yet a question on pairs of records already assumes a way of treating the records as two arguments. A rule for combining pieces of evidence already assumes which answers refer to the same question. These choices deserve the same care as the questions themselves.

## 12.1 Which commitments are independent?

| Commitment | What it supplies | What shows why it matters |
|---|---|---|
| Joint compatibility | Points, logical consequence, exterior rows | Parity and the full cube have identical pairwise support |
| A marked collection of protected answers | A geometry of possible changes after the inclusion rule is chosen | Adding a derived XOR changes a unique repair into a tie |
| Shared names for operations and a law for composing them | A test of future equivalence and a notion of procedure | Toggle and write can have the same passive law |
| An observer's access and timing | The identity and required size of a component | A payload can require one or sixteen bits depending on when its address is supplied |
| A representation class, error criterion and budget | A meaningful resource question | Row count, linear rank and rewrite cost can favor different designs |
| A preparation and a restriction on histories | A persistent order or a simulation that appears to erase | Free minimal edits permit paths both ways |
| A probability law or amplitudes, when used | Statistical forecasts or coherent interference | Identical support need not imply equal probabilities, and equal probabilities can hide different phases |

For a study of *static* emergence the first row and an observer boundary suffice. For a study of counterfactual edits we would add the second. For computation, we would require composable contexts, and state whether their names and order are given or reconstructed. T4 and B3 are precise examples of partial reconstruction. We would keep the other commitments conditional on the application.

## 12.2 Four extensions worth distinguishing

These examples articulate assumptions behind the preceding results. They are elementary deductions and proposed directions, separate from the archived formal result.

**Local consistency without global points.** Let three contexts expose $AB,BC,CA$. Each returns the two unequal bit pairs with equal probabilities. Marginals agree wherever contexts overlap. But $A\ne B$ and $B\ne C$ force $A=C$, contrary to the third comparison. There is no global Boolean object giving the three answers. One can keep a family of compatible local descriptions and ask when it admits a global assignment. This is a route toward contextuality. The toy table makes no assertion about a realizable quantum apparatus. In §6 the pure states already have additional amplitude structure.

**Identification across descriptions.** Suppose local vocabularies are aligned by specified bijections. Composing changes of coordinates around a loop can return a nonidentity transformation. Let $\sim_T$ be the equivalence generated by the transformations one wants to ignore, and $\sim_E$ agreement on the future tests to be preserved. A summary that is invariant under transport and sufficient for those tests exists exactly when $\sim_T\subseteq\sim_E$. Necessity follows by applying the summary to a transported pair. For sufficiency use the transport class itself, on which every required answer is constant. If the code must update autonomously, include all continuations among the tests and use the response classes as the invariant code.

For $T(a,b,c)=(1-b,1-c,1-a)$, three iterations complement all bits. No individual coordinate is invariant. There are two orbits, unanimous and mixed. The predicate “all equal” survives the ambiguity. If the observer can flip the first named bit before asking that question, $001$ and $100$ give different answers after the flip. They belong to the same mixed orbit. One named intervention defeats an otherwise adequate identification. For model transfer the practical issue is whether uncertainty about how to align hidden states changes any required continuation.

**Observation as interaction.** With a record bit $r$, the reversible coupling $(x,r)\mapsto(x,r\oplus q(x))$ records a binary question in a prepared zero without changing $x$. A uniformly random unobserved starting bit leaves the final record alone uninformative. A second implementation can write the same answer and then change $x$, giving the same first observation and a different second one. Probe design must specify the update as well as the answer. In a trained network, logging a hidden value, overwriting it and training on a probe's output define different experiments.

**Approximate substitution.** Suppose every replacement has transcript-law error at most $\varepsilon_i$ in total variation, uniformly over the contexts it will actually face, including contexts created by earlier replacements. For a fixed policy, insert replacements one at a time. Triangle inequality bounds total error by $\min(1,\sum_i\varepsilon_i)$. Take the supremum over the policy class if the bounds are uniform. A small error averaged over the original inputs need not control the next replacement. A later policy may select precisely the cases on which the earlier approximation fails. This is a reason to measure the error after composition.

## 12.3 A testable consequence of retaining more than one route

The next elementary corollary is included to connect the finite theory to an experiment. It is derived here from C1 and does not depend on new training results.

**Menu-size witness.** Fix a detailed start $x$, let $u=\pi x$, and let $v\ne u$ be a destination. Suppose there are $k$ distinct inclusion-minimal members of $\mathcal J_x(v)$. If the rule inferred from all two-option tests predicts that $v$ survives some menu where it actually fails, there is already a witnessing menu of size at most $k+1$.

*Proof.* Each minimal member is the label image of at least one route to $v$. Delete $v$ from each such image. The competitors that individually defeat $v$ are the intersection of the resulting sets. Actual defeat requires hitting every set. From a failing menu take one hit per set. None is an individual defeater, and the selected competitors still block every route. Add $v$ itself. This proves the bound. Conversely any observed minimal blocking set of size $b$ requires at least $b$ minimal images, since every indispensable competitor must uniquely hit some image. $\square$

The bound can be attained at a fixed start. Use $2k$ binary coordinates. Let the legal profiles be zero, the $k$ basis vectors $e_{2j-1}$ and the $k$ pair sums $e_{2j-1}+e_{2j}$ for $1\le j\le k$. Label zero by $U$, each singleton by a different $B_j$ and all pair sums by $V$. Each route to $V$ is blocked by precisely its own $B_j$ among the $B$ labels. For $k\ge2$ no single competitor suffices, and all $k$ are needed. This construction establishes sharpness at that start only. It makes no promise about the other representatives of $V$.

This suggests an inexpensive adversarial test of a proposed abstraction. Fit single-alternative and pair responses, then search for the smallest set of otherwise harmless alternatives whose union removes a predicted option. One reproducible witness rules out a whole class of single-order explanations. Its size lower-bounds the number of routes in any exact interval-image explanation. Failure to find a witness at a small budget leaves larger obstructions open. The test requires an operational definition of the set of possible outcomes. A single sampled outcome cannot certify absence.

## 12.4 Priorities for the next round

1. **Find out which part of A4 survives restricted control.** Real probes seldom give every elementary setting. Remove one command at a time and classify the first autonomous partitions not expressible as projections. The proof identifies where to look, since the shared sequence in step 2 may cease to exist.
2. **Test whether the abstraction predicts learning.** Discover candidate features and an observer using only early access. Before new feedback, predict which of two matched lessons will help a cloned learner. Give the baseline equal access to confidence, margins, trajectory history and short rollouts. Score later independent answers after the privileged reader is removed. A good retrospective decoder that repeatedly fails this decision test is poor evidence for a teaching method.
3. **Price blind discovery separately from transfer.** Hide the task decomposition, share the purchased transcripts with competing students and include an equally expressive direct lookup baseline. First require a held-out intervention that separates two observationally identical teachers. Then test whether the discovered translator works across new tasks and seeds. A result entirely explained by a supplied address, grouping or executable teacher does not establish blind discovery.
4. **Push the exact mathematical boundary.** Audit the projection inequality and the dimension-uniform rigidity arguments in §4, or attack the shortest missing step in generalizing C5 beyond binary replacements. Search for small counterexamples before extending a formal development. For the preparation law, characterize when the supremum is achieved at finite size.
5. **Make probability and disturbance explicit.** Compare equality of supports, equality of probability kernels and equivalence under sequential probes. Determine when an exact binary substitution for supports lifts to a probability-preserving substitution. Two detailed starts with the same allowed outcomes but different branch probabilities already refute the unrestricted implication.

## 12.5 Independent referee brief

Please begin with your own explanation of what the program studies. Pick the claim whose failure would most change that explanation. State the claim with all quantifiers, look for a small counterexample, and identify the specific inference that survives or fails. Separate an established theorem, a direct application, a possible new result and an analogy. State which chapters you actually checked.

Then choose one thread we did not propose. Develop it far enough to give a proof, a counterexample or an experiment with different predicted outcomes. A useful report can conclude that an entire part of the framework is redundant. For the Lean result, compare the paper's definitions with the formal declaration before relying on a successful build. For the empirical part, identify extra information the observer received and a cheaper explanation that could account for the finding.

The most important check is what happens **after another operation is permitted**. If nothing changes, we have evidence for an abstraction robust to that operation. If two formerly identical cases separate, the separating experiment tells us exactly which promise the abstraction failed to keep.

# Mathematical neighbors and source guide

These references locate definitions and comparisons. They do not establish priority for any project result. The material is grouped so that one can audit the hypotheses before deciding whether two theorems coincide.

**Computation and learning, §§1–3.** The response table is close to the history-by-test view in Singh, James and Rudary on predictive state representations. The deterministic terminal-sign model uses a particular family of tests. The spectral and influence methods overlap O’Donnell on analysis of Boolean functions. Compare the width and propagation results with Gwynne and Kullmann on SAT translations. The auxiliary memory in a single transition and the persistent code of a dynamic data structure have different quantifiers. See also [the original comparison notes](proofs/02_response/response/references.md).

**Energy and reconstruction, §4.** The planar target is Ben Av et al., Conjecture 3.3, p. 12. The adjacent minimizer problem in Conjecture 3.4 is separate. Compare the low-multiplicity statement directly with Glazyrin and Park. The [formalization guide](proofs/04_math/README.md) translates the normalization and lists the analytic extensions. The original campaign's Typst paper and the technical notes contain the detailed literature trail for the geometric and graph results.

**Blocks and interventions, §§5–7.** Completion rows are residual functions or rows of a one-way communication matrix when the task is total. The partial-domain interpretation must specify what happens to an impossible row. Compare Gottlob on minimal constraint networks and Bertacco and Damiani on disjoint-support decomposition. The numbered references in §7 are as follows.

1. A. Herzig, Belief Change Operations, discussion of Winslett’s possible models approach.
2. A. Schrijver, Combinatorial Optimization, Part VIII, Theorem 77.1 on blockers.
3. P. Gopalan, P. Kolaitis, E. Maneva and C. Papadimitriou, The Connectivity of Boolean Satisfiability, majority closure and bijunctive relations.
4. D. D’Souza, Algebraic Approach to Automata Theory, syntactic congruence and transition monoids.
5. A. Amarilli, S. Labbe and C. Paperman, Out-Of-Order Membership in Regular Languages, a neighboring computational model.

**Reconstruction and simulation, §§8–9.** Compare the no-between example with binary separating codes, C4 with choice and expansion, and C5 with local confluence and termination. B2 gives a rooted configuration family in the spirit of event structures. B4–B7 impose a particular bounded-horizon permutation model. Compare Bennett on logical reversibility and independent row uncertainty.

**Interacting systems, §§10–12.** Compare Beckers and Halpern on abstraction in causal models, Geiger et al. on causal abstractions of neural networks and the follow-up on interchange interventions. For context-dependent compatibility and alignment see Abramsky and Brandenburger on contextuality and the geometry of synchronization. A correspondence between our operations and any of these formalisms must specify which preparations, compositions, measurements and equality criteria it preserves.

**Scope of this edition.** The project sources are the original *Distinctions and Computation* framework and second response study, the campaign and subsequent mathematical development, the emergence and hierarchy studies, *The Same Intervention*, the earlier *What can a distinction do?* manuscript, *What survives change?*, the attention and abstraction studies, and the campaign, Dynamics and Self-study reports identified in §11. This edition incorporates the later follow-ups into the main argument. The [proof guide](PROOF_INDEX.md) locates the supporting arguments. Experimental reports have been condensed for review.
