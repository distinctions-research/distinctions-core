# What can a distinction force?

*Distinctions research note · 18 December 2026*

A useful test of a proposed foundation is to try to build two worlds with identical primitive facts. If the worlds give different answers to a question, those facts leave the answer open. If every compatible world gives the same answer, the answer has been recovered. The interesting cases tell us precisely which relationships do the work.

This note gives two constructions. The first retains pairwise distances and tests whether they predict the cost of identification. The second forgets the coordinates of quantum measurements and measures how much geometry can be recovered by counting. The arguments are for review. No novelty or mechanized theorem-proving claim is intended.

Open **Distinctions_Lab.html** in a browser to explore the examples offline. Run `python3 -B verify.py` in the extracted folder for exact checks using only the Python 3.10+ standard library. The HTML uses precomputed witnesses and floating-point display. The checker uses integers and rational arithmetic. The general proofs are below.

## 1. Geometry, edits and a learning law

A finite list of marked binary distinctions gives possible answer profiles $X\subseteq\{0,1\}^m$. The legal joint answers encode consistency. Identical rows have already been identified. Marking matters because a question that can be asked in one step has a different role from a Boolean formula built out of many such questions.

Give each column a positive weight $w_i$, with weights summing to one. Equal weights amount to counting columns. Other weights might model a curriculum. Possibility alone cannot tell us how often a question is asked. Even the uniform convention depends on which questions we count separately.

For two objects $x,z$, put

$$
D(x,z)=\sum_i w_i[x_i\ne z_i],\qquad v(x)_i=\sqrt{w_i}\,x_i.
$$

**The same number has several meanings.** It is the weight of the distinctions that separate $x$ and $z$. It is also the squared Euclidean distance $\|v(x)-v(z)\|^2$, since squaring a bit difference gives its disagreement indicator. This gives an explicit embedding of these profiles. It leaves general Euclidean space, continuity and the physical significance of the weights as further questions.

For any third profile $y$, checking a single bit gives

$$
D(x,y)+D(y,z)-D(x,z)=2\sum_{i:x_i=z_i\ne y_i}w_i.
$$

Equality in the triangle inequality for $D$ therefore means $y$ respects every agreement of $x$ and $z$. Equivalently $\Delta_x(y)\subseteq\Delta_x(z)$, where $\Delta_x(y)$ is the set of answers that change. This is the interval relation in the framework. The positive weights can change while this relation stays fixed. Here the equality uses $D$, not its square root. These intervals are generally different from ordinary straight-line segments.

For any goal set, compare each pair of candidates using the preceding inclusion and keep those with no strictly smaller change set. This recovers every minimal-edit choice, including ties, from $D$. Conversely, when $y\ne z$, $z$ loses in the goal menu $\{y,z\}$ exactly when $y$ lies in that interval. The menus recover the intervals. A physical ability to carry out any of those edits still needs an operational assumption.

**Learning experiment.** A fixed unknown $x$ is taught by independently sampling a named question with weights $w$ and giving the correct answer. The learner keeps exactly the consistent candidates. A particular rival $z$ survives $k$ lessons with probability $(1-D(x,z))^k$. Hence

$$
\mathbb E[\text{remaining rivals at }k\mid x]=\sum_{z\ne x}(1-D(x,z))^k.
$$

The proof uses independence across lessons and linearity of expectation across rivals. Rival survival events may be strongly dependent. In particular, the last formula does not give the chance of having finished.

### A link back to models trained with gradients

Give profiles a distribution $\mu$ and form the signed response matrix $R_{xi}=\sqrt{\mu_x w_i}(-1)^{x_i}$. Its Gram matrix is

$$
K_{xz}=(RR^\top)_{xz}=\sqrt{\mu_x\mu_z}(1-2D(x,z)).
$$

This follows by separating the agreeing and disagreeing columns. In a fixed-feature linear model $f=R\theta$ with gradient flow on $\tfrac12\|f-y\|^2$, the residual satisfies $\dot e=-Ke$. Each orthonormal eigenmode with eigenvalue $\lambda$ retains a fraction $e^{-\lambda t}$ of its initial amplitude. Equal $D$, equal $\mu$ and equal initial predictions thus give the **entire same prediction trajectory** for every fixed target in this training model.

The squared singular values of $R$ sum to one. Their tail after the first $d$ terms is the optimal rank-$d$ squared approximation error by singular value truncation. If we also choose to interpret $R$ as a bipartite pure state's amplitude matrix, the same numbers are the squared Schmidt coefficients. Indeed the singular vector expansion already is that Schmidt decomposition. This is an exact translation given the encoding. It supplies no argument that a trained model physically evolves as a quantum state. A changing neural representation need not follow the fixed-feature equation either.

## 2. A counterexample for computation and for learning

One question costs one unit. The algorithm can choose the next one after hearing the previous answers. It must identify the unknown row with certainty in the worst case. Only the six listed questions are available at unit cost.

| Object | System A | System B |
|---|---|---|
| A | 000000 | 000000 |
| B | 000001 | 000001 |
| C | 000010 | 000010 |
| D | 000011 | 000011 |
| E | 111100 | 111100 |
| F | 110000 | 001100 |
| G | 101000 | 010100 |
| H | 100100 | 011000 |

The last three rows have two ones each and overlap in one position pairwise. Each has overlap two with E and zero with A through D. This proves equality of the entire raw row Gram matrices and hence all uniform distances. Every minimal-edit choice and every learning prediction of Section 1 agrees.

**Optimal depths are three and four.** In A, ask question 1. For zero, ask 5 and 6. For one, ask 2 and 3. Eight leaves need at least three levels. In B, every first question leaves at least five rows in some branch, too many for a further two binary questions. Ask 2 and 3 first. Answers 00 require 5 and 6, answers 11 require question 1, and the other two pairs already identify a row.

**A difference appears even in passive learning.** Suppose row A is the truth. Questions 5 and 6 are necessary to remove C and B. They leave E, F, G and H. Only system A has one question that eliminates all four together. Of the $6^3$ equally likely three-lesson sequences, six identify row A in the first system and none do in the second. The chance of being done is $1/36$ versus zero despite identical expected remaining rival counts at every time.

### The gap can scale from logarithmic to linear

Take $r\ge5$ and $N=2^r$ core objects, each with its own $r$-bit address. Set $k=N/2$. For each address position, let $S$ be the $k$ addresses with a one there. Build $(k-1)^2$ columns for this group in each of two systems.

* In the easy system use $S$ once, then $k-2$ copies of each singleton in $S$.
* In the hard system use each pair from $S$ once, then $(k-1)(k-2)/2$ empty columns.

Both totals are $(k-1)^2$. A core row in $S$ occurs $k-1$ times, and two distinct members occur together once, in each system. Other rows are zero in that group. All row inner products agree.

**Removing duplicated and empty questions.** Set $t=2^{\lceil\log_2(3r)\rceil}$ and add $t$ marker objects labeled by $h=\log_2 t$ bits. Choose a different subset of markers up to complementation for each of the $L=r(k-1)^2$ column positions, excluding sizes $0,1,t-1,t$. There are $2^{t-1}-1-t\ge L$ available. For example, $t\ge3r$ and $t<6r$ give a lower bound $2^{3r-1}-1-6r$ exceeding $r2^{2r-2}$ for $r\ge5$. For the first $h$ positions use the sets specifying individual bits of the marker label.

Replace each position by two questions. On the core they agree with that position. On markers the first uses the chosen subset and the second its complement. Use the same marker patterns in both systems. No question is constant, and all are different even up to complementation since the all-zero core address answers zero everywhere. The core Gram entries double. Marker rows are identical across systems. Every marker has one common one with a core row for every original position in which that core row had a one. This proves equality of the full Gram matrices.

**Depth proof.** In the easy system ask both copies of the first address test. Equal answers identify a core row's first bit. The other $r-1$ address tests finish. Unequal answers indicate a marker. Its remaining $h-1$ bits cost at most $r-1$ further questions. More than $2^r$ objects require at least $r+1$ questions, so this is optimal. In the hard system follow the all-zero address. Each question excludes at most two core candidates. Eliminating $N-1$ other core candidates requires at least $N/2$ questions, even adaptively.

| Address bits | Total objects | Listed questions per system | Easy optimum | Hard lower bound |
|---|---:|---:|---:|---:|
| 5 | 48 | 2,250 | 6 | 16 |
| 10 | 1,056 | 5,222,420 | 11 | 512 |

The checker constructs the first row. The second follows algebraically. The number of listed questions grows as $O(N^2\log N)$. This is a decision-tree query bound. An oracle allowing arbitrary new Boolean cuts for one unit would give both systems the optimal depth $\lceil\log_2(N+t)\rceil$. No conclusion about P versus NP is implied.

### What information repairs the prediction?

Fix $x$. Let $C$ be the random set of rivals that agree with $x$ on a single sampled question, and let $a(S)=\Pr(S\subseteq C)$. Then $a(\{z\})=1-D(x,z)$. For two rivals $z,u$,

$$a(\{z,u\})=1-\tfrac12\big(D(x,z)+D(x,u)+D(z,u)\big).$$

Every binary question splitting a triple separates exactly two of its three pairs. Thus even the second moment of the surviving count agrees in these examples. With three rivals simultaneously, a new degree of freedom appears. For target A and rivals F, G, H the one-draw probabilities of all three surviving are $2/6$ and $3/6$.

For arbitrary $k\ge1$, inclusion-exclusion gives

$$
\Pr(\text{identified by }k)=\sum_{S\subseteq X\setminus\{x\}}(-1)^{|S|}a(S)^k.
$$

The full family also recovers $\Pr(C=T)=\sum_{S\supseteq T}(-1)^{|S|-|T|}a(S)$. This is inclusion-exclusion on the rivals outside $T$. Each positive-mass $T$ gives a cut with the $x$ side equal to $T\cup\{x\}$. Under full support this recovers every available cut up to orientation and duplicate labels. Consequently, it recovers optimal unit-cost decision depth by taking the best worst-branch split recursively. The exact repair has potentially exponential size.

**A concrete experiment for the harness.** Hold target labels, pairwise distances and object frequencies fixed in pairs constructed as above. Compare a fixed-feature learner with an active question selector, then a representation-learning model. Start all fixed-feature predictions at zero. Use independent lessons for the elimination learner and full-batch squared loss for the linear control. Measure expected survivors, probability of exact identification and query count separately. Test whether sampled four-object agreement improves a prediction made from pairwise geometry alone. Only the stated controls have the exact guarantees.

## 3. Can a probability emerge from counting?

Start with a list of triples such as $\{a,b,c\}$. Each triple is one experiment with exactly three exclusive and exhaustive outcomes. Repeated labels mean the same outcome across experiments. Designate one label $s$ as certain and another $q$ as the target.

Here is a discrete rule. Pick a positive integer $M$. Give each label $i$ a nonnegative integer tally $n_i$. Require $n_s=M$ and

$$n_a+n_b+n_c=M\quad\text{for every listed triple}.$$

The tally of a repeated label must be the same in all its triples. These are ideal accounting constraints. They need not hold exactly for counts from independent physical samples. We have assumed the ability to count, add disjoint alternatives, identify labels across settings, and calibrate a preparation. None of that follows from a single unstructured bit.

### A finite result you can check by hand

For the 30 triples in `data/table-030.json`, $s=0$ and $q=1$. **The possible target counts for every positive integer $M$ are exactly**

$$
\left\lceil M/4\right\rceil\le n_1\le \left\lfloor 3M/4\right\rfloor.
$$

At one mark there is no solution. At two marks there is a solution, and the target is forced to one. At three marks the target can be one or two. This last case is why the forced half at two marks does not by itself establish the Born rule.

**Necessity.** Number the 30 triples from 0 in file order. Add triples $0,1,4,7,8,9,12,15,16,18,20,24$, counting triple 0 three times in total. Subtract triples $2,5,11,23,26,27,29$. Cancel equal counts, use $n_0=M$ and $n_3=0$ from the first triple. What remains is

$$
4n_1 + \sum_{i\in\{11,13,25,33,35,38,39,41,44\}}n_i=3M.
$$

This proves the upper bound. For the complementary label 2, add triples $0,1,3,6,8,10,13,14,17,21,27,28$, again with triple 0 counted three times. Subtract $2,5,11,19,20,22,25$. The same calculation gives $4n_2\le3M$. Triple 8 gives $n_1+n_2=M$.

**Sufficiency.** The data supply full solutions for $(M,n_1)=(2,1),(3,1),(3,2),(4,1),(4,3)$. For the last two multiply the endpoint assignments by four. Summing two copies of the first gives $(4,2)$. Any two solutions can be added label by label.

Write $M=4a+b$ with $b$ in $\{2,3,4,5\}$ for $M\ge2$. For $b=5$, adding the two- and three-mark solutions gives both 2 and 3. Each extra four-mark solution can add 1, 2 or 3. Sums of integer intervals have no gaps, and the lower and upper endpoints increase by exactly 1 and 3 respectively. This proves sufficiency.

A two-mark solution cannot be decomposed into two one-mark solutions, since even one such solution would contradict the bound. The rule for shared **totals** is consistent while the stronger rule for shared **individual winners** fails. This is a preparation-dependent obstruction to assigning all results in advance independently of which other outcomes are tested.

### From exact tallies to a continuum

For any finite list of such measurements, divide all counts by $M$ and let the resolution vary. The closure of these normalized tables is precisely the set of real vectors $p\ge0$ satisfying $p_s=1$ and each triple sum equal to one. Indeed all normalized tallies are rational solutions and each rational solution can be cleared of denominators. The bounded feasible region is cut out by rational equations and inequalities, so its vertices are rational by linear elimination. Approximating the coefficients of convex combinations of vertices by rational coefficients gives density. This argument also covers the empty feasible region.

Here are the exact ranges of $p_q$ in five specially selected finite examples. They are separate collections. More triples alone do not guarantee greater accuracy.

| Triples | Labels | Minimum | Maximum | Example budget with target half |
|---:|---:|---:|---:|---:|
| 30 | 45 | 1/4 | 3/4 | 2 |
| 84 | 121 | 3/8 | 5/8 | 2 |
| 205 | 286 | 12/31 | 19/31 | 2 |
| 413 | 563 | 85/201 | 116/201 | 4 |
| 469 | 619 | 137/306 | 169/306 | 12 |

The last column lists feasible budgets. Only the two-mark budgets here are claimed minimal. At 469 triples the interval is approximately 44.77% to 55.23%. Every real point in each interval is feasible under these finite rules by mixing the two endpoint witnesses. A general feasible vector need not extend to a quantum state on additional measurements.

**How to verify the bounds.** Eliminate $p_s=1$. Each triple now has right side zero if it contained $s$, one otherwise. The file contains signed rational multipliers for these equations. Their weighted sum has coefficient at least one on the target, nonnegative coefficients on all other unknowns, and right side $U$. Thus $p_q\le U$. Bounding a complementary outcome the same way proves the lower bound, because these two outcomes occur in a triple whose third outcome is forced to zero. Separate rational assignments attain both bounds. No coordinates are needed for any part of this calculation.

**Sensitivity.** With a single shared nonnegative $p$ and exact calibration, suppose the sum of each triple can miss one by at most $\eta$. The same upper certificate now gives $p_q\le U+\eta\sum_j|w_j|$, where $w$ here denotes its signed multipliers. For 30 triples that multiplier norm is 5.25. For 469 it is about 51.22. The complementary lower bound can additionally lose $2\eta$ in the two linking triples. These are worst-case guarantees for these proofs. They do not estimate statistical sampling error. Seeking small multiplier norms alongside tight bounds would give a practical research problem.

## 4. Where the quantum structure enters

To design the triples I used integer directions in three real dimensions, identified opposite directions and took orthogonal triples. They are also valid projective measurements in a three-dimensional complex Hilbert space. The certain direction is $s=(0,0,1)$ and the target is $q=(1,0,1)/\sqrt2$. The quantum prediction for the pure preparation $s$ is the squared overlap, $|\langle s,q\rangle|^2=1/2$.

The search started with nonzero integer triples in coordinate boxes of radii 2, 5, 8, 10 and 12, reduced them to primitive directions up to sign, and completed perpendicular pairs by cross product. Linear programming found upper bounds on the target. I kept triples with nonzero proof coefficients, their reflections across the first coordinate, and two linking triples. I then recovered exact rational multipliers and attainable endpoints. The files `data/vectors-*.json` independently verify one realization, with row indices matching the anonymous labels. The coordinates shaped which relationships were available. Erasing them before checking leaves the relationships intact.

### Why arbitrarily close and exactly equal differ

Take the full collection of orthonormal bases in finite-dimensional real or complex Hilbert space of dimension at least three. Gleason's theorem states that a nonnegative weight, shared across bases and summing to one on each basis, has the form $p(v)=\langle v,\rho v\rangle$ for a positive unit-trace operator. If $p(s)=1$, positivity and trace one force all weight onto $s$. Thus $p(v)=|\langle v,s\rangle|^2$. In dimension two the projective bases alone give complementary pairs with considerable freedom.

**Counting consequence.** Fix any two unit rays $s,q$ in that setting. Given any $\epsilon>0$, there is a finite family of bases such that every admissible integer tally, at any feasible resolution, satisfies

$$\left|n_q/M-|\langle q,s\rangle|^2\right|<\epsilon.$$

At least one budget works for every finite family. To see this, the Born assignment supplies a real solution, and the finite rational-polytope argument gives a rational one. For the accuracy claim suppose every finite family permitted a violation. The space of all assignments of numbers in $[0,1]$ to the rays is compact in the product topology. Each basis equation, the calibration and the condition of missing by at least $\epsilon$ are closed. Finite satisfiability would imply a simultaneous violation on all bases, contrary to Gleason. This is a tally formulation of the finite approximation argument studied by Hrushovski and Pitowsky.

**A finite limitation.** If the squared overlap is strictly between zero and one, no finite list of genuine projective bases with only the stated real weight rules forces it exactly. Adjust phases and choose $u\perp s$ so $q=\alpha s+\beta u$ with $\alpha,\beta>0$. Put

$$
p_\delta(v)=|\langle v,s\rangle|^2+
2\delta\,\mathrm{Re}\!\left(\langle v,s\rangle\overline{\langle v,u\rangle}\right).
$$

The cross term sums to zero in every orthonormal basis. It vanishes at $s$ and at every ray with initial probability zero. A finite list of strictly positive entries tolerates a sufficiently small perturbation of either sign. Every listed probability is also at most one by normalization. But $p_\delta(q)=\alpha^2+2\delta\alpha\beta$ varies. On the full space, the normalized direction proportional to $u-\delta s$ has negative weight for nonzero $\delta$, which exposes the perturbation. The distinction between fixed integer budgets and unrestricted real weights is essential.

### Recovering a real number by yes-or-no distinctions

The counting consequence has a useful converse. Staying within the same full family of bases, ask for each rational $a/b$ with $b>0$ the following yes-or-no question.

> Does some finite family containing $s$ and $q$ force $b n_q>aM$ for **every** consistent positive-budget tally?

The answer is yes exactly when $|\langle q,s\rangle|^2>a/b$.

**Proof.** If the squared overlap exceeds the threshold, use the finite approximation result with an error smaller than the gap. Conversely, suppose it is at or below the threshold. In every finite family the Born assignment satisfies the additional inequality $b p_q\le a$. The coefficients of this extra constraint are rational. The nonempty finite polytope therefore has a rational solution even in the equality case. Clear denominators to obtain a tally contradicting the proposed strict inequality. This proves both directions.

Thus the answers form the lower rational cut of the squared overlap. This is a precise sense in which a real number emerges from a family of binary distinctions about allowed counts. All geometry beyond the incidence list is absent from an individual tally check. The theorem guaranteeing reconstruction assumes that the available incidence structure really is the full family of projective bases. Verifying a finite certificate is different from knowing which experiments exist, and a negative answer need not be decidable by searching a bounded number of finite families.

There is a final geometric return trip. For a unit direction $s$, let $P_s$ be the rank-one orthogonal projection onto it. Then $\|P_s-P_q\|_F^2=2(1-|\langle q,s\rangle|^2)$ by expanding the trace. The rational questions therefore determine a Euclidean distance between projections. This geometry of rays has a different construction from the geometry of binary profiles in Section 1.

### Implications for emergence

In the classical model, the whole object can be realized by one coherent row of answers. In the measurement example, coherence can live in a family of distributions on overlapping experiments. The label shared between two experiments is the glue. Observable identity at a chosen interface means that all allowed interactions have the same response laws. For a sequential observer this includes joint histories and the effects of intervening, so matching single-step marginals is insufficient.

This explains both the attraction and the limit of a single primitive. Distinctions provide a common vocabulary. The consistency, counting, composition and access rules specify which worlds are possible. Finding the weakest rules that force a law, or a pair of worlds that disagree when one rule is removed, is a concrete research program.

## References and scope

* Hrushovski and Pitowsky, Generalizations of Kochen and Specker's Theorem and the Effectiveness of Gleason's Theorem, especially the finite approximation argument on pp. 3–4.
* Rieder and Svozil, Probability distributions and Gleason's Theorem, for frame functions and examples.
* Chiribella, D'Ariano and Perinotti, Informational derivation of Quantum Theory, for a much broader reconstruction with additional operational postulates.

This packet establishes a finite embedding, specific learning laws, a query separation and checkable finite constraints on weights. It does not derive the available bases of nature, complex amplitudes, tensor composition, time evolution, general computational complexity or arbitrary neural training dynamics from a lone distinction.
