# One missing command

*Working note on the second independent review of Distinctions · 18 December 2026*

## The short version

Removing the ability to reopen a switch gives a device permission to forget things once that switch closes. This expands the set of valid abstractions. At the same time, an experimenter loses the ability to distinguish some procedures. A third quantity, the hidden space needed to simulate the device reversibly, can stay exactly the same.

The reviewer supplied the two-switch counterexample and the finite-integer test for optimal preparation. Below are extensions of those arguments, a correction to the rounding step, and an interpretation of the BERT comparison. They are written deductions for review. There is no new formal certification or claim of priority.

## 1. All the abstractions after one missing write

A deterministic summary $q$ is **autonomous** if the old summary and the command determine the new summary. Count partitions of states, ignoring the names of their labels. This is a requirement on updating information, separate from whether a particular observer wants to read that information.

Take $d$ freely writable bits, then remove only the command that sets the first bit to zero. Call that bit the flag. Let $p=d-1$ be the number of remaining bits, called the payload. The flag can go from zero to one and stay there.

**Claim.** There are exactly $2^p+3^p$ autonomous partitions.

**Proof.** Within either flag value, the label must be a projection onto some subset of payload coordinates, up to renaming. Indeed, suppose a merged pair differs in coordinate $j$. Write all other coordinates to arbitrary common values while leaving $j$ untouched. Every pair differing only in $j$ is therefore merged. Repeat for every coordinate on which some merged pair differs. The remaining coordinates give precisely the partition.

If any label occurs on both sides of the flag, begin with two states sharing it and overwrite the entire payload to any common value $z$. Autonomy implies $q(0,z)=q(1,z)$ for every $z$. The flag is ignored everywhere. The common payload projection gives $2^p$ choices.

Otherwise the labels on the two sides are disjoint, so the flag is recoverable. Write $S_0,S_1$ for the sets of payload bits retained on each side. Closing the flag leaves the payload alone. A difference forgotten before closure cannot become visible again, so $S_1\subseteq S_0$. This condition also suffices. The flag update discards the coordinates in $S_0\setminus S_1$, while each payload write has an obvious update. Each payload bit is therefore retained forever, retained until closure, or always ignored. This gives $3^p$ choices. The cases are disjoint. $\square$

| Total bits | All writes | One missing write | Additional partitions |
|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 |
| 2 | 4 | 5 | 1 |
| 3 | 8 | 13 | 5 |
| 4 | 16 | 35 | 19 |
| 5 | 32 | 97 | 65 |
| 10 | 1,024 | 20,195 | 19,171 |

The one-missing-write counts through five bits were checked by finite enumeration. The two-bit case is the reviewer's partition $\{00\},\{01\},\{10,11\}$.

**Multiple flags.** With $k$ one-way flags and $p$ fully writable bits, let $a$ index flag configurations. The same reset argument says two payload rows $q(a,\cdot)$ and $q(b,\cdot)$ are either identical pointwise or use disjoint labels. Equality of rows must itself be preserved by every permitted flag update. On the resulting classes assign a subset of payload coordinates that can only shrink along allowed transitions. Conversely any such assignment works, using the class and the selected coordinates as the label. This statement assumes independent writes on a free cube. Coupled constraints can prevent the common reset argument.

## 2. Three quantities that full control happened to align

For $n$ fixed operation slots separated by arbitrary inserted operations, let $P_n$ count distinct behaviors for all insertions, observing the entire resulting transformation. Identity and any composition of available commands are legal in a slot or gap. Independent coordinates can be controlled separately. Their counts multiply because every choice of coordinate operations can be assembled into one transformation, and a separating probe on one coordinate suffices to distinguish two lists.

A two-way bit records whether any fixed slot writes it and, if so, which slot writes last and which value it writes. This gives $2n+1$ cases. A one-way bit only records whether some fixed slot sets it to one. All writes of one commute with one another and with doing nothing. This gives two cases. Consequently

$$
P_n=2^k(2n+1)^p.
$$

At nesting level $j$, the earlier open-procedure construction has $n=2^j$ slots. The limit of $P_{2n}/P_n$ is $2^p$. Thus the equality between the limiting multiplier and the number of autonomous partitions in the earlier full-control theorem **depends on the command alphabet**.

For reversible simulation, suppose at least one bit is still writable both ways. Every command has at most two preimages per destination, and every destination has a command with two preimages, by setting that fully writable bit to its destination value. The B4 count operator therefore doubles a uniform vector exactly. The minimal hidden state count for one prepared start per visible state is $W(H)=2^{d+H}$. The best worst-class starting fraction is $2^{-H}$ and is attained by that construction. These quantities are unchanged by losing one direction of a different switch.

| Two-bit device | Both writable | One flag and one writable bit |
|---|---:|---:|
| Autonomous partitions | 4 | 5 |
| Distinct procedures at 1, 2, 4 slots | 9, 25, 81 | 6, 10, 18 |
| Limiting multiplier per nesting level | 4 | 2 |
| Least reversible state count after allowing up to 8 commands | 1,024 | 1,024 |

More admissible abstractions means more ways to discard information safely under the remaining commands. It says nothing by itself about the number of tasks a device can perform.

## 3. When the best preparation fraction is achievable

A visible machine has finite states $Q$ and deterministic commands $f_a$. The simulator has a fixed readout and one permutation of its hidden states per command. A good start works for every word through horizon $H$. Optimize the smallest good fraction across visible classes. The B4 and B7 results use

$$
(Ts)_r=\max\left(s_r,\max_a\sum_{q:f_a(q)=r}s_q\right),
\qquad \rho=\lim_{h\to\infty}\left(\sum_r(T^h\mathbf1)_r\right)^{1/h}.
$$

The supremum at fixed $H\ge1$ is $\rho^{-H}$. For any chosen positive integer vector $s$ of designated good starts, B4's nested injection construction realizes capacities $T^Hs$, and any such simulator needs at least those capacities in every class.

**Reviewer criterion, with rounding clarified.** Finite attainment is equivalent to $T^Hs\le\rho^H s$ for some positive integer $s$. Indeed actual good counts in an attaining simulator meet this bound. Conversely the nested construction with these counts reaches at least the supremum and therefore attains it. There is no need to identify a floor with a possibly nonintegral real number.

**A one-step criterion.** Equivalently, both of the following must hold.

1. $\rho^H$ is rational.
2. A positive real vector $w$ satisfies $Tw\le\rho w$.

For necessity, a minimum of finitely many fractions of integer counts is rational. Given the reviewer's $s$, put $w=\sum_{i=0}^{H-1}\rho^{-i}T^i s$. The maximum-of-sums operator is subadditive and positively homogeneous, so $Tw\le\rho(w-s)+\rho^{1-H}T^Hs\le\rho w$.

Conversely $T^Hw\le\rho^H w$. Scale $w$ to make every component at least one. Each coordinate of $T^H$ is a maximum of finitely many linear forms with nonnegative integer coefficients, by induction. For rational $\rho^H$ the inequalities and the bounds $w_i\ge1$ define a nonempty rational polyhedron. It has a rational point, for example by elimination and back-substitution. Clear denominators and use the integer criterion.

**Three examples.**

- The constrained pair $00,01,10$ of B5 has $\rho=(3+\sqrt5)/2$. Every positive integer power is irrational because conjugating $\sqrt5$ to $-\sqrt5$ gives a different power. No finite machine achieves the supremum. The two-dimensional recurrence for symmetric initial counts need not be applied to arbitrary asymmetric counts.
- Let two commands both send B and C to A. Let the first send A to B and the other send A to C. Then $T\mathbf1=(2,1,1)$ and $T^2\mathbf1=(2,2,2)$. Homogeneity gives $\rho=\sqrt2$. Uniform initial counts attain the supremum at every even horizon. No odd horizon works.
- Rationality alone is insufficient. Let two commands send states 0 and 1 both to 0 or both to 1, respectively, while sending state 2 to 0 in either case. Then $T(a,b,c)=(a+b+c,a+b,c)$. Starting with all ones, the sum of the first two entries doubles and adds one per step, so $\rho=2$. Yet $Tw\le 2w$ would require $a\ge b+c$ and $b\ge a$ with $c>0$. No horizon works.

### A sharper conclusion for the original forced-setting systems

Suppose all commands are idempotent and the directed graph of possible moves is strongly connected. This includes the full elementary-setting systems of T3, since a satisfied setting does nothing and any destination is reachable by setting its literals.

**Finite attainment at any positive horizon is equivalent to an integer growth factor $\rho$. In that case every horizon works.**

Here is an argument. Normalize $T$ by the sum of its output coordinates on the probability simplex. Since $Tv\ge v$, this gives a continuous self-map. By the Brouwer fixed-point theorem there is a nonzero nonnegative eigenvector $Tv=\lambda v$. Positivity propagates along every command edge, hence $v>0$. Comparing the all-ones vector with constant multiples of $v$ and iterating gives $\lambda=\rho$.

For each row choose one maximizing term. This yields an integer matrix $A$ with $Av=\rho v$. Every selected row contains the diagonal. A nonempty preimage of an idempotent command at $r$ contains $r$ itself, and the hold term also has this property. Thus $A-I$ is nonnegative and has positive eigenvector $v$ of eigenvalue $\rho-1$. All its eigenvalues have modulus at most $\rho-1$, by applying the eigenvector equation at the index maximizing the ratio of the absolute coordinate to $v_i$.

Now $\rho$ is an algebraic integer, being a root of the monic characteristic polynomial of $A$. If $\rho^H$ is rational but $\rho$ is irrational, another algebraic conjugate $z\ne\rho$ is also an eigenvalue of $A$ and satisfies $z^H=\rho^H$. Hence $|z|=\rho$, which gives $|z-1|>\rho-1$, a contradiction. A rational algebraic integer is an integer. Conversely if $\rho$ is integral, the positive eigenvector meets the one-step test for every horizon. The alternating three-state example above lacks idempotent commands.

## 4. What the BERT grader measures

At the final date of the twelve-layer separate-emphasis condition, the saved per-family flags give the following recount.

| Event | Learner–family observations |
|---|---:|
| Total, 14 learners by 396 repeated families | 5,544 |
| All three independent decisions correct | 488 |
| Correct joint assignment strictly beats its five alternatives | 3,346 |
| All three independent decisions identical | 1,920 |
| Identical independent decisions and correct joint assignment | 981 |

These are repeated measurements on 396 families. They are not 5,544 independent test items. The source is the morning Self-study packet, study 78, file `results/pair_grades_base.npz`, mode `separate`, last date, unpacking `premise`, `premise_ordered` and `premise_identical` to the first 396 bits per learner.

**A useful equivalence.** For one trio with one correct use of each label, the correct assignment wins strictly if and only if there exists a vector of additive class offsets, common to the three questions but allowed to differ between trios, making each correct label the unique independent winner.

Reorder the rows for the proof so the correct labels are the diagonal of the score matrix $s$. Adding $b_j$ to column $j$ adds the same total to every assignment. Independent strict victories therefore imply a unique joint winner. In the other direction, put edge weight $s_{ij}-s_{ii}$ on $i\to j$ for $i\ne j$. Every simple cycle has negative sum, since using that cycle would give a competing assignment. Add a sufficiently small common positive margin to all edges so every cycle is still negative. Let $b_i$ be the maximum resulting path weight starting at $i$, allowing the empty path. Negative cycles imply finite maxima. Prepending an edge gives $b_i>s_{ij}-s_{ii}+b_j$, exactly the desired strict comparisons. This is an application of assignment duality. See Bertsekas on assignment prices and complementary slackness.

Thus the joint score is an oracle ceiling for strict independent wins under a single global class-offset correction. It allows a different correction for every family. The argument neither gives the learner those offsets nor explains the observed gap by a single bias. Positive scalar temperature scaling on its own leaves the independent argmax unchanged.

**Next experiment.** Fit one global offset vector per checkpoint using disjoint calibration families. Score individual predictions on fresh families without access to siblings. Compare an identical model with no correction, the global correction and the privileged joint decoder. For the training question, ask whether early joint wins add predictive value for future independent wins after conditioning on calibrated margins, item difficulty and recent learning. The portable packet stores grades rather than the original score arrays needed to fit this control.
