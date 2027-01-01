# What survives change?

Distinctions · Second inquiry · 18 December 2026

## 1. What survives change?

A counter can store its value in ten bits. If we want its edits to preserve what could have been left alone, the same counter can require a thousand distinct questions. Why?

### Three investigations, one test

We ask which answers are intrinsic, which summaries update deterministically, and how much of the past must survive when a change looks irreversible.

| Question | Result | Pages |
| --- | --- | --- |
| Which questions matter? | Intervals and autonomous answers | 2–4 |
| Can we recover time? | Preparation and reversible memory | 5–8 |
| Which hierarchies work? | Exact codes and order of merging | 9–13 |

### The finite model used throughout

A world is a row of answers to a finite set D of binary questions. A nonempty table X lists all allowed rows. The questions separate points. We ignore repeated questions, exchanges of side labels and constant questions unless stated. A cut is a question with its two sides left unnamed.

At x, let Δ(x,y) contain the primitive answers that differ at y. For a nonempty goal G retain every outcome in G for which no alternative in G changes a strict subset of answers. Write R(x,G) for this menu. A setting requests one feasible answer to one question.

> R(x,G) = { y in G : there is no z in G with Δ(x,z) ⊊ Δ(x,y) }

This rule compares alternatives without probabilities, weights or a clock. Physical mechanisms may select among them. Here we keep all minimal possibilities.

**THE RESULT I WOULD CHECK FIRST**  With every elementary setting available, a particular family of questions captures all deterministically predictable information. Every autonomous deterministic quotient is obtained by retaining a subset of that family. Pages 3–4 give the construction and proof.

Companion to What can a distinction do? Mathematical arguments with finite checks. Priority is open.

## 2. What the edits actually identify

Give us every answer to a two-option request from every start. Can we recover the underlying questions?

### A1   /   The invariant is betweenness

> I(x,z) = { y : Δ(x,y) ⊆ Δ(x,z) }

A point y is between x and z when it keeps every answer those endpoints share. For distinct y,z this holds exactly when R(x,{y,z}) selects only y. Equality of change sets would mean equality of endpoints, since the bits are binary and separating. Pair tests therefore recover every interval. Conversely the intervals reveal every strict improvement, hence every goal menu.

### A2   /   Recover every possible vocabulary

Call a cut admissible if every interval with both endpoints on one side stays on that side, for both sides. List all such nonconstant cuts. For every y outside I(x,z) we need at least one cut that agrees on x,z and disagrees on y. Include x = z to require point separation.

A family realizes the menus exactly iff every selected cut is admissible and every required exclusion has a witness. This yields a unique largest vocabulary and a set-cover problem for a smallest one. A cut is mandatory exactly when some exclusion has it as sole possible witness.

### Five points with no third point between any two

All options tie when the starting point fails a goal. The five singleton cuts realize this rule. So do the four questions whose positive sides are {0,1}, {0,2}, {0,3}, {0,4}. The five codes in the latter case are 1111 and the four unit vectors.

Four questions are minimal. Two adjacent cube vertices together with any third vertex force a between-point. A three-cube has at most four pairwise nonadjacent vertices, by pairing along one axis. But there is no symmetric four-cut solution. The permutation orbits of all cuts have sizes five and ten.

**COMPUTATIONAL FINDING**  On five points, 31,692 separating vocabularies yield 5,248 menu systems. The example has 12,905 representations. The five smallest each privilege one point. The behavior alone cannot name it.

The no-third-point example is a binary separating-code condition [1].

## 3. Which questions can run on their own?

Ask a binary question q. Require that both “make q true” and “make q false” have a unique minimal outcome from every start. We will call these cuts stable.

### A3   /   Stability can be read from the menus

In a finite family a unique minimal set of changes is a least set, contained in every alternative. Pick two points across a stable cut with an inclusion-minimal change set among all crossing pairs. Each is the unique least edit of the other to the opposite side. A coordinate on which they differ must therefore be fixed one way on an entire side, and the other way on the other side. The cut is a primitive in every representation.

A minimal forbidden pattern is a collection of answers that cannot coexist, although every proper subset occurs. It is a property of the full table. A primitive cut is stable exactly when it appears in no minimal forbidden pattern of size at least three.

**Proof.** To set a false literal, list the smallest collections of old answers that would preclude it. The extra answers changed in a minimal edit form a minimal set hitting all these conflicts. Releasing one member of each is necessary, and sufficient, since any remaining inconsistency would contain a missed conflict.

If the target never occurs in a larger forbidden pattern, all conflicts are singletons, so the answer is forced. Conversely start with the other literals of a larger prohibition true and ask for its missing literal. Each of those old answers can individually be kept, yet the entire collection cannot. There is no least edit.

### A stable bit tracks its own future

If a minimal setting of some other question breaks an old answer i, one conflict must be hit only at i. Otherwise the change to i could be dropped. For a stable i the prohibition containing i and the target has size two. Thus the target logically forces the new value of i. In every other case i stays unchanged. Setting i itself simply writes it.

**THE RESULTING TABLE**  Collect all m stable cuts into K. Every elementary command acts on each of those m bits by either retaining it or writing a constant. The projected table is determined by its unary and binary constraints. Any larger minimal prohibition there would already be minimal in the original table.

A minimal prohibition of size at least three can coexist with stable cuts elsewhere. The result isolates the part with deterministic updates in arbitrary finite binary worlds.

## 4. Every deterministic summary

Let q be a summary with any number of labels. After any elementary setting, every allowed branch must produce one new label determined solely by the old label and command.

### A4   /   Exactly the subsets of K work

**1. Every unstable bit varies within a label.** Pick a larger minimal prohibition containing that bit i. Ask for a different literal in the prohibition from a start realizing the rest. Some minimal repair keeps i, since the two relevant literals can coexist. Another breaks i. To see this, hit the conflict at i and add every coordinate outside the conflict except the target. This hits every other minimal conflict. Prune to minimality. The original conflict still requires i. Determinism merges those two outcomes.

**2. A forgotten difference propagates.** Suppose two states with the same label differ at i. Take any pair u,v differing at i with no third point in I(u,v). Match the two starts to u and v respectively by their i-values. Issue the same sequence of settings for every coordinate common to u and v. On each path choose a minimal outcome changing only mismatches with its own destination. This is possible since that destination is available.

Already matched bits survive, including i. The final points agree with all shared answers and must be u and v, since the interval has only its endpoints. Their labels are equal. Thus any such edge changing a forgotten coordinate is collapsed.

**3. Finish by splitting intervals.** Retain the coordinates constant on each label class. They are stable by step 1. Two points agreeing on them can be joined inside their interval by recursively splitting at a third point until only edges remain. Every edge changes a forgotten coordinate and is collapsed by step 2. The label is precisely the retained projection, up to names.

Conversely page 3 proves sufficiency. A closest crossing pair for any stable cut differs only on that cut after duplicates are removed, by the argument on page 3. It witnesses that retaining or dropping the cut gives different partitions.

> m stable cuts    ⇒    exactly 2ᵐ autonomous partitions

**Finite witness.** Any readout varying within a K-fiber differs across one of those edges. Use step 1 and then step 2. One fixed start and at most |D| commands have two branches with different final readouts. A readout of K always has a unique answer given its initial K-pattern and the word.

The count is over partitions, independent of label names. Returning a set of possible next labels would be a different requirement.

## 5. What would give the system a past?

Under the full menus, every point can reach every other. Any proposed record that can never be erased under any available change has the same value everywhere.

### B1   /   Reaching a destination

At x, request any still-missing answer of a desired destination y. Some minimal repair changes only mismatches with y because y itself is a candidate. This strictly decreases the remaining mismatches. Repeat. The argument works in both directions and establishes possible paths, without guaranteeing success against every branch.

### B2   /   An order relative to a prepared state

Designate a starting point o and restrict attention to histories on which an answer that has departed from o never returns to its original value. Then the endpoints of possible histories are ordered by inclusion of changed answers.

> x ≤ₒ y    iff    x belongs to I(o,y)    iff    Δ(o,x) ⊆ Δ(o,y)

Necessity is persistence. For sufficiency use the previous construction between comparable endpoints. Each mismatch is an answer still equal to its initial value. On the stable projection this becomes an event structure [2]. Treat departures from o as events. A forbidden pair can say that two events conflict, or that one requires the other. It cannot prohibit two original values. The allowed sets are exactly the prerequisite-closed sets without a conflicting pair, because pairwise compatibility suffices.

For 00, 10, 11 with o = 00, the second change requires the first. With o = 11 the order reverses. With o = 10 the two changes conflict. No static observation singled out one of those preparations. Logical prerequisites alone also do not say that two answers cannot change together.

### B3   /   An unexpected reconstruction

Take a monoid of distinct state transformations containing every constant. Hide the order of the inputs in each multiplication entry, recording just {AB, BA}. Constants c are exactly those elements for which c always appears against any partner. A nonconstant fails against a constant. Against c, the two results are c and the constant for A acting on that point. So even this unordered table recovers every action on points, hence both possible global order conventions.

The composition data identify preparation and effect roles. They supply no measured temporal orientation. The assumption of persistence on page 5 is an explicit restriction.

## 6. The price of an irreversible appearance

If a reversible machine never loses a difference, how much hidden room must it have to look like a machine that repeatedly erases differences?

### A precise simulation problem

Let each command a act on finite visible states Q by a map f(a,·). A simulator has a finite state space Ω, a fixed readout onto Q, one prepared state per visible value, and one fixed permutation of Ω per command. From every prepared state every word of length up to H must produce the correct visible answer at each step.

No resets, logs or new workspace arrive during a word. We count states and allow different simulators at different horizons.

### B4   /   Exact minimum capacity

Let n(0,r) = 1 for each visible value. For each step update all entries at once.

> n(t+1,r) = max { n(t,r),  max over a  ∑  n(t,q)  for q with f(a,q) = r }

> Minimum number of microscopic states   W(H) = ∑ᵣ n(H,r)

**Lower bound.** In each readout class count distinct states reached by words of length at most t. Old states still count. For one fixed command every state whose visible image will be r needs a different destination inside class r, by injectivity. Different commands can reuse these destinations. This gives the maximum of the indicated sums.

**Construction.** Allocate nested sets with the specified sizes inside each class. For each command separately map the initial sets injectively into the step-one sets of their required destination classes. Extend each partial injection to the next sets, retaining previous choices. The images already used are included in the same count, so the recurrence guarantees enough room. Continue to H and pair unused sources and destinations arbitrarily to complete each permutation.

**WHY PREPARATION IS ESSENTIAL**  If the command must give the correct answer on every hidden realization of every visible value, a permutation induces a surjective visible map, and therefore a bijection on a finite set. A genuine overwrite requires a restriction on starts, or access to something outside this closed model.

This measures logical capacity. No heat or energy bound is implied [3].

## 7. A gap caused by one missing combination

Removing one legal configuration can make the smaller system much more expensive to simulate reversibly.

| Visible commands | H = 0 | H = 2 | H = 4 | H = 8 |
| --- | --- | --- | --- | --- |
| Flip only | 2 | 2 | 2 | 2 |
| Write zero only | 2 | 4 | 6 | 10 |
| Flip or write zero | 2 | 5 | 13 | 89 |
| Write either value | 2 | 8 | 32 | 512 |
| Two free bits, write one | 4 | 16 | 64 | 1,024 |
| Two bits, forbid 11 | 3 | 21 | 144 | 6,765 |

Total states W(H). The final row allows both settings of each bit using least change. At eight steps the smaller visible world needs nearly seven times the space of the larger one.

### B5   /   The constrained pair

On 00, 01, 10 write p for the size over 00 and r for each other size. A zero setting can merge one outer state into 00. Setting either bit to one forces the other to zero, so the corresponding outer state can receive all three classes.

> p′ = p + r,       r′ = p + 2r,       (p₀,r₀) = (1,1)

Hence W(H) = F(2H + 4) with Fibonacci numbers starting 0,1. The growth factor is the golden ratio squared, about 2.618. Its base-two logarithm gives 1.388 extra bits per command.

### B6   /   No intermediate rate under elementary writes

Take any nontrivial pairwise-determined world with every elementary setting, after dropping constants and duplicated cuts. For a free d-cube each class doubles every step, so W(H) = 2 raised to d + H. Otherwise some pair misses an assignment. It has exactly three possible answers jointly, because two or fewer would force a constant or duplicate. Relabel it as the preceding pair.

Every setting of a retained coordinate projects to the corresponding setting on that pair. Logical forcing on the pair is unchanged by projection. Any simulator thus simulates the pair by choosing a prepared lift per pair value. Its growth rate must be at least 1.388 bits per command.

The command family matters. Allow simultaneous writes to both free bits and the rate becomes two.

## 8. How special must the start be?

Making the simulator arbitrarily large does not generally let it start anywhere. We can solve for the best guaranteed fraction of each visible class from which it runs correctly.

### B7   /   A counting law for preparation

Write T for the maximum-of-sums operator on page 6. It is monotone, positively homogeneous and subadditive. Let ρ be the limiting growth factor of W(H). It exists because W(s+t) ≤ W(s)W(t), by comparing the vector after t steps with W(t) times the all-ones vector and applying T another s times. Apply subadditivity to the logarithms.

Allow any finite simulator with a nonempty set of good starts in each class. Good means correct on all commands through H. Let α be the smallest fraction of good states over the classes.

> Supremum of α = ρ⁻ᴴ          •          Preparation cost = H log₂ ρ bits

**Upper bound.** If s counts good starts by class, page 6 with initial vector s gives T raised to H applied to s at most s divided by α, component by component. Iterate this inequality and compare s with the all-ones vector. Taking asymptotic roots gives ρ ≤ α raised to −1/H, for H positive.

**Achievability in the limit.** For λ greater than ρ, sum the t-step capacity vectors divided by λ to the power t over t starting at zero. The series converges to a positive vector w. Subadditivity gives Tw ≤ λw. Approximate w by positive integer counts after scaling. Continuity of the finite recurrence and the construction on page 6 give good fractions approaching at least λ raised to −H. Let λ decrease to ρ.

**A ONE-BIT REGISTER AFTER 20 WRITES**  For commands writing either value, ρ = 2. Even with arbitrarily much finite space, the best guaranteed fraction of starts is one in 1,048,576. For the constrained pair it is about one in 229 million. This is the worst visible class. No initial probability distribution was postulated.

A supremum need not be attained. With only a zero write the capacity grows linearly, ρ = 1. Making the zero class very large relative to the one class brings the worst fraction near one at fixed H, though requiring every start to work would still contradict reversibility.

The asymmetry here is in a prepared boundary condition. An inverse permutation always exists. The result does not derive a physical arrow of time from unordered answers.

## 9. Can a compressed object choose its edits?

Sometimes the observer can predict every possible result from the summary alone. That still leaves open whether the summary can reproduce those results by applying its own rule of minimal change.

### C1   /   Solve for the vocabulary instead of assuming one

Let π send each detailed point in X to its label in Y. All labels occur. A goal G selects labels, and lifting the goal accepts every realization. We want a family of binary cuts on Y that gives the following equality for all starts and all goals.

> π R(x, π⁻¹G) = R(πx, G)

Fix x with label u. For each destination label v, take each detailed destination z labeled v and list the labels appearing in I(x,z). This gives a family of sets, each containing u and v. Apply these tests in order.

**1. Find a least image.** One of those sets must be contained in every other. An intersection that never actually occurs is insufficient.

**2. Check the hidden start.** That least image must be identical for every x labeled u. Call it J(u,v).

**3. Synthesize the cuts.** Apply page 2 to J. Keep all cuts respecting every inside triple, and test whether they witness every exclusion. Include any compulsory exterior coordinates in the test and restrict the other candidates to the allowed questions. Success gives a largest family, and a smallest one can be sought by set cover.

### Why these tests suffice and are necessary

For a goal containing v, a detailed destination survives if its strict improvements miss the goal. In the image I(x,z), ignore the endpoint label v by first choosing a minimal lift of v within that interval. This can only shrink the image. Thus v survives exactly when some image misses the other goal labels.

In a binary representation there is just one candidate interval J(u,v). A two-label test with a competitor w puts w in J exactly when every image contains it, for w distinct from v. Taking as competitors all labels outside J forces one lift attaining the intersection. Conversely a least image works for every competitor set. The cut test is exactly A2.

This is a finite synthesis test. Explicitly listing all candidate cuts can be exponential. Any recoding failure at steps 1 or 2 persists even with access to every binary question on the labels.

## 10. Why a category can lose too much

Represent an interior by the exterior values compatible with it. If the row label counts as one indivisible coordinate, three or more labels obey a stringent restriction.

### C2   /   A categorical obstruction

Write each live rectangle as an interior set times its exterior set, using distinct nonempty exterior rows. In a categorical edit, moving to any different row changes the same coordinate. If there are at least three labels, exactness for all goals requires the exterior sets to be pairwise disjoint.

**Proof.** Suppose A and B share exterior e. Take a third label C admitting d different from e. Choose a pair of interiors s from A or B and t from C minimizing their number of differing bits. Say s belongs to A. Start at (s,e) and allow just (B,e) and (C,d). The macro rule strictly prefers (B,e), since both change the label and the latter changes additional exterior bits.

The detailed outcome (t,d) survives. An improving lift in C would use fewer interior changes. An improving lift from B would have to lie between s and t, strictly closer to t than s is. Both contradict minimality. Thus every third row must be exactly {e}. But since A and B are distinct, one has another exterior. Use that one as the third row against the other two overlapping rows, a contradiction.

### What changes if we permit several binary questions?

Across all three-label blocks with at least two interior bits and a nonempty exterior in all three- and four-bit worlds, we kept exterior bits fixed. We tried all separating binary cut families on the label, disregarding duplicates and polarity.

| Treatment of three labels | All cases | Merges interiors |
| --- | --- | --- |
| Single categorical coordinate passes | 432 | 144 |
| Best binary code uses two cuts | 137,364 | 70,620 |
| Best binary code uses three cuts | 2,352 | 2,160 |
| No binary label encoding works | 210,744 | 210,744 |

The first row is a separate test. The last three partition 350,460 cases, including 283,524 that merge at least two interior assignments. Counts concern named finite worlds. Disjointness is necessary. The technical appendix gives the additional interval test for sufficiency.

## 11. Ten bits to store, a thousand cuts to edit

Storing a number and preserving its edit behavior have different costs.

### C3   /   The count register

An interior contains n unrestricted bits. For a string with i ones, permit a common exterior symbol and a private symbol specific to i. Encode the exterior by fixed distinct bit strings. These exterior rows recover exactly the count. The observer may ask for any subset of the legal count-and-exterior profiles.

Store i in an ordinary binary integer. For evaluating changes, instead protect the n threshold questions “is i at least j?” for j from 1 to n. Below, compare counts one through three in a four-bit register.

| Count | Integer code | Threshold answers |
| --- | --- | --- |
| 1 | 001 | 1000 |
| 2 | 010 | 1100 |
| 3 | 011 | 1110 |

From count one, allow either two or three with the common exterior fixed. Stopping at two improves on any route to three. The integer code reverses the preference. Thresholds get it right.

### Why n thresholds are sufficient and necessary

**Sufficiency.** Between a detailed start of weight i and any endpoint of weight j, the coordinate box contains an interior at every intermediate weight. Flip differing bits one by one. All compatible exteriors in the box are available. Choosing a destination by changing bits in only one direction produces exactly this interval of weights. That realizes the least image on page 9, precisely the threshold interval.

**Necessity.** Use the common exterior at both ends. Every intervening weight must lie between the endpoints in any exact code. No protected binary question can switch twice down this chain, and neighboring counts must be separated. The n gaps require n different cuts. The only possible nonconstant cuts are the thresholds up to polarity.

**RECURSION**  Group counts add recursively. Between two vectors of counts a path of unit steps visits every intervening sum. For a larger target sum simply distribute increases. Repeat at each level. Thresholds can be computed from the stored integer as needed.

## 12. When offering more choices rules one out

A summary can predict the whole menu perfectly, while no fixed ranking of the macro outcomes by minimal change reproduces it. Every two-option test can miss the problem.

### C4   /   Two internal routes

Use the eight successive four-bit strings shown below, joined in a cycle. Opposite points have the same label. Rotating by half a turn complements every bit and preserves each label, so the macro menu is independent of which representative we start from.

The cycle runs through 0000 = U, 0001 = B, 0011 = V, 0111 = C, 1111 = U, 1110 = B, 1100 = V, 1000 = C.

From U the goals {B,V}, {C,V}, {B,C,V} give {B,V}, {C,V}, {B,C} respectively.

From the first U, the two realizations of V require disjoint pairs of flips. One route has an intermediate B, the other a C. Either competitor alone blocks only one route. Together they block both. In a fixed order, an outcome undominated in two sets must remain undominated in their union. This is the expansion condition from choice theory [4].

### A seven-point example and why six cannot do this

For a violation, one destination V needs two incomparable minimal interval images from U. There must be two competing labels. Under representative independence, the minimal images are the same in reverse. Indeed the family of minimal images at a start is determined by which competitor sets allow V. Taking the minimum over all starts in U gives the same family, and all intervals are symmetric. Thus U and V each need two points.

With six points only, the other labels B,C are singletons. The four U-to-V intervals must alternate their intermediate labels in a checkerboard, since every row and column needs both. On any bit where B and C differ, this forces both U values equal and both V values opposite. Then wherever B is between endpoints, C is too, a contradiction.

The attached check lists seven explicit profiles realizing the pattern, tests all their goals, and verifies the six-point bit argument. This lower bound concerns expansion failures under representative independence.

## 13. Does the order of discovery matter?

Keep the observer’s exterior questions fixed. Group any block of at most K internal bits by its legal completions on the remaining coordinates.

Delete a block with one live row. Replace a block of at least two bits with two live rows by its row bit. Leave larger row alphabets alone. Each replacement is exact for retained goals. If the label changes, any strictly smaller macro edit can keep that same interior realization or restore the old one. Conversely a minimal macro result lifts by choosing a minimal interior of its label. Equal rows guarantee both substitutions.

### C5   /   Every maximal sequence ends at the same map

The final questions agree up to names and polarity. Trees can differ. Increasing K or releasing observer bits lets us resume reduction. The entire interior must be eligible when it fits the bound.

**Proof.** Each move reduces the number of bits. Disjoint moves commute, and nested ones rejoin by finishing the larger block. Substitution preserves rows on a larger block and preserves equality of rows on disjoint blocks. For overlapping blocks AB and BC, both branches can finish ABC when it has at most two rows. The next block fits since the overlap had at least one bit.

Otherwise color each ABC assignment by its exterior row, using zero for impossible assignments. For each B value the colors form an A by C matrix. Across all matrices at most two nonzero row vectors occur, and at most two nonzero column vectors. At least three live colors occur. Some matrix has two colors, else the two row types could supply at most two. That matrix uses both row types or both column types, since one of each gives only a single-colored rectangle. Thus it contains every live color, and uses both types of each kind.

A single-color nonempty matrix would contribute a row and a column with only that color and zeros. In the first matrix after removing empty and duplicate rows and columns, these cover three cells of a two by two matrix, allowing at most two colors. So each live matrix uses both full dictionaries. Its empty and duplicate row classes are determined by the column dictionary and vice versa. On their shared two by two core any two matrices must match under both a row and a column permutation. A nontrivial swap of both would give half-turn symmetry, again allowing at most two colors. Thus all live matrices agree.

Hence B is an independent factor. Both branches rejoin by dropping B and reducing A and C separately. Termination and this local joining property give confluence [5]. The class maps agree because each final row on a merged block depends only on that block’s original exterior possibilities.

Without a fixed exterior, banning the full current block breaks this result. Three-bit even parity leaves three different terminal maps depending on which pair is merged first.

## 14. What to keep, and what to test next

Keep primitive cuts and compatibility explicit. State which outcomes count as improvements, which interventions are allowed and which questions the observer retains. Change one of those choices and the identity of an object can change.

### Three different guarantees

**Deterministic prediction.** Every elementary setting must give a unique next summary. The answer is the family of stable cuts. Allow all two-point goals instead and only the constant deterministic summary survives for at least three points. If x,z share a label different from y, requesting {x,y} and {z,y} forces each of x,z between the other and y, impossible. An injective summary fails on a tie from some vertex of any triple.

**Predicting a menu.** Every realization of a summary must give the same set of possible labels under a lifted goal. The cycle on page 12 meets this condition. Deriving that set from a new vocabulary of minimal changes is stronger.

**Reversible realization.** A hidden machine must produce a specified deterministic visible trajectory under one permutation per command. Its capacity depends on the horizon and preparation. It need not take minimal steps in microscopic coordinates.

### Reproducible checks

Eight scripts accompany this note. On five points the full partition test covered 1,647,984 vocabulary–partition pairs. All 35,737 autonomous cases matched the stable-cut theorem. The reversible construction was checked on 4,352 pairwise worlds through two steps. For two commands on one bit a separate brute search inspected 34,406 candidate permutation and readout cases.

The reduction test compared terminal maps on 393,990 cases with two to four bits, one observer placement per size, and 480 larger random frames. The quotient search considered 262,400 nontrivial partitions paired with interval systems on five points. The archive includes all eight scripts, their test boundaries and a technical appendix. No machine-checked proof or priority claim is implied.

### Selected mathematical neighbors

[1] Randriambololona · Separating systems and binary codes

[2] Winskel · Event structures and configurations

[3] Bennett · Logical Reversibility of Computation

[4] Pacuit · Choice and the expansion condition

[5] Malbos · Local and global confluence, Newman’s lemma

[6] Bertacco and Damiani · Boolean disjoint-support decompositions
