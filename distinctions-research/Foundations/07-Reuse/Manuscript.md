# What must a distinction remember?
@ Manuscript supplement | 21 December 2026
! A rule can be dispensable at every place it is used, yet impossible to replace by one constant across all those places.

In Estuary, resident **120** used the bit “is the local public gate open?” while deciding whether to look north. Its child **361** inherited the rule and combined that bit with an internal circuit output using exclusive OR. Both used the signal while digesting. Neither received words for any of these concepts.

% family

There were seven occasions in the parent's review window when the gate value could change the focus choice. The gate was closed on all seven. In the child's new rule there were four such occasions. The gate was open on all four.

A permanent zero works for the parent. A permanent one works for the child. A single constant fails. Keeping the original gate reading works for both. Telling a decoder which use is asking would also work on this record.

> The distinction between the two uses has to live somewhere. Here it can live in the observation, in the choice of procedure, or in a message identifying the caller.

This is a statement about reproducing recorded decisions, one replacement at a time. An autonomous learner cannot know the future recording in advance. Estuary supplied the gate, the editing language and inheritance. The residents found the placements of a supplied pattern. The result establishes no survival benefit.

# What changes in the manuscript
@ Foundations | Extending the observer
! Keep the original definition of an object. Specify what a replacement may read and who knows where it is being used.

The short manuscript, *What can a distinction do?* §1.1, compares internal configurations by the exterior completions that remain possible. The longer *Distinctions* §1.2 abstracts this to any family of responses. If two rows differ, a distinguishing column is a witness. If they agree, either row can represent the other. With r different rows the fixed-length message needs ⌈log₂ r⌉ bits, assuming free decoding.

This remains sound. The original theorem explicitly leaves the cost of finding and decoding the message open. A one-bit answer could require reading a hundred input bits. A constant answer could require learning which of a hundred callers is present.

## Proposed insertion after §3.4

A reusable procedure is evaluated against a family of receiving contexts. Report which input addresses are available, whether the same decoder must serve all callers, what a caller may reveal, and which external response must be preserved. Price search, construction, execution and storage separately.

|Earlier result|Revision in this study|
|§§1.2, 5.1 · Exterior identity|Restrict the required responses to cases observable at a declared output. Pages 3–4.|
|§§6.2, 10.3 · Timing and access|Put a price on the caller's identity. A shared decoder and a shared input list impose different restrictions. Pages 5–9.|
|§§7.7, 8.5 · Composition|Allow the same distinction to be read at two levels. Count what the second access saves. Pages 10–12.|
|§§3.5, 10.5 · Learning|Treat lessons and future consumers as interactions. Keep their value distinct from the cost of implementing a known target. Pages 13–15.|

The short manuscript's T5 preserves responses to a specified minimal-change operation. A program that matches a set of chosen actions has no automatic T5 guarantee. An edit, a reward update or the next turn can still separate the programs.

# When a causal wire can be replaced
@ Observer I | A correction to the tide example
! Changing a signal and needing its full computation are different tests.

A prior example followed a condition from resident 266 through three births to 366 in seed 5701. Write P for “the tide is high now and was high on the previous reading.” The descendant gave an eastward focus bonus when digesting, seeing food east, having seen no local cache on the previous reading, and P was false.

In 131 unforced focus decisions, inverting P changed four winners. Looking at the rows on which those changes occurred gives a more precise conclusion.

|Tide now, before|All readings|Bonus sensitive|Choice sensitive|
|00|77|15|4|
|01|2|0|0|
|10|1|0|0|
|11|51|3|0|

Take as candidates the 16 binary functions of the two tide readings. If the observer sees the internal bit, the bonus, or the final choice, respectively, how many functions remain distinguishable?

% tide

**Derivation.** Each different visible input row contributes one independent bit. Every retained row allows two outputs and all labelings are possible. Four, two and one visible rows therefore give 16, four and two profiles. The actual AND condition is zero on the only choice-sensitive row. Replacing it by zero preserves all 131 recorded choices. The bonus differs on three occasions.

This corrects the interpretation of the previous replay. The four inversion effects were real. They did not prove that the tide calculation was necessary. Across five later accepted uses of this prefix plus its original use, a single raw tide address sufficed for the choice constraints. Reproducing the score effects across those uses required both addresses.

# The exact test for one replacement
@ Observer II | Boolean differences and minimum input sets
! For a binary port, the observer tells us exactly which truth-table entries must be preserved.

Let f(x) be a stored bit computed from d input roles. At use u on occasion t, freeze the rest of that occasion. Let Cᵤₜ(b) be the observed result after setting the port to b and recomputing every downstream consumer in that occurrence. The result may be a direction, a number or an entire transcript. The intervention must intercept all influence assigned to this port.

## Proposition 1 · What the replacement owes

Call the occasion pivotal when Cᵤₜ(0) differs from Cᵤₜ(1). Collect the pairs (x, f(x)) from pivotal occasions in Dᵤ. A replacement g preserves every observed result for this use exactly when it agrees with those pairs.

= 1[ C(f(x)) ≠ C(g(x)) ] = 1[ C(0) ≠ C(1) ] · 1[ f(x) ≠ g(x) ]

**Proof.** On a two-point input set the receiving map is either constant or injective. The displayed identity follows in each case. For a nested chain the bit must also be pivotal through every intervening link. This gives a product of local indicators with the other inputs fixed. Multiple simultaneous occurrences require a joint intervention.

## Proposition 2 · How many addresses must be read?

For a set D of demanded rows, let w(D) be the least number of input coordinates read by one fixed subset and an arbitrary Boolean decoder. Constants cost zero. For every two rows with opposite labels, list the coordinates where the inputs differ.

= w(D) = minimum size of a set meeting every such list.

**Proof.** Miss a list and the two rows look identical but require different answers. Meet every list and no projected input has conflicting labels. Assign its unique required answer and fill unused entries arbitrarily. Empty demands cost zero.

These are familiar ideas from logic synthesis and rough sets [1–3]. The number counts addresses, not the cost to compute them or store the decoder. It permits neither adaptive input selection nor extra sensors outside the declared roles.

# Three costs of sharing one rule
@ Computation | A finite measure of reuse
! Two learners can agree about what the right answer is and disagree about how many inputs they need to produce it.

For uses u of the same oriented function, define three costs. All use the same set of allowed role addresses. A single address means a fixed position at every receiving site. Its value is evaluated in the receiver.

|Symbol|What the implementation may specialize|
|L · separate|Each use chooses both its inputs and its decoder. Take the largest of the individual minima w(Dᵤ).|
|M · shared inputs|All uses must read the same subset. The decoder can still depend on the use. Minimize the subset size.|
|J · shared rule|Both the subset and decoder must be identical for every use. J is w of the union of all Dᵤ.|

= L ≤ M ≤ J                    J − L = (M − L) + (J − M)

**Proof.** Sharing a subset meets all within-use conflicts. Sharing a decoder must also meet the conflicts between uses. Apply Proposition 2 to these two nested families. Splitting the difference isolates two ways that reuse can demand more information.

## Each inequality can be strict by an arbitrary amount

**Different inputs.** Use i requires output zero on the all-zero vector and one on the vector with a one only at position i. Every use reads one input. Meeting all the within-use demands needs all d inputs. A common OR suffices. Thus L = 1 and M = J = d.

**Different answers.** Give one use the even-parity inputs with label zero and another the odd-parity inputs with label one. Each uses a constant. The shared rule is parity, requiring every input, since flipping any bit changes the answer. Thus L = M = 0 and J = d.

> The second example has only two callers. One bit identifying the caller replaces an arbitrarily large number of raw input reads on the stated domain. The bit may itself be expensive to obtain.

# What the eight worlds required
@ Evidence | Retrospective substitution on observed decisions
! The fewest inputs needed for a single use can underestimate what a shared rule must read across all uses.

I replayed the eight nested histories, seeds 5701–5708. Of 12,045 accepted expression records, 2,892 embedded an earlier condition. I traced each embedded prefix back to its source record. The 1,719 distinct source records used again are the denominator below. These are installations, including related residents and repeated functions.

% bars

|What made a shared rule cost more?|Sources|
|Only a common choice of addresses, L < M = J|93|
|Only a common decoder, L = M < J|175|
|Both restrictions, L < M < J|15|
|Neither restriction, L = M = J|1,436|

In **52** sources, every use by itself permitted a constant but no common constant worked. A shared rule required one input in 41 cases, two in ten, and three in one. A constant chosen after seeing the trace is an optimistic simplification.

## Does this depend on short records?

Requiring at least one pivotal observation in every use leaves 241 instances of J > L among 1,272 sources. Requiring four leaves 85 of 492. Requiring eight leaves 21 of 122. The 52 extreme constant cases fall to 50, five and zero, respectively. These filters change which rules qualify. Evidence for the extreme case is especially sensitive to sparse observations.

The counts establish constraints on these traces. More occasions alone can reveal more input rows. They do not isolate the effect of changing the caller from the effect of accumulating observations. No reward advantage is inferred.

# When a caller can replace a wire
@ Graph theory | How many versions are enough?
! For any chosen input subset, the exact number of decoder versions is a graph coloring problem.

**Proposition 3.** Fix addresses A that work separately for every use. Draw one vertex per use. Join two uses when some projected input appears in both with opposite required answers. The fewest versions that suffice equal the chromatic number χ of this graph, the minimum number of colors assigning different colors to adjacent vertices.

**Proof.** An edge forbids sharing a decoder. Conversely, within a color class every projected input has at most one demanded answer. The union of those demands extends to a single decoder. A fixed-length tag selecting a version takes ⌈log₂ χ⌉ bits if use identity is available to the sender. This cost excludes the decoder tables and how the sender identifies the use.

## A triangle in an actual learned rule

Resident 127 in seed 5701 saved a condition involving westward food, its previous reading and previous reward sign. Across its 17 admitted uses including the original, only one pair of these inputs could fit every use with separate decoders. That pair was current westward food and previous reward sign. Three of the uses show the obstruction. A dash means unconstrained.

|Resident · installation tick|00|01|10|11|
|168 · 1,677|0|1|—|1|
|168 · 1,997|0|0|0|—|
|418 · 3,675|0|1|0|0|

The first and second conflict at 01. The second and third conflict at 01. The first and third conflict at 11. This requires at least three versions. An exact coloring of all 17 uses finds three sufficient. Reading the third address instead permits one common decoder.

At the minimum shared input width M, 1,529 reused sources required one decoder, 185 needed two, and five needed three. These are minima over all eligible subsets of size M. One more address can be cheaper than routing and maintaining several versions.

This is a one-shot instance of functional compression with side information [4]. The graph here is on uses. The decoder already sees the projected input. No asymptotic source-coding claim is needed.

# One more input or a whole truth table
@ Information | A sharp cost for choosing in advance
! If a replacement is selected before its inputs arrive, losing a single wire can make the caller pay for an entire function.

**Proposition 4.** A decoder sees a fixed set of m binary readings and a tag chosen for its use before it sees those readings. If each use can be solved on those readings, a tag of 2ᵐ bits always suffices. Send the required truth table, filling any unconstrained entries arbitrarily. The bound is tight even when the original shared function is parity of just m + 1 bits.

**Construction.** Let a be m bits and let b be one more. Use a single common rule F(a,b) = parity(a) ⊕ b. Give each Boolean function g on m bits its own use. At that use the allowed pairs satisfy

= b = parity(a) ⊕ g(a).       Hence F(a,b) = g(a).

Every address a is allowed at every use. Without b, different functions g disagree at some address. They therefore require different tags. All binary tables of length 2ᵐ occur. With b available, the same parity works in every use and no tag is needed. Dropping a different wire fails even with the use known. Take g = parity, so b is constant while every address bit matters.

% tag

## The gap survives imperfect answers

Choose G uniformly over complete tables and an independent uniform address. Let T be a tag of t bits chosen from G alone. To answer with average error ε ≤ 1/2 from T and the address, the classical random access bound [10] gives

= t ≥ 2ᵐ (1 − h₂(ε)).

**Proof.** For each entry i let eᵢ be its optimal decoding error. Its conditional entropy given T is at most the binary entropy h₂(eᵢ), since the error bit plus the proposed answer reconstructs it. Sum over entries and use concavity. Thus H(G | T) ≤ 2ᵐ h₂(ε). Subtract from H(G) and bound information by tag length.

If the sender sees a before sending, a one-bit reply g(a) suffices. Computing or acquiring b may be equally expensive. The construction puts information into which pairs are allowed. It gives no free prediction and no measured Estuary rate.

# How much evidence exposes a bad library?
@ Combinatorics | The cost of certifying an input budget
! A learner may test many uses successfully and still have no common rule that works for all of them.

**Proposition 5.** Suppose a shared procedure has d potential addresses and may inspect k of them, with 0 ≤ k < d. If no such procedure fits every use, there is a failing subfamily of at most twice the number of k-element subsets of the d addresses.

= Worst-case witness size lies between C(d,k) + 1 and 2 C(d,k).

Here C(d,k) is the binomial coefficient. The bounds concern the smallest group of uses that proves a failure, maximized over finite families with no solution.

**Upper bound.** Fix any k addresses. Since that subset fails, some two rows agree there and demand opposite answers. Keep their uses. Repeat for each k-subset. All k-subsets still fail on this reduced family. A smaller subset cannot work either, since it could be extended to size k.

**Lower bound.** One use requires zero at the all-zero row. For every k-subset A add a use requiring one at a row with zeros exactly on A. The all-zero row conflicts with that row on projection to A. Removing the zero use allows constant one. Removing the use for A allows OR on A, since every other k-subset misses some member of A. For k = 0 use the empty OR, equal to zero. Every use is indispensable.

## What if small errors are acceptable?

Give the pivotal rows a probability law. Let B be the demanded bit, X the projected readings and U the use. For a fixed subset and an unrestricted predictor, hiding the use increases optimum log loss by the conditional mutual information in bits

= H(B | X) − H(B | X,U) = I(B ; U | X).

This follows by predicting the conditional distribution in each cell. With ordinary error the best loss is the sum, over projected rows, of the smaller of the two label masses. Multiply by pivotal probability for error per occasion. These are distribution-dependent statements, unlike worst-case width. The next unseen use can change the support and the answer.

# When one input must be read twice
@ Hierarchy | A limit of disjoint trees
! The original exterior-row theorem explains exactly how a second access to a raw input can replace storage.

Write the desired function as F(u,w,v). An early stage sees u and w. A later stage receives an intermediate message and sees w again along with v. For a full input product, the least number of message symbols required is

= max over w of the number of distinct rows F(u,w,·) as u varies.

**Proof.** Fix w. Different rows must get different labels because a later v can distinguish them. Conversely, label the distinct rows separately for each w, reusing the same labels across values of w. The later stage knows which table applies. This is the shared-input version of Boolean functional decomposition [5].

## A learned witness with four inputs

Consider a different rule of resident 266, east focus, installed at tick 3,344 in seed 5701. Let (a,b,c,d) be addresses (3,48,54,55). Its simplified condition is

= F = ¬d    if a = 0,             F = ¬c ∨ (b ∧ d)    if a = 1.

It is computed in two three-input gates. The first returns p = ¬d if a = 0 and p = ¬(b ∧ d) otherwise. The second returns p if a = 0 and ¬(p ∧ c) otherwise. Both read a.

|Interior blocks in order|Counts of distinct exterior rows|
|ab, ac, ad, bc, bd, cd|3, 3, 4, 3, 3, 4|
|abc, abd, acd, bcd|4, 3, 3, 4|

Every proper block of two or three variables needs more than a single bit. A read-once tree with gates of at most three inputs must contain such a bottom block after unary operations are absorbed. It is impossible. If a is reread, the cut abd versus c needs only two symbols at each fixed a. Without the reread it needs three.

On the formal input cube, **73 of 2,892** nested records resist every read-once tree in this model after three equivalent reward addresses are merged. Treating them as independent gives 51. This is evidence of overlap in the formal computation. Physical inputs may be correlated.

# What five levels actually bought
@ Cost | Construction, depth and deployment
! The most complex example is provably efficient to construct with its inherited prefix, yet a constant reproduces its recorded choices.

Each condition cell is the difference of a Boolean table under one flipped role. Flipping that role again merely swaps the two XOR terms. Thus at most three roles matter out of four. A new step taking a previous condition can add at most two fresh raw inputs. The external sensor trigger is held fixed throughout.

**Proposition 6.** Give arbitrary Boolean gates of at most three inputs unit construction cost. Wires, constants and input polarity are free. Any connected output cone of L gates has at most 2L + 1 essential raw inputs. Of at most 3L input slots at least L − 1 must connect internal gates to a path toward the output. Counting the remaining slots proves the bound even with sharing.

A realized L-gate condition with at least 2L essential inputs is therefore optimal. Giving its first j gates' output as a free input makes the remaining minimum cost **exactly L − j**. The suffix attains that cost. A cheaper completion could be joined to the prefix to contradict optimality.

## Resident 485 in seed 5706

% prefix

The completed condition had ten essential raw addresses. Its parent, 149, constructed the first three levels. Access to that output reduces the optimum from five new gates to two. The body still has to evaluate the prefix. The cost to locate it, build it originally and carry it is separate.

The same five-level condition had eight decision-pivotal occasions in its own review window, all requiring output one. With the trigger unchanged, constant one reproduced the recorded choices. Matching its score corrections required one of its addresses. Matching its truth table over the full cube needed all ten.

Among all nested admissions 1,176 satisfy the simple gate-count certificate. It proves a saving in new construction when the prefix is given. It cannot prove that a learner discovers the target faster or ought to choose it.

# What an edit can reveal
@ Interventions | Observability of a larger library
! As the space of possible rules grows, the set of experiments needed to tell them apart can grow too.

A catalogue record specifies a set S of old role tuples and a disagreement mask E, zero on S. For an allowed coordinate j, a hypothetical experiment returns the entire column of changes on S after flipping j. Because E vanishes on S, the response simply reads E at all the neighboring tuples reached by that flip.

= Tⱼ = { x ⊕ eⱼ ∶ x ∈ S } ∖ S.       A panel J reads E on the union of its Tⱼ.

**Reconstruction criterion.** Two masks have identical transcripts precisely when they agree on that union. If arbitrary masks of polynomial degree at most d over the binary field are allowed, let h(A) be the rank of evaluating all square-free monomials through degree d on A. The number of independent binary answers available is

= h(S ∪ observed neighbors) − h(S).

**Proof.** Restrict the evaluation map to polynomials that vanish on S. Its kernel now vanishes on S and the observed neighbors. Subtract the two nullities. The dimension is a rank gain, so the marginal gain of any new group of columns cannot increase as the span grows.

## An enumeration on the actual catalogue

|Minimum whole directions|0|1|2|3|4|
|Supplied masks|3,066|3,402|352|0|0|
|Expanded family|0|100|1,376|4,464|880|

The 66 source records expand to 12,742 oriented alternatives across 6,820 supports. Given each support, choose the smallest fixed set of directions separating all its masks. The second row adds zero and every subset of any single Tⱼ to the supplied candidates. This relaxes the implemented residual-sign proposal test. It does not say the residents observed these columns.

An arbitrary unstructured extension can make identification impossible. For S containing just 000 and the three unit vectors, the function xyz and zero agree after every single flip from S. Two flips from a unit vector can expose the difference. A library should declare which probes can distinguish its alternatives.

# Can local simplifications be combined?
@ Stability | A bridge to Markov chains
! If one part can compensate for another, simplifying each part in isolation can erase information the system still needs.

Take two bits promised to agree, so only 00 and 11 occur. The target is the first bit. Discard either bit and the other suffices. Discard both and prediction fails. The original exterior-row theorem preserves which combinations are legal. Here legality is promised, and only the output on legal combinations matters. This change of contract matters.

**Proposition 7.** Let the raw input be a tuple of blocks. Fix one encoding per block and external information Y. Group the allowed tuples by Z, the tuple of codes and Y. Inside each group join two tuples if only one raw block differs.

For a deterministic target T, replacing each block separately while keeping the others raw is valid exactly when T is constant on each connected component. Replacing every block at once is valid exactly when T is constant on the entire group. Hence local sufficiency entails joint sufficiency for every T exactly when each group is connected.

**Proof.** An edge is precisely a pair that one local replacement must identify. Equalities propagate along paths. If a group is disconnected, give two components different labels. All edge tests pass but the joint code fails. With two blocks and constant encodings, this is the component construction behind common information [6].

## An approximate version

Give the finite allowed tuples positive probability. Let R be the optimal squared error from Z alone. Let Rᵢ be the error from Z and every raw block except i. Choose i with positive weights summing to one, then redraw that block conditionally on everything retained. Let K be this averaging operator, C the component including its group, and λ the smallest positive eigenvalue of I − K across nontrivial components.

= R = E Var(E[T | C] | Z) + E Var(T | C)
= Σ wᵢ Rᵢ ≤ E Var(T | C) ≤ (Σ wᵢ Rᵢ) / λ

Conditional variance gives the first equality. Each averaging map is an orthogonal projection. Thus the quadratic form of I − K is the weighted local error. Its kernel consists of component constants. On their orthogonal complement the eigenvalues lie in [λ,1], proving both bounds. If there are no nontrivial components the within-component terms vanish. This is a finite Poincaré inequality [7], not an estimate of Estuary's mixing rate.

# Does reuse produce compounding?
@ Learning | What one parent can and cannot supply
! Even a perfectly maintained library has diminishing returns in one simple model. Changing how two entries can be connected breaks that conclusion.

Fix a target T and a build price. The learner can ignore the library or initialize a construction with one archived output. Its remaining production rules cannot load a second entry. Let c₀ be the minimum cold cost and cₚ the cost with entry p, including access. Costs and the target law are fixed independently of the chosen bank B.

= saving(B,T) = max( {0} ∪ { c₀ − cₚ ∶ p ∈ B } )

**Proof and implication.** Take the best permitted start. Each added entry contributes only its excess over the previous best. This is diminishing marginal return, or submodularity, and averaging over fixed targets preserves it. It has the form of a facility location objective [8]. The result is about a single construction under the stated access rule. Triad's other inputs and evolving search can carry earlier experience.

## Two stored outputs can change the mathematics

Let T be the parity of four independent raw bits. It costs two ternary gates. Store P = x₁ ⊕ x₂ ⊕ x₅ and Q = x₃ ⊕ x₄ ⊕ x₅, with a fifth independent bit.

Neither alone reduces the cost. A gate using P must also read x₃ and x₄, leaving x₅ unobservable except inside P. Flipping x₁ and x₅ together keeps all three readings and flips the target. The argument for Q is symmetric. With both available, P ⊕ Q computes T in one gate. Two individually worthless entries have positive joint value.

## What would count as developmental value?

Let C(B) be expected paid work to reach a fixed future performance threshold with a specified search policy and budget. A candidate p earns its keep when C(B) − C(B plus p) exceeds its maintenance charge. Define a finite failure penalty, charge acquisition, and preserve the same target and intervention rights. The earlier *When learning makes learning cheaper* separates residual ambiguity from navigation cost. The present proof adds a third price, constructing the answer once a route is known.

# What would change the conclusion?
@ Learning | Forecasting which abstractions to keep
! A rule's value to a future learner cannot be inferred from its present outputs alone. Something must constrain which future interactions are likely or allowed.

Suppose the current world only asks for a constant and storage permits one of two independent bits. Future world A will request the first bit. World B will request the second. All training observations and choices have identical laws until the request. The discarded bit cannot be recovered. Even with arbitrary one-bit encodings, no procedure can answer both bits exactly for every pair. Otherwise its two decoders reconstruct four states from two messages.

For a learner restricted to retaining one raw bit, let p be its probability of retaining the first. Under fair independent bits its error is (1 − p)/2 in A and p/2 in B. The smaller worst-case error over p is one quarter. A policy knowing the future world has zero error. A probability model for future use, access to more observations, or a robustness criterion changes the problem.

## What Estuary established

The previously reported 16-world comparison showed a small reduction in immediate squared prediction error for focus and writing and an increase for physical actions. In a separate eight-seed cohort the selector improved immediate prediction relative to its direct reader on the same choices. The selector worlds averaged 108.27 active residents and 4.511 food units per tick against 109.20 and 4.545 for the direct policy. We have no consistent ecological advantage to explain.

## A discriminating experiment

**Before any later use**, choose a retained rule, the cheapest substitute justified by its current demands, and an equal-cost unrelated rule. Freeze the selection policy. Evaluate later substitution failures on incoming contexts that have not been used to choose the substitute. Record false alarms and charge the cost of keeping alternatives.

**Then let the worlds diverge.** Start independent policy branches at the actual retention decision. Match external forcing, initial state and paid search work. Compare thresholds reached, later survival, food and repair work. Include untouched and deletion controls. Repeat with access to one or two stored outputs. Compare both the amount of work saved and the detection of useful pairs.

The frozen replay tests what a recorded decision needed. The branch experiment tests what a learning trajectory gains. Later uses are endogenous to that trajectory, so matching only descendants that survive would change the comparison.

# How to check the results
@ Technical notes | Definitions and reproduction
! The study uses eight existing histories. Replaying them with additional measurements does not create eight new independent samples.

**Data.** The source is the nested cohort of Estuary Connections, seeds 5701–5708, each 6,144 ticks. The replays reproduced the recorded final checkpoint hashes and six other logs per world. The additional trace has 617,231 trigger-active, unforced option evaluations from the installing resident's review windows. Multiple options can be evaluated on one turn. Each reviewed option was followed through its next 32 factual selections. Unforced opportunities for it to compete also include occasions when it lost.

**Units.** A source is one accepted installation referenced as a prefix of another accepted expression. A use is its own installation or one such later receiving installation. Longer chains contribute each prefix. There are 3,461 later source–use links, 2,892 of them immediate. Simple inheritance of an unchanged installed rule is excluded. Failed and incomplete trials are excluded. Counts concern the selected set of successful admissions.

**Replay.** Force one top condition to each bit, retaining its trigger and score weight and all competing scores. Propagate the resulting decision constraint backward along the realized chain only where flipping the preceding bit changes the next output. Evaluate every prefix on the receiver's readings. A common substitute must pass every such one-at-a-time test. Replacing several competing options simultaneously is a stronger claim.

**Inputs.** Allowed addresses are exactly those essential to the source's formal condition after merging three copies of the preceding reward sign. They can include latent VM outputs. The trigger remains fixed and outside the price. Allowing unrelated correlated inputs could reduce empirical widths. Preserving predictions, writes or future trajectories could increase them.

**Minimum chain length.** A first cell computes any Boolean function of up to three raw inputs. A later cell reads the carry and at most two raw inputs. To test a proposed final pair, partition by its values. Constant slices need no inner answer. On every mixed slice the decoder must be identity or inversion of the carry. Try all polarities, recurse on those partial requirements, then test the three-input base by projected conflicts. This is necessary and sufficient. Of 2,892 nested conditions, 1,682 shorten under this relaxed language, with a one-cell minimum even for a constant. To test read-once trees, collapse any possible bottom block of two or three essential variables with two exterior rows and recurse over all choices.

# Mathematical neighbors and sources
@ Reading guide | Existing results and proposed extensions
The following sources locate the main mathematical tools. The short proofs here are intended to make each specialization checkable. The review makes no priority claim. The links open the source material.

~ 1 | Brayton, Hachtel & Sangiovanni-Vincentelli · Multilevel Logic Synthesis | Boolean difference and observability don’t-cares. These explain the change from 16 internal profiles to two choice profiles on page 3. | 
~ 2 | Yamashita, Sawada & Nagoya · SPFD | Logic synthesis can describe flexibility through pairs that a replacement has to distinguish. This is particularly close to the original starting point. | 
~ 3 | Skowron & Suraj · Discovery of Concurrent Data Models from Experimental Tables | Rough sets, discernibility matrices and minimal sufficient sets of attributes. Page 4 uses opposite-label pairs. | 
~ 4 | Doshi, Shah, Médard & Effros · Functional Compression Through Graph Coloring | Characteristic graphs and decoder side information. Page 7 gives the finite, zero-error use of the idea. | 
~ 5 | Ray et al. · Mapping into LUT Structures | Ashenhurst–Curtis decomposition. The number of distinct residual functions determines disjoint interface width. | 
~ 6 | Maximum Entropy Functions · Approximate Gács–Körner for Distributed Compression | Common information, support graphs, maximal correlation and approximate common functions. | identifier 1604.03877
~ 7 | Pietro Caputo · Lecture Notes on Entropy and Markov Chains | Conditional expectations, variance and heat-bath chains. Page 13 uses a componentwise spectral gap. | 
~ 8 | Iyer & Bilmes · Submodular Point Processes with Applications to Machine Learning | The facility location set function models the one-entry saving in the construction example. | 
~ 9 | Ellis et al. · DreamCoder | An important computational precedent for discovering and reusing abstractions in a learned program library. | 

~ 10 | Ashwin Nayak · Optimal lower bounds for quantum automata and random access codes | The classical argument on page 8 uses only entropy and uniform addresses. | identifier quant-ph/9904093

**Internal reading order.** Start with *What can a distinction do?* §§1 and 3. Compare *Distinctions* §§1.2, 3.4–3.5, 5.1, 6.2, 7.7 and 10.3–10.5. Then read *Distinctions and active observers*, especially Recursion and Interventions, and *When learning makes learning cheaper*, pages 4 and 10–13. The Estuary Connections report contains the original controls and implementation details.
