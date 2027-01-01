<!-- part RESEARCH MANUSCRIPT -->

# What can a distinction do?

**Exact abstraction and the computational value of reusable features**

Distinctions   /   Manuscript v4   ·  25 December 2026

### Abstract

A sensor reports the last cue it saw. A controller stores that answer as a bit. Can the controller use the bit after the sensors move? Can it update the bit after the original history is gone? Can it still exploit a rule that it no longer uses to act? Each question imposes a different requirement on the representation.

We study finite systems in which an observer can apply specified tests and commands. We characterize when a quotient preserves all outcomes of inclusion-minimal changes. Two distinct sets of legal completions suffice for a one-bit replacement. With three sets, either the representation or the order on changes can fail. For prediction under commands, a constructed Boolean feature can reduce the required state from an arbitrarily long raw register to three states.

We then study Triad, a family of controllers that construct and reuse Boolean programs. A controlled deletion identifies a learned feature that makes a later task easier. An independent search-budget experiment reduces the interaction between two prior lessons from 43.24 to 0.51 percentage points at a budget of 500 extra templates per step. Even with broad search, a separate experiment finds that access to prior solutions saves 11.52 decisions on average. Reuse can reduce the cost of learning even when the same final accuracy is attainable from scratch.

In a continuing league, refitting the older features explains much of the benefit of growth. Some new features still improve play. Against squared-error credit, decision-based credit scores 50.57% across eleven games, 90.14% on Lakes and 46.61% across the other ten. These matches follow one training lineage.

> **Conclusion.** The evidence supports reuse under identifiable constraints on memory, computation and access. It leaves open whether longer experience generally improves the ability to learn unfamiliar tasks.

### Reading guide

Sections 1–7 develop the mathematics. Sections 8–17 cover the controllers, independent review and transfer experiments. Sections 18–25 follow learned search and competition through the last paired continuation. Section 26 proposes a decisive test. The appendices give proofs, corrections and an evidence guide.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 1. What the observer can recover

Consider two internal configurations of a machine. They describe the same object for an observer if every allowed interaction produces the same observable response. This gives a precise version of the idea that an object's identity depends on the distinctions available to an observer.

Let $X$ be a finite set of configurations. A **test** is a function on $X$. For a family $\mathcal F$ of tests, define

$$
x\sim_{\mathcal F}y\quad\Longleftrightarrow\quad f(x)=f(y)\ \text{for every }f\in\mathcal F.
$$

The observer sees the equivalence class $[x]$. A binary test separates two points exactly when its values differ. We use **distinction** for this separation, **feature** for a computed variable, and **partition** for the resulting classes. The family of tests specifies what counts as a difference.

### The basic factorization

A representation $q:X\to Q$ preserves a test $f$ exactly when $q(x)=q(y)$ implies $f(x)=f(y)$. Indeed, define a decoder on each attained code by using any representative. Conversely, any decoder of $q$ agrees on equal codes. Applying this argument to every test gives the coarsest partition preserving all the tests. Here sufficiency means exact deterministic recovery. In a statistical model, a sufficient statistic instead makes the conditional law of the data given that statistic independent of the parameter.

| What the observer asks | Required object |
|---|---|
| Which external assignments are legal? | A row of a Boolean matrix |
| Which changes are minimal? | A set of possible outcomes |
| What can happen after every command sequence? | A state of a minimized automaton |
| Which decision pays best under a budget? | A policy and its achievable return |

The first three questions have exact finite formulations. The last includes a loss, a resource model and a data distribution. A proof about one row of this table need not explain success on another.

### Information and storage

If $Q$ has $m$ attained codes, an exact fixed-width identifier needs $\lceil\log_2 m\rceil$ bits. Under a specified distribution $P$, its Shannon entropy is $H(Q)=-\sum_q P(q)\log_2 P(q)$ [1]. The count concerns worst-case width. Entropy concerns average uncertainty. Neither expression includes the cost of computing a code or looking up its decoder.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 2. Interchangeability under external tests

Let $D$ index Boolean coordinates and let $\varnothing\ne X\subseteq\{0,1\}^D$ be the legal assignments. Given a block $S\subseteq D$, write a point as $(s,e)$, with exterior assignment $e$ on $D\setminus S$. For each occurring $s$ define

$$
C_S(s)=\{e:(s,e)\in X\},\qquad r(S)=|\{C_S(s):s\in X|_S\}|.
$$

The membership matrix has row $s$, column $e$ and entry $\mathbf 1_X(s,e)$. Equal rows give the same answer for every possible exterior. Distinct rows have a separating column in their symmetric difference.

### One-way communication

An encoder knows $s$. A decoder knows $e$ and must decide membership without error. Equal messages must imply equal rows, and a row index suffices. Thus the exact deterministic fixed-width communication cost is $\lceil\log_2 r(S)\rceil$ bits. The contract excludes interiors that never occur. Including them as possible queries may add an all-zero row. This is the same row-count argument used in disjoint functional decomposition [2].

Every row class times its allowed exteriors is a rectangle contained in $X$. For two disjoint blocks, replacing the first assignment by one from its class and then replacing the second preserves membership. Consequently the row class of their union, when it occurs, is a function of the two child classes. This supports hierarchical composition on nested or disjoint blocks. Overlapping replacements require a consistency argument.

### Relation to rough sets

Pawlak's indiscernibility relation for an attribute set $B$ is equality of the corresponding tuples [3]. The lower approximation of an event is the union of classes contained in it. The upper approximation is the union of those meeting it. Their difference is the boundary.

In a consistent decision table, list the coordinates separating each pair of rows with different decisions. A subset of coordinates suffices exactly when it intersects every list. Its inclusion-minimal solutions are the decision-relative reducts. A reduct of an observed sample can fail on an unobserved configuration. It can also omit a variable needed to update the retained tuple.

*Evidence.* Proposition S in Appendix A shows when row counts recover a hidden tree. The implementation checks are preserved in the edition 3 archive.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 3. Minimal change depends on coordinates

Suppose the starting state is $x$ and the goal is a nonempty set $G\subseteq X$. The protected coordinates specify which changes count. Define the support of a change and the set of minimal outcomes by

$$
\begin{aligned}
\Delta_x(y)&=\{i\in D:x_i\ne y_i\},\\
R_X(x,G)&=\{y\in G:\nexists z\in G\ \text{with }\Delta_x(z)\subsetneq\Delta_x(y)\}.
\end{aligned}
$$

This is the single-start possible-models approach to update, with legality incorporated into the goal [4]. We keep every incomparable minimum. A change to two coordinates may survive alongside a change to one other coordinate. Minimizing Hamming distance could discard the first.

### The effect of a redundant bit

On two free bits $(a,b)$, start at $00$ and request $a=1$. Changing only $a$ yields $10$, which dominates $11$. Now add the protected coordinate $c=a\oplus b$. The legal triples encode precisely the same four possibilities.

| Destination | Changed coordinates | Minimal? |
|---|---|---|
| $101$ | $a,c$ | Yes |
| $110$ | $a,b$ | Yes |

The new bit has zero conditional entropy given $(a,b)$. It changes the partial order used to judge an edit. Exchanging $b$ with $c$ fixes the start and goal while interchanging the destinations. A deterministic choice between them would break that symmetry.

### Exactness for a chosen abstraction

Let $\pi:X\to Y$ be onto. Specify protected coordinates on each space separately. A goal available to the abstract observer is $G\subseteq Y$. Its preimage contains complete fibers of $\pi$. We ask for equality of sets for every $x$ and every nonempty $G$.

$$
\pi\big(R_X(x,\pi^{-1}G)\big)=R_Y(\pi(x),G). \tag{1}
$$

Exact maps compose by applying (1) to successive preimages. They also preserve sequences of abstract goals when each step takes the union of all possible successors. Equation (1) makes no claim about probabilities, multiplicities or goals that distinguish members of one fiber.

*Evidence.* Appendix B derives the conflict and product characterizations T1–T4. Sections 4 and 5 keep the theorem identifiers T5, T6 and T5a for comparison with the earlier proofs.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 4. When a block can be replaced by one bit

**Theorem T5.** Suppose a block $S$ has exactly two distinct completion rows among its occurring interiors. Replace the interior by a single bit naming its row and retain every exterior coordinate. With those bits protected, equation (1) holds. A block with one row can be replaced by a constant.

**Proof.** Fix a start $x=(s,e)$. If a minimal detailed edit keeps the row label, it keeps the whole interior. Restoring $s$ is legal with the new exterior and would otherwise strictly reduce the change set.

Suppose a minimal detailed outcome projects to a dominated abstract outcome. Lift an abstract improvement by keeping the edited interior if the label still changes, or restoring $s$ if it does not. Two labels ensure that a changed label must equal the edited label. Equality of completion rows ensures legality. This lift strictly reduces the detailed support, a contradiction.

Conversely, choose a minimal abstract outcome. Retain $s$ when possible. Otherwise choose a lift with inclusion-minimal interior changes. A strict detailed improvement would induce a subset of the abstract changes, since a changed label could only revert or stay changed. A proper subset contradicts abstract minimality. Equal support in binary coordinates fixes the abstract destination, contradicting minimality of the lift. This proves both inclusions. The constant case uses restoration alone.

### A criterion for arbitrary finite codes

Fix $x$ and write $L_x(v)$ for the set of strictly better abstract destinations than $v$ from $\pi(x)$. For a detailed state $z$, let

$$
B_x(z)=\{\pi(t):\Delta_x(t)\subsetneq\Delta_x(z)\}.
$$

**Theorem T6.** Equation (1) holds exactly when, for every $x,v$, each lift $z$ of $v$ satisfies $L_x(v)\subseteq B_x(z)$ and some lift attains equality.

**Proof.** Suppose a better $w$ is missing from $B_x(z)$. Choose a minimal lift of $v$ among lifts changing a subset of $\Delta_x(z)$. No lift of $w$ improves it. It survives the two-point goal $\{v,w\}$ although $v$ cannot. Thus coverage is necessary. Apply (1) to the goal $Y\setminus L_x(v)$. A surviving lift of $v$ has no improvement outside $L_x(v)$, which proves attainment. Conversely, any goal containing $v$ either meets $L_x(v)$ and eliminates every lift, or misses it and admits the attaining lift.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 5. Two ways a quotient can fail

**Information about the start can be lost.** Let $X=\{000,100,011,110,111\}$ with the last bit exterior. Interiors $00$ and $10$ share row $\{0\}$, while $01$ has row $\{1\}$ and $11$ has row $\{0,1\}$. Request exterior one.

| Start | Support for $011$ | Support for $111$ | Survivor |
|---|---|---|---|
| $000$ | $\{2,3\}$ | $\{1,2,3\}$ | $011$ |
| $100$ | $\{1,2,3\}$ | $\{2,3\}$ | $111$ |

The abstract starts agree and the abstract outcomes differ. No update rule on this quotient can reproduce both. Even an arbitrary decoder with unlimited compute would lack the starting information.

**The code can impose the wrong order.** Consider $d\ge3$ switches $s_i$ and a lamp $e$. A state is legal when some switch equals the lamp. The switches have three completion rows. Encode them with $A=\min_i s_i$ and $O=\max_i s_i$. Protect $(A,O,e)$.

<!-- figure lamp -->

<!-- text table -->

| State | Switches | Lamp | Code |
| --- | ---: | ---: | ---: |
| 0 | All zero | 0 | 000 |
| 1 | Mixed | 0 | 010 |
| 2 | Mixed | 1 | 011 |
| 3 | All one | 1 | 111 |

<!-- end table -->

*Figure 1. The lamp quotient.* Each edge changes one protected bit. From either endpoint, the supports of successive destinations are nested.

**Proposition T5a.** This code satisfies (1). A single categorical coordinate for the three switch classes, with the lamp retained, can fail. From state 0 it ties states 2 and 3, even though 2 dominates 3 in the displayed order.

**Proof.** Between two detailed endpoints, fix every bit on which they agree. The resulting Boolean interval contains a lift of each intermediate path state. For 0 to 2 keep the mixed switches and reset the lamp. For 1 to 3 keep the mixed switches and light it. Between extremes choose any mixed assignment. Thus each intermediate destination strictly improves any lift of the farther one. Conversely, choose a lift by keeping unchanged switches, flipping just one to leave an extreme for a mixed state, or taking the required extreme. Its interval projects only to the path segment. A minimal such lift realizes the first offered destination in its direction. If the start is offered it alone survives.

*Evidence.* The five-state example tests information loss. The lamp tests the order of supports. The finite checks in this edition test both directions of T6 separately.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 6. State sufficient for future behavior

Let each command $u$ induce a total deterministic transition $T_u$ on finite $X$. Write $o(x)$ for the observable output and $T_w$ for the effect of a command sequence $w$, including the empty sequence. Two states are behaviorally equivalent when they agree on $o(T_w x)$ for every $w$.

A representation $q$ is an **output-preserving congruence** when

$$
q(x)=q(y)\ \Longrightarrow\ o(x)=o(y)\ \text{and}\ q(T_u x)=q(T_u y)\quad\forall u.
$$

This condition is necessary and sufficient for an exact decoder and an update function that receives only the current code and command. Define both using representatives. Induction extends the guarantee to all finite sequences. This is deterministic automaton minimization [5, 6].

### Constructing a missing feature

Begin with the required output bits. When two states agree on all retained bits but disagree on a retained bit $b$ after command $u$, add the feature $b\circ T_u$. This splits at least one class. Each feature is the result of a future experiment, so every congruence preserving the initial bits already separates every pair split by the algorithm. At termination the retained partition is itself stable. It is therefore the coarsest admissible one.

Starting with $k$ classes, the process adds at most $|X|-k$ columns. They may be redundant. The proof assumes the full transition table. With samples alone, an unobserved command can separate a pair the learner has merged.

### Extra memory when a raw tuple must stay readable

Suppose a tuple $B$ must be recoverable at every step. Minimize using output $(B,o)$. Let $M$ be the largest number of final classes contained in any one $B$ fiber. With exact initialization, arbitrary logic and $B$ retained, the minimum additional fixed-width storage is

$$
\lceil\log_2 M\rceil\ \text{bits}.
$$

Two final classes in the same fiber need different auxiliary codes because some future output separates them. Conversely number the classes locally in each fiber. The pair of $B$ and its local index determines the class, its output and its successor. Decoder size and update time remain separate costs.

*Evidence.* Appendix C gives the exact projection in the presence of all elementary writes and counts stable partitions when one command is removed.

<!-- page -->

<!-- part I   /   REPRESENTATION -->

## 7. A two-bit code for a long register

A machine stores $(a,b,z_1,\ldots,z_n)$ and reports $a$. Its only command acts as follows. When $a=0$, it keeps $a$ zero and rotates $(b,z_1,\ldots,z_n)$ one position left. When $a=1$, it fills every position, including $a$, with the old value of $b$.

| Starting condition | Entire output sequence | Code $(a,a\land b)$ |
|---|---|---|
| $a=0$ | $0,0,0,\ldots$ | $00$ |
| $a=1,\ b=0$ | $1,0,0,\ldots$ | $10$ |
| $a=1,\ b=1$ | $1,1,1,\ldots$ | $11$ |

<!-- figure state -->

<!-- text table -->

| Current code | Output | Next code |
| --- | ---: | ---: |
| 00 | 0 | 00 |
| 10 | 1 | 00 |
| 11 | 1 | 11 |

<!-- end table -->

*Figure 2. Minimal machine.* The next output is $c=a\land b$. The code evolves by $(a,c)\mapsto(c,c)$. Every state is reachable from some allowed initialization.

### Three different memory requirements

**Current output.** Reading $a$ suffices. Both values occur.

**Entire future from the initial observation.** The raw pair $(a,b)$ predicts every answer. A raw projection must include $a$ to report the current answer and $b$ to predict the next one when $a=1$.

**An updatable raw projection.** Reproducing $b$ at every step also exposes the rotating register when $a=0$. Any omitted $z_i$ eventually reaches $b$. Two starts differing only in that bit would have the same initial projection and different future projections. All $n+2$ raw bits are necessary.

### Why the feature changes the cost

A code that retains $a$ and $c$ ignores $b$ whenever it cannot affect any answer. Three different output sequences require at least three states, so two binary storage bits are optimal. Requiring the raw pair itself to remain readable would put $2^n$ distinguishable futures inside a single fiber at $a=0$ for fixed $b$.

> The gain comes from changing the representation that must be maintained. No information about the required output sequence was sacrificed.

*Evidence.* The earlier register enumeration checks every subset of raw coordinates at total widths 2 through 10. The argument above applies to all $n\ge 0$.


<!-- page -->

<!-- part II   /   INFORMATION AND DECISION -->

## 8. Value depends on what can be done

Let $Z$ be the available observation, $Q$ the output of a proposed test and $G_a$ the integrable return under each choice in a finite set of actions. Suppose observing $Q$ leaves the underlying opportunity unchanged. Its gross value of information is

$$
V(Q\mid Z)=\mathbb E\!\left[\max_a\mathbb E(G_a\mid Z,Q)\right]
-\mathbb E\!\left[\max_a\mathbb E(G_a\mid Z)\right].
$$

A policy can ignore the test, so $V\ge0$ [7]. When $Q=f(Z)$ is already determined, $V=0$. For any target $Y$, the conditional mutual information $I(Y;Q\mid Z)$ is then zero as well. These statements allow the decision maker to compute any function of its inputs for free.

### An explicit resource constraint

Let $\Pi_b$ contain the readers executable under budget $b$. Compare the best attainable expected return from $(Z,Q)$ with that from $Z$, using the same reader budget and charging separately for producing, storing and retrieving $Q$. A precomputed feature can enlarge the effective class of decisions available at query time.

For example, the parity of two independent fair bits is independent of either one. A reader allowed one raw bit query predicts it with accuracy at most $1/2$. A stored parity bit raises this to one if it is available at the same query cost. Someone must have read both bits earlier. For a sequence of uses, a one-time construction cost $c$ is recovered only if $\sum_j(s_j-h_j)>c$, where savings $s_j$ and recurring costs $h_j$ use the same units.

### A test that changes the sensing policy

Two machines generate independent cues with probability $p$ each tick. Only the first machine replaces its second cue by a marker. Their first observations have identical laws. Buying a second tick only after a cue detects the marker with probability $p^2$ in the first machine. Buying it independently with probability $p$ gives $p^3$. The two rules have the same cost distribution.

An observation with zero information about machine identity has value for deciding when to observe again. An active experiment must compare complete policies, including the cost and consequences of collecting evidence.

*Evidence.* See Active Observers and Stability in the earlier review. Appendix E treats noisy population averages and corrects a claim about approximate reconstruction.

<!-- page -->

<!-- part II   /   INFORMATION AND DECISION -->

## 9. What a downstream computation needs

Suppose two predictors estimate bits $A$ and $B$ of a target code. An action is determined by their XOR. Either single error reverses the action. Two simultaneous errors restore it. If $E_A,E_B$ are the respective error events, then

$$
P(\text{correct XOR})=1-P(E_A)-P(E_B)+2P(E_A\cap E_B).
$$

The error rates of individual features leave their joint effect undetermined. In a hand-classified digit experiment, the two binary labels are constructed from the digit class. Each predictor uses three nearest neighbors in Hamming distance, with 32 labels per attribute. The predictors train on disjoint images or share all 32.

| Quantity | Disjoint | Shared | Change, pp |
|---|---:|---:|---:|
| Error on $A$ | 14.303% | 14.303% | 0.000 |
| Error on $B$ | 13.403% | 14.449% | +1.046 |
| Simultaneous errors | 3.324% | 6.384% | +3.060 |
| Correct XOR | 78.943% | 84.017% | +5.074 |

The increase in simultaneous errors contributes 6.120 points, outweighing the deterioration in $B$. The corresponding learned downstream policy gained 5.070 points. The comparison spans 192 matched splits with repeated images. It holds label count fixed while changing the number of distinct training images. A separate direct nearest-neighbor predictor of the target scored 91.84%.

### The sign can reverse

For input $x$ and Boolean readout $g$, let $d_x(S)$ indicate whether flipping coordinates $S$ changes the answer. Conditional on $x$, the error probability is $\sum_S d_x(S)P(S\mid x)$ for the exact error set $S$. With two fixed conditional marginals, the coefficient of joint error in accuracy is

$$
d_x(\{A\})+d_x(\{B\})-d_x(\{A,B\}).
$$

It is $+2$ for XOR. For AND it is $-1$ at input $00$ and $+1$ elsewhere. A proposal score based only on improving one marginal can therefore select changes that reduce task accuracy. Sections 23–25 return to this difficulty when hundreds of votes jointly determine an action.

*Evidence.* R1, digit confusion matrices and the independently reconstructed fixed-readout identity. The results describe this label construction and these splits.

<!-- page -->

<!-- part III   /   TRIAD -->

## 10. Which system is being evaluated?

Triad originally separated the learning of binary features, the rules interpreting them and the decisions that change the system. The implementations now differ substantially. We use the name for the research program and specify the mechanism in each comparison.

| Implementation | Learned quantities | Supplied structure |
|---|---|---|
| Primary | Action models, state splits, values | Test library, planner, update rules |
| Program search | Formulas and reusable outputs | Operators, input basis, scoring |
| Growing circuits | Graphs and output coefficients | Proposal grammar, fit procedure |
| Shared proposal policy | How to allocate local search | Search options and credit signal |
| League | Policies, tactical rules, search | Games, replay, opponents, scoring |

**Primary.** A 16-bit input feeds a separate model for each available action. In the fixed-capacity version each model has up to 96 ordinary Boolean gates, memory inputs and a separate recurrent mechanism. A planner estimates transitions and rewards. It can augment its lookup key with up to eight temporal tests from a library of 383. Episodic policy search is a distinct control path.

**Readout and reuse.** A gate computes a Boolean function. Its output may affect action values, serve as an input to a later gate, or do neither. An output coefficient is a fitted weight. A recurrent cell additionally updates private state. Disabling the readout, forbidding a gate as an input and deleting its definition are different interventions.

**Proposal policy.** Later experiments call this the inventor. A local controller proposes and fits changes. An advisor may rank them, choose an operator or select settings for the search. Sharing this advisor creates dependence among the controllers it teaches. At a transfer test we identify whether the advisor, local learner or both continue updating.

### Units of evidence

A checkpoint is a saved state. A branch starts from a copy and can learn independently thereafter. Matched comparisons use the same starting states and external randomness where specified. Once actions diverge, future observations may differ. We count a parent history once across repeated tests. We use percentage points (pp) for differences of rates and retain native units for reward, deliveries and compute. The experiments are exploratory.

*Evidence.* V3, R1–R5, F1–F9 and L1–L8 in the claim index. The terminology guide maps the archived implementation names to the terms used here.

<!-- page -->

<!-- part III   /   TRIAD -->

## 10.1. Does a particular state bit control action?

A courier sees its destination at pickup, then crosses a tunnel. At the fork the same input can call for opposite actions. A temporal test records which destination cue appeared most recently. It remains informative through arbitrarily many silent steps.

After 25,000 training steps on each of 24 seeds, we froze learning and exploration. Changing one bit at planner lookup altered the subsequent trajectory. The destination comparison occupied the first selected position in 17 runs, identified after training.

| Planner intervention | Mean deliveries in 5,000 decisions |
|---|---:|
| Intact | 998.7 |
| Invert first selected bit | 96.2 |
| Set first bit to zero | 115.8 |
| Invert second bit where present | 764.8 |

Inverting the cue comparison eliminated every delivery in the 17 selected runs. Inverting the second bit left their counts unchanged. A corrupted key can point to an unfamiliar state. A separate 12-seed training ablation reduced courier reward per decision from 0.1510 to −0.0647 without temporal splitting. On dock control, removing those splits left reward at 0.2830, while disabling the action models' reward corrections reduced it to 0.2366.

### Success by a different mechanism

On hidden-velocity CartPole, the full controller scored 486.94 steps, direct policy search 475.60 and a static variant 50.06 in a 12-seed panel. All full runs used direct control. They logged zero temporal splits, learned gates, registers or gate-driven action changes. Crediting this score to learned memory would misidentify the mechanism.

Likewise, a feature keyed to positive reward cannot distinguish progress when all observed step rewards are nonpositive. The earlier MountainCar and Acrobot comparison yielded fourteen ties and two wins for the flat baseline. A termination-based signal should be compared under matched time limits with the direct search path disabled.

> To attribute a result to a computation, show that the computation was present, that the policy read it, and what happened when access changed. A high score alone answers none of those questions.

*Evidence.* V3 intervention records and R1 control audit. The control studies use several panels with different training and evaluation protocols.

<!-- page -->

<!-- part III   /   TRIAD -->

## 10.2. What the controller knows about itself

A learner may need different information to select an action and to revise its policy. In an early implementation, two constructed histories yield the same current predictions and all 40 update diagnostics. They differ in how often one action encountered a prior input. The same new batch then favors different updates.

| History | Retain evidence | Use new batch | Discount old evidence |
|---|---:|---:|---:|
| Left | 1.0 | 0.6 | 0.6 |
| Right | 0.6 | 0.6 | 1.0 |

Testing 27 instructions produced only the three distinct payoff columns shown. Under an equal prior, any policy using those diagnostics has expected payoff at most 0.8. A bit identifying which history occurred raises it to 1.0. This is an existence example with an engineered payoff.

### Metacognition as a control decision

A workshop scheduler learned to use a bit that recorded whether its previous action was to search. We changed that bit only at lookup, then allowed the ensuing choices to change the workshop. In the guarded intervention both keys had prior evidence for every action. One trained scheduler faced 600 new sites at three planning speeds.

| Lookup | Searches | Orders filled out of 21,600 | Waiting slots |
|---|---:|---:|---:|
| Intact | 667 | 18,508 | 4,280 |
| Guarded reset | 1,666 | 18,425 | 6,500 |
| Unconditional reset | 1,840 | 18,410 | 6,953 |

The bit had a large effect on search frequency and a smaller effect on deliveries. The sites measure sensitivity of one trained scheduler. Estimating how often training discovers that bit requires new training runs.

In a freight study, two controllers on each network had different local histories. Swapping their schedules preserved total operations and cost. Using each controller's own schedule added 8.48, 8.81, 7.65 and 3.64 deliveries per copy across four network families, with 576 pairs per family and 24 fitted units. A repair-first rule gained another 3.73 on familiar networks. History-dependent allocation mattered even though a simpler schedule performed better.

*Evidence.* V3, earlier access example, workshop intervention and freight pairs. The fault detector was engineered. These tests concern resource allocation from internal evidence.

<!-- page -->

<!-- part IV   /   LEARNING AND REUSE -->

## 11. Earlier lessons can change the search cost

Let lesson $X$ teach the XOR or AND of two inputs. Lesson $Y$ combines that result with a third input by XOR. The final task adds a fourth input, again by XOR, with possible output inversions. A missing lesson is replaced by a distractor of equal duration. The extended controller searches pairs of current bits, supplied running parities and stored program outputs.

We score all 80 decisions while the learner adapts. Each of 96 matched seeds contributes the average of two logic families. Time is the first completion of a window with at least 19 correct responses out of 20, capped at 80.

| Prior experience | Next 80 correct | Capped time | Last 40 correct |
|---|---:|---:|---:|
| Neither lesson | 50.16% | 80.00 | 50.39% |
| $X$ only | 50.61% | 79.68 | 51.11% |
| $Y$ only | 50.75% | 79.49 | 51.11% |
| $X$ then $Y$ | 87.17% | 37.48 | 99.84% |
| $Y$ then $X$ | 51.16% | 79.27 | 51.74% |

Write $z_{ij}$ for next-task accuracy with the two lessons present or absent in the prescribed order. The interaction is

$$
C=\mathbb E[z_{11}-z_{10}-z_{01}+z_{00}].
$$

Here $C=35.97$ pp. If two standalone solutions could only be selected and each weakly improved the baseline on every draw, we would have $z_{11}=\max(z_{10},z_{01})$. Then $C=-\mathbb E[\min(z_{10},z_{01})-z_{00}]\le0$. The observed contrast excludes this limited model. It leaves open many forms of combination and search.

### Which component delivered the gain?

Unextended Primary reached 50.17% after the ordered lessons. The extension still reached 87.17% when imports of native gate proposals were disabled. Transplanting the sequentially acquired programs into a neutral recipient gave 86.81%. Combining two separately trained lists gave 50.95%. Limited access and crowding can affect that last comparison.

*Evidence.* V3, ordered-lesson tables. The follow-up on the next page changes the search procedure. Its zero-budget row is a different baseline.

<!-- page -->

<!-- part IV   /   INDEPENDENT REVIEW -->

## 11.1. Search can substitute for a prerequisite

The independent follow-up adds a search over three- and four-input templates to a specialist that already searches pairs and reuses earlier solutions. After 14 uncommitted steps it scans up to $B$ additional templates per eligible step. The scan tries smaller formulas first. The same 96 seeds and two families were used across budgets.

<!-- figure budget -->

<!-- text table -->

| Template limit | Interaction, pp | Lower, pp | Upper, pp |
| --- | ---: | ---: | ---: |
| 0 | +43.24 | +41.94 | +44.54 |
| 30 | +37.21 | +34.71 | +39.72 |
| 100 | +27.79 | +24.75 | +30.82 |
| 200 | +13.22 | +10.41 | +16.02 |
| 300 | +2.81 | +0.98 | +4.65 |
| 500 | +0.51 | -0.53 | +1.56 |
| 1000 | -0.31 | -0.91 | +0.30 |
| 3000 | -0.22 | -0.74 | +0.30 |
| 5000 | -0.41 | -0.89 | +0.07 |
| 10000 | -0.10 | -0.57 | +0.37 |
| 30000 | -0.11 | -0.47 | +0.25 |

<!-- end table -->

*Figure 3. Interaction between lessons.* Bars are pointwise normal intervals of 1.96 standard errors across seed means. Budgets are equally spaced categories. The comparison includes all eleven tested settings.

| Budget $B$ | $Y$ only | $XY$ | Interaction, pp | Templates tried, $Y$ vs $XY$ |
|---:|---:|---:|---:|---:|
| 0 | 51.06% | 94.51% | +43.24 | 0 vs 0 |
| 100 | 66.42% | 94.51% | +27.79 | 11,042 vs 1,159 |
| 300 | 91.39% | 94.51% | +2.81 | 14,327 vs 3,478 |
| 500 | 93.84% | 94.51% | +0.51 | 16,211 vs 5,797 |
| 1,000 | 94.50% | 94.51% | −0.31 | 23,318 vs 11,594 |

At 500 the interaction interval spans −0.53 to +1.56 pp. The apparent transition depends on the enumeration order, delay and restart rule. The final column counts new templates over the trajectory. It excludes other computations.

### A second benefit remains

In a separate broad-search experiment, the interaction was −0.21 pp. With the archive available, $Y$ alone raised first-20 accuracy from 52.76% to 77.63%. Subtract the same $Y$ effect without archive access. The difference is +7.08 pp over 80 decisions and 11.52 fewer decisions to criterion. All 96 paired seed means favor access on both measures. Both histories reached 100% on the last 40 decisions. Earlier learning saved work even when it was unnecessary for final success.

*Evidence.* I1 and R1. The new analysis reproduces all 12,672 budget rows and computes the archive interaction by seed from the original traces.

<!-- page -->

<!-- part IV   /   LEARNING AND REUSE -->

## 12. What a chance-level learner acquired

Seven hidden features each XOR two sensor or memory bits. For the first 96 decisions the target is their joint parity. Each action yields a reward and an auxiliary symbol. The action and reward reveal the true parity. Together, the parity and symbol uniquely encode the seven feature values. The learner is given no decoding table.

A discovery procedure starts with 2,480 candidate gates over 32 supplied bits. Whenever two histories give the same complete report, every true constituent must agree on them. The procedure rejects candidates that violate this constraint and requires repeated evidence before use. Several formulas can still agree on all observed examples.

### Withhold one learned output

Across 128 trials, first-task accuracy was 49.81%. The seven planted features were all available in every run, with exactly seven in 123 runs. The next task combines one required output with a new input. Each intervention below changes a specified part of discovery, retrieval or use.

| Intervention | Next 80 correct |
|---|---:|
| Direct access to the archive | 86.99% |
| Hide the required output at the change | 49.68% |
| Hide another output | 87.01% |
| Route the proposal through a second Primary | 73.12% |
| Limit the number of readable outputs | 60.28% |
| Hide running parity inputs during discovery | 59.07% |
| Replace auxiliary labels by random labels | 49.82% |
| Supply only reward | 49.82% |

With access, the first 20 decisions averaged 51.41% correct, the last 40 averaged 99.94%. This is improved acquisition of a new use. There is little sign of immediate mastery.

### What the intervention establishes

The experimenter knew which output to hide. Another equivalent computation could remain stored elsewhere. The comparison isolates access to a particular representation under this search method. The auxiliary report is highly informative, and the grammar is well matched to the generator. It would be misleading to describe this result as discovering the seven features from scalar reinforcement alone.

*Evidence.* V3, seven-feature study in the common-input data. R1 adds the routing and feature-access comparisons. Each percentage averages the corresponding matched treatment.

<!-- page -->

<!-- part IV   /   INDEPENDENT REVIEW -->

## 12.1. Redundancy helps until a report is wrong

Encoding $(A,B)$ as $(A\oplus B,B)$ preserves the pair, but recovering $A$ now requires reading both positions. Invertible recoding can change the cost of feature selection. A hierarchical experiment exposed 14 shuffled and polarity-reversed output bits from successive layers of 8, 4 and 2 gates. The learner searched all 16,383 nonempty subsets of the report.

With a fixed prefix of 256 reports, the search recovered every planted gate in 126 of 128 runs. With variable prefixes of 268–367, it recovered all gates in 96 of 96 runs and only those gates in 51. Next-task accuracy was 86.93% for XOR and 86.88% for mixed logic. Permuting complete report values preserved equality but reduced performance to 49.87% and 49.27%. An exponential search and a preference for coarser projections were supplied.

### Independent reconstruction with corrupted reports

A separate generator encodes eight latent bits by a random bijection and adds four and two coarser bits. A subset of the fourteen positions must jointly explain $g$ target bits. Success below means selecting exactly the original eight positions. Each entry uses 256 examples per world.

| Condition | Exact consistency | Penalized fit |
|---|---:|---:|
| One target, clean | 44.5% | 35% |
| Eight targets, clean | 100% | 100% |
| Eight plus an unrelated coin | 0% | 99% |
| Eight, 1% replaced reports | 18.5% | 100% |
| Eight, 5% replaced reports | Untested | 100% |

With 1,024 examples and 1% corruption the exact eight-target procedure fell to zero. More data exposed contradictions. The tolerant score charges one bit per output per observed cell, $\log_2 n$ per minority-label exception and a small input-count penalty. It is a model-selection heuristic. It does not specify a complete lossless code.

The two columns use 200 and 100 generated worlds respectively. A valid predictor may use a different subset. These are marginal recovery rates for a new generator, so they cannot be read as paired changes to the original Triad learner.

*Evidence.* I2. Both projection tables were regenerated from the supplied C++ programs. The evidence separates validity over all 256 latent inputs from exact recovery of the planted subset.


<!-- page -->

<!-- part IV   /   LEARNING AND REUSE -->

## 13. Relearning a rule and composing with it

In 48 staged histories, a learner first built two pairs of delayed sensor readings. It also formed a triple from the first pair and another reading. Its later five-input action rule used both pairs but bypassed the triple. After the fifth acquisition, the learner's current behavior supplied little reason to retain the triple.

We varied what remained of that computation, matched pending feedback and tested two future demands. One asked for the old triple. The other required combining the triple with a new input. Success required two consecutive 512-step blocks at or above 80% accuracy.

| Record retained | New combination solved | Mean steps on exact return |
|---|---:|---:|
| Full | 48 / 48 | 1,621 |
| Triple removed | 0 / 48 | 2,229 |
| Wrong delay | 1 / 48 | 2,283 |
| Operand only, 24 bits | 48 / 48 | 2,197 |
| Executable rule, 32 bits | 48 / 48 | 1,621 |

Every condition eventually solved the exact return. All also solved a separate combination based on the earlier pair. None solved a control involving four unrelated readings.

### What the two records buy

The smaller record contains two operand addresses and a truth table. A later computation can take its output as an input. The learner cannot use it to choose an action directly. The larger record also preserves timing and bias and can be executed as a policy. Both assume an existing address space and working memory.

Retaining an intermediate computation changed the feasibility of a new composition under the tested budget. Executability also changed the speed of reacquisition. The extra eight bits, the specific information they contain and permission to act were varied together. A clean test of the permission alone would keep every stored bit identical and change the allowed calls.

> A feature with no current effect on the chosen action may be the only affordable input to a later computation. Measuring only current action loss can undervalue retention.

*Evidence.* V3 recovery interventions and R1. The experimenter chose the deletion time and the inactive definition. These results do not establish that a learner can select the right definition to keep.

<!-- page -->

<!-- part IV   /   LEARNING AND REUSE -->

## 13.1. Lifetime effects require a control for age

Eight independently initialized Primary controllers, seeds 501–508, each completed 48 cycles through six task families in shuffled order. The 2,304 blocks contain 8,376,951 live decisions, excluding partner actions, decoding replays and test branches. No task identifier accompanied the changes.

The six action models each had 96 ordinary gate slots. By cycle nine all 576 were occupied in every controller. Over the final 7,061,707 decisions after the last ordinary structural changes, there were no insertions or evictions. Existing gates entered readout dependency graphs in 1,914 of 1,943 later blocks. Which features were read continued to change.

Removing eight eligible leaves per model at cycle twelve allowed 1,996 insertions and 1,867 evictions over the next two cycles. Whole-block utility improved in three of six families. Deletion changed both available space and usable functions. The study does not identify the advantage of a learned graph over a matched bank of fixed random features.

### How much did older learners learn?

At sixteen nonzero ages, each controller was copied to two unfamiliar tasks. In **last cue**, it reports the last binary cue through silence. In **parity**, it predicts the XOR of two of three displayed bits. Each task can invert the correct response. The learners keep adapting through 2,048 decisions. The early score covers the first 256.

| Carried minus control, pp | Early vs fresh | Early vs age-matched | Full vs fresh | Full vs age-matched |
|---|---:|---:|---:|---:|
| Last cue | −0.89 | −5.43 | +2.91 | −3.60 |
| Parity | −3.52 | +1.46 | −0.69 | −1.77 |

A fresh controller uses its initial exploration schedule. The age-matched control copies the step counter, two random streams, first reward and steady-reward count into a blank controller. The sign of the full last-cue contrast changes with this choice. We average ages within controller first. The same seed-specific input streams recur across ages.

The original comparison shows a transfer cost under these conditions. Which component caused it remains open. A reset of an entire action model simultaneously removes gates, recurrent definitions, local history and confidence estimates.

*Evidence.* V3 lifetime and paired transfer tables. The independent review had checkpoints for cycles 12 and 48. Its fresh input streams form a separate test.

<!-- page -->

<!-- part IV   /   INDEPENDENT REVIEW -->

## 13.2. Which memory interfered?

The independent reviewer branched each of the eight histories at both saved ages. Every treatment faced 24 fresh sequences per task and age. The means below give each parent equal weight. On both tasks, all eight parent averages favored the age-matched control over carrying everything.

<!-- figure transfer -->

<!-- text table -->

| Treatment | Last cue | Parity |
| --- | ---: | ---: |
| All state retained | 86.55% | 86.93% |
| Reset action models | 87.05% | 87.69% |
| Add backoff | 88.51% | 90.21% |
| Reset planner and keys | 91.26% | 90.05% |
| Age-matched control | 92.25% | 90.11% |

<!-- end table -->

*Figure 4. Accuracy over 2,048 decisions.* Resetting the action models includes their evidence. Resetting the planner clears the transition table, replay buffer and history-dependent key splits. The two edits retain different parts of the earlier learner.

For last cue, the shortfall against the age-matched control was 5.69 pp (paired standard error 0.93). Clearing the planner and keys reduced it to 0.99 pp. For parity the corresponding shortfalls were 3.18 and 0.06 pp. Clearing the action models alone left shortfalls of 5.19 and 2.42 pp.

### Sparse estimates and backoff

A planner can split one input into several history-dependent keys. For an untried action under a split key, the reviewer allowed the controller to use a more populated estimate for the same unsplit input. This **backoff** gained 1.96 pp on last cue and 3.28 pp on parity. Seven of eight parent means improved in each task.

The reviewer also reassigned input markers so that no test word appeared in the stored table. Carried accuracy still trailed the age-matched control by 3.97 pp on last cue and 1.03 pp on parity. Artificially reducing the frequency of useful planning updates in the age-matched control moved its scores by −0.01 and +1.64 pp on these relabeled streams. Direct key collisions and diluted planning each leave part of the pattern unexplained.

The data implicate the retained planner estimates, their indexing and their effect on later learning. Clearing every retained component reproduced the age control. This checks the intervention code. It does not separate additive causes.

*Evidence.* I3. The audit retains every treatment, both time windows, all eight parent means and the denominators. Recency and relation are the archived task names.

<!-- page -->

<!-- part IV   /   INDEPENDENT REVIEW -->

## 13.3. Learned state and learning capacity

A separate experiment used the eight cycle-48 checkpoints and four new last-cue sequences per parent. The mature learner can change its recurrent state during the test. Clearing the initial contents and disabling the mechanism therefore answer different questions.

| Intervention | Full last-cue accuracy |
|---|---:|
| Keep the mature learner | 87.79% |
| Clear recurrent state and allow learning | 87.32% |
| Disable recurrent learning and readout | 67.55% |
| Reset active readouts and retain ordinary gates | 88.64% |
| Same readout reset, remove gates and prevent regrowth | 88.16% |
| Clear planner data and split keys | 91.79% |

Disabling recurrence cost 20.23 pp using unrounded values. All eight parents lost accuracy. Clearing and relearning cost 0.47 pp. Removing the ordinary gates after a readout reset cost 0.48 pp, with five losses, two gains and a tie. Neither small change establishes equivalence. The interventions leave earlier contributions to the training history in place.

### Familiar tasks use different evidence

On six fresh instances per parent at cycle 48, the independent reviewer measured early utility on familiar tasks. The contrast reverses direction. Each cell below uses its own task's reward scale, averaged over the first 256 scored opportunities.

| Task | Carry all | Age control | Age control with fewer backups | Reset action models only |
|---|---:|---:|---:|---:|
| Cache | 0.040 | −0.054 | −0.043 | 0.043 |
| Diagnosis | 0.080 | −0.069 | −0.013 | 0.087 |

Reducing useful planning updates on the age control narrows the gap, particularly for diagnosis. Keeping the planner while resetting the action models preserves the advantage. A separate local comparison clearing the planner while retaining its split keys hurt all eight parents on both tasks.

These observations counsel against indiscriminate resets. A transition estimate useful for familiar inputs can interfere when the target changes. The storage that supports fast relearning may differ from the state that makes a trained controller competent immediately.

*Evidence.* R1 and I3. The independent familiar-task panel covers five families and omits compression. Its utility differences are in native units, separate from percentage-point changes in accuracy.

<!-- page -->

<!-- part V   /   TRANSFER -->

## 14. Matching an old rule to new inputs

A stored formula refers to particular sensor positions. In the courier study, transferring a temporal test from 16 donors increased mean deliveries from 222.22 to 309.35 over 2,048 recipient decisions with stable sensors. Moving the cues removed the benefit. Across 128 new seed groups with fully permuted positions, a supplied matcher used 128 paid observations before installation.

| Method | Mean deliveries |
|---|---:|
| No donor | 226.09 |
| Copy old test identifier | 219.58 |
| Best local reward split | 282.54 |
| Match inputs using donor statistics | 297.12 |
| Give the true cue pair | 307.63 |

In a separate 64-history stream of 16 sites, guarded access to a growing archive yielded 3,453 deliveries, versus 3,477 with just the latest credible example and 3,377 with local selection. The adapter detected changes and restarted the local controller. Donor training is outside these recipient budgets.

### From supplied matching to online search

In a two-cue confirmation, an adapter knew a boundary and sought two changing inputs. Restoring both orientations of a learned rule on the new inputs raised first-256 accuracy from 64.67% to 76.09%. Restoring them on the old inputs left 64.67%. Scrambling the transition tables gave 65.86%.

A harder version ran four plausible cue pairs at once, without change signals. A supplied trigger used recent errors to initiate reassignment. Across two panels, reusing a learned rule scored 74.60% early, versus 75.23% for broad search. The mean number of rule-and-input combinations tested fell from 492,540 to 6,473. The dedicated latch specialist reached 97.91%. The reduction in candidate count does not imply a 76-fold runtime improvement.

When the update rule also changed, trying verified rules before reopening broad search yielded 93.64% over the scored stream, versus 93.67% with broad search and 87.55% with the first rule alone. Adaptive search tested 325,533 combinations versus 793,590. All panels reuse the same eight parents.

*Evidence.* V3 courier transfer, R1 moved cues and R2 autonomous reassignment. The task family, Boolean rule space and error trigger are supplied.

<!-- page -->

<!-- part V   /   TRANSFER -->

## 14.1. The cost of solving a task too early

Four streams independently issue set, clear or hold events. The learner encounters four single-stream objectives, six pairwise parities and four triple parities. It sees a 16-bit observation and the signed reward of its chosen action. An extension searches Boolean functions of two already learned outputs.

Let the stored values be $A,B,C$. A learner that has formed $A\oplus B$ can combine that output with $C$. A depth restriction allows only first-level memory cells as operands. Each branch receives the same early sequence and has the same action history through the pair tasks.

| Available operands | Pairs | Triples | Triples on new sequences |
|---|---:|---:|---:|
| First-level cells only | 90.34% | 52.39% | 51.81% |
| Include earlier combinations | 90.34% | 90.87% | 90.35% |

All eight parent histories improved on triples. New sequences and task orders test the same parents again. They do not create additional independent histories.

### An intervention on temporary predictions

Another extension scored temporary input assignments using the previous 24 outcomes. It raised early accuracy on the three later single-stream tasks from 74.53% to 86.74%. The average number of installed direct candidates fell from 22.75 to 9.13. When combinations were needed, fewer intermediates were available.

| Policy | Pair and triple tasks | New sequences |
|---|---:|---:|
| Hierarchy alone | 90.55% | 90.34% |
| Allow temporary assignments | 65.93% | 65.43% |
| Also store successful assignments | 92.08% | 90.93% |
| Check only stored cells on the fast path | 92.18% | 92.25% |

The storage rule was added after the interference appeared. Restricting rapid evaluation to stored cells also worked. A separate retirement experiment found only a 0.15 pp full-stream gain for ranking by credit and recency over random eligible removal, with four wins and four losses.

Fast predictions can remove the error signal that would have triggered construction. The paired interventions support this mechanism in a curriculum deliberately built from composable parts.

*Evidence.* R3. Pair and triple scores weight task intervals equally within parent. The combined column averages six pairs and four triples with equal weight on each of the ten tasks.

<!-- page -->

<!-- part V   /   TRANSFER -->

## 15. Retention under a capacity limit

The eight mature controllers entered a continuous stream of production scheduling, paid views of handwritten digits, balancing with hidden velocity, and compression of prose and code. Each made 147,456 decisions across twelve visits. The second round perturbed the tasks. The third restored earlier regimes with new schedules. No controller received task names or boundaries.

Across the eight controllers all 864 initial recurrent slots were occupied by the end of the second environment. Of 208 original composed cells, 57 survived the first round and 22 survived the third. An external routing test then required keeping track of intermittent switches to select a path for an expiring job.

### Swap the stored state

Restoring the earlier recurrent subsystem in the post-tour controller raised three-switch route accuracy from 69.17% to 89.62%. The reverse transplant reduced the earlier controller from 89.83% to 68.79%. This locates a loss in the recurrent subsystem. It does not establish a need for a special consolidation algorithm.

### Change the storage budget

Matched branches began from the same parent states. One set enlarged recurrent capacity at fixed multiples. Another allowed accepted proposals to increase both gate and cell counts within the simulator's limits.

| Recurrent capacity per controller | Three switches | Four switches |
|---|---:|---:|
| 108 slots | 69.17% | 72.38% |
| 432 slots | 89.68% | 88.38% |
| 1,728 slots | 89.48% | 88.44% |
| 6,912 slots | 89.57% | 88.51% |
| Growth of both kinds | 89.45% | 88.45% |

The fourfold increase already recovered the observed routing benefit. Allowing both kinds of growth produced an average of 2,039.5 recurrent cells and 1,545 ordinary gates. Search expanded from roughly 220 million to 1.88 billion candidate evaluations between rounds one and three. Greater capacity also changed which candidates could be formed.

Preserving the familiar route is a narrower result than accumulating broadly reusable skills. The next experiment changes the input code while retaining the task structure.

*Evidence.* R4–R5. The three-switch phase spans 8,192 decisions. The subsequent four-switch phase spans 4,096. The same parent counts apply throughout.

<!-- page -->

<!-- part V   /   TRANSFER -->

## 15.1. What survived sensor rewiring?

Four switches each emit one of two reports. The correct path depends on the parity of three recent switch values and a polarity that can change. A permutation broke every original sensor pair. With familiar wiring the growing controllers scored 89.45% on the three-switch phase. After rewiring they scored 53.35%.

An external adapter exploited the fact that complementary signals from the same switch do not co-occur. It estimated a pairing without reward labels, then supplied paired inputs. It recovered 88.99% versus 53.97% for a scrambled control. On a fresh schedule the corresponding paired and unadapted scores were 89.22% and 55.65%.

### Could the evolving controller do this unaided?

<!-- figure growth -->

<!-- text table -->

| Visit | Sensor pairing | Accuracy |
| --- | ---: | ---: |
| 1 | B | 53.35% |
| 2 | B | 53.97% |
| 3 | B | 55.66% |
| 5 | B | 78.00% |
| 8 | B | 88.80% |
| 13 | B | 88.77% |
| 13 | C | 55.00% |

<!-- end table -->

*Figure 5. Routing accuracy without the external matcher.* The same eight controllers continued across visits. Lines connect routing visits only. Other tasks occupied intervening visits. The orange point is a matched test on a different pairing, starting from the same pre-return checkpoint.

Three attempts with wiring B reached only 55.66%. After a selector task using the same underlying signals, routing reached 78.00%. Following a production task and further experience it reached 88.80%. At the return after four unrelated visits, B scored 88.77%. Moving entire pairs gave 88.90%. Breaking them again with wiring C gave 55.00%.

The circuits contain a traceable connection between tasks. At visit eight, 16,897 of 26,710 reads of verified three- or four-switch formulas depended on a component learned in production. A read is evidence of execution. It can coincide with what another policy would have chosen. This count alone cannot assign the improvement to those components.

The experiment demonstrates reuse of particular relationships over time. Its strongest negative control is the new permutation. Learning one mapping did little to shorten the first encounter with another.

*Evidence.* R6–R7. The autonomous series contains 172,032 additional decisions per main controller. The external pairing algorithm and internal search have different prior assumptions and feedback.

<!-- page -->

<!-- part V   /   PREDICTION AND COMPUTE -->

## 16. Information loss and actual file size

A binary forecaster assigns probabilities $p_t$ to observed bits $b_t$. For $N$ bytes, the ideal sequential code length per byte is

$$
\ell=-\frac{1}{N}\sum_{t=1}^{8N}\log_2 p_t(b_t\mid b_{<t}).
$$

This loss includes both ranking and probability calibration. It can worsen while the most likely choice becomes more accurate. A transmitted file additionally requires an agreed decoder, framing and any model state unavailable to the recipient.

### A small lossless benchmark

The original pilot used 1,024-byte synthetic inputs on seeds 101–108. Two hybrids adjusted a shared Krichevsky–Trofimov (KT) forecast. The means below count complete encoded bytes under the shared implementation. All saved examples decoded exactly.

| Source | Triad hybrid | Table hybrid | KT | zlib |
|---|---:|---:|---:|---:|
| Telemetry | 387.4 | 379.8 | 427.6 | 247.4 |
| JSON | 476.0 | 408.9 | 577.0 | 110.0 |
| Markdown | 500.4 | 428.6 | 582.6 | 110.9 |
| Drifting blocks | 808.0 | 696.0 | 918.5 | 155.9 |
| Shuffled telemetry | 472.0 | 479.9 | 427.6 | 511.1 |
| Noise | 1,259.6 | 1,253.8 | 1,096.0 | 1,035.0 |

Both hybrids improved on KT for the first four sources. The simpler table beat Triad on all four, and zlib exploited their repetition much more effectively. The comparison cannot isolate training set size as the cause of the gap.

In a separate test of the eight continuing controllers, the telemetry payload averaged 415.75 bytes with prior experience and 363.50 bytes from a fresh start. All eight favored fresh. Sending the mature checkpoint with the header and payload would cost about 1.06 MB.

### A communication control

In a relay task, either source bit could be side information for the receiver. A parity message suffices to recover the other. Two selected lineages attained the 1.5-bit optimum under the supplied prefix vocabulary. Across sixteen final senders, three implemented parity, matching a four-entry table baseline.

*Evidence.* V3 pilot bytes, checkpoint costs and relay tables. The later text studies report conditional log loss, with no claim that a receiver can reconstruct the model free of charge.

<!-- page -->

<!-- part V   /   PREDICTION AND COMPUTE -->

## 16.1. Longer contexts and calibration

A Primary learner sees the previous byte and the revealed prefix of the next byte. Its six actions quote probabilities 0.05, 0.20, 0.40, 0.60, 0.80 and 0.95. Evaluation supplies the true next prefix regardless of the prediction. This is teacher-forced bit prediction.

On CPython text, one growing learner reached 15,907 gates and recurrent cells at 128 KiB. Held-out loss was 5.22 bits per byte at 16 KiB and 5.23 at 128 KiB. A count estimator with the same short input and probability grid reached 4.20 at 128 KiB. The apparent 112-to-120 KiB jump from 5.84 to 5.12 mostly disappeared when gates were muted at both endpoints. A recovery from a bad readout can look like a sudden new capability.

### An observational association can mislead the planner

An action chosen from context can predict the next character even when it has no effect on the text. The revised learner uses randomized exploration decisions to calibrate how much weight to place on the action-dependent continuation estimate. It also changes the forecast baseline, adds context memory and reweights readouts.

| Policy, three parents | Online | Frozen | Frozen after return |
|---|---:|---:|---:|
| Original | 5.625 | 5.168 | 5.268 |
| Adaptive search and successor forecasts | 4.719 | 5.182 | 5.846 |
| Add context memory | 4.249 | 4.537 | 4.778 |
| Also revise calibration | 3.680 | 3.964 | 4.211 |

Each parent had seen 64 KiB. Branches continued for 32 KiB, visited twelve nontext blocks and returned for another 8 KiB of text. The frozen probe used an 8 KiB manual excerpt. The complete change raised greedy exact-byte accuracy from 17.1% to 40.8%. The last row changes two calibration choices simultaneously.

Transfer to control was weak. Both original and revised controllers fell more often than random actions in the balancing study. The new result is better prediction on these text tests. It provides little evidence of a generally improved control policy.

*Evidence.* P1–P2. Different corpora, context rules and probe offsets prevent direct comparisons to the later TinyStories results.

<!-- page -->

<!-- part V   /   PREDICTION AND COMPUTE -->

## 16.2. What scaled and what changed

A profile of the 128 KiB text checkpoint attributed 56.68% of runtime to matching two-input gates and 1.28% to forward and recurrent propagation. Skipping redundant comparisons and reusing storage accelerated training by 5.86 times across five checkpoints. The tested actions and saved states matched exactly.

A separate TinyStories timing fork processed the next 16 KiB from a common starting state. A behavior-preserving patch gave 1.28 times the throughput on a separate 4 KiB test. A different passive-stream algorithm batched 64 observations and changed training. Median rates rose from 832 bytes/s to 116,373 on one core and 143,474 on four. Including one in-memory snapshot reduced the last rate to 56,657 bytes/s. The 5.86-fold and 1.28-fold results preserve the tested behavior. The larger passive-stream gain includes an algorithm change.

### Quality as the passive-stream model grew

| Additional training | Gates | Contexts | Bits/byte | Muted | Exact byte |
|---|---:|---:|---:|---:|---:|
| 16 KiB | 8,582 | 102,745 | 3.014 | 2.974 | 56.38% |
| 1 MiB | 9,374 | 292,702 | 2.167 | 2.161 | 64.51% |
| 4 MiB | 11,624 | 498,641 | 2.007 | 1.992 | 66.11% |
| 8 MiB | 14,373 | 636,834 | 2.065 | 1.926 | 66.59% |

Muting removes the current gate contribution. Earlier updates to the table remain. In contrast, training without gate signals gave 2.337 bits/byte at 1 MiB, versus 2.175 with inherited gates frozen structurally and 2.167 with growth. The training path and the final readout have different effects. Greedy generation collapsed to a repeated phrase on all eight prompts at 8 MiB.

From the larger checkpoint, batching global calibration updates every 512 bytes raised throughput on the next MiB from 66,264 to 165,113 bytes/s. Validation losses were 2.085 and 2.083 on a different region. These are single timings on four CPU threads. Neither distributed training nor a completed gigabyte run was demonstrated.

*Evidence.* P3–P5. Throughput depends on hardware and serialization. The review preserves the 8 MiB checkpoint and the four-thread comparisons in the full source edition.


<!-- page -->

<!-- part VI   /   LEARNED SEARCH -->

## 17. Improving a proposal or improving a policy?

The later controllers grow a Boolean circuit and fit weights on its outputs. A proposal can add one gate or a composition of two gates. A local search ranks candidates and checks the winner on later evidence. A separate learned policy can advise which proposals deserve a full fit. Every stage can remove an apparent advantage seen earlier.

### Flight under matched search

A simulated glider issues four commands before crossing each opening. The signed reward depends on distance from the opening. A learned scorer ranked proposed wirings on later courses. Its choices passed the useful-candidate threshold 33.46% of the time versus 27.23% unguided. A heuristic based on individual operand strength reached 36.66%.

A separate 32-seed replication used 786,432 actions per learner over six terrain stages. Each update used 128 candidate fits. The table reports passage on held-out routes. The first protocol shared the logged trips. In the second, learners influenced their own future observations.

| Search and fitting data | Identical trips | Live steering |
|---|---:|---:|
| Uniform search, latest batch | 73.97% | 81.28% |
| Uniform, plus up to three earlier batches | 79.87% | 85.70% |
| Learned priorities with replay | 79.92% | 85.73% |
| Shuffled training labels with replay | 80.21% | 85.81% |

Replay gained 4.43 pp in live steering, with a paired 95% interval of 3.70 to 5.20. Learned priorities added 0.02 pp over replay using unrounded values, with interval −0.31 to +0.35. This experiment favors reuse of data. A larger proportion of promising proposals did not ensure a better steering policy.

### Fitting existing outputs

In a later continuous six-stage study, subtracting an action-independent reward baseline and jointly readjusting existing coefficients before the next search raised average success from 72.17% to 79.92% with replay and 128 fits. All 32 paired histories improved. The intervention combines centering and refitting. How effectively the reader uses its existing features can change the apparent value of adding more.

*Evidence.* F1–F2. The glider and the six-stage histories use distinct task streams. The paired percentages refer to frozen evaluation policies at the specified checkpoints.

<!-- page -->

<!-- part VI   /   LEARNED SEARCH -->

## 17.1. Memory after the weights are erased

If a learned circuit supports faster reacquisition after every old output weight is zeroed, it retains information useful for learning even when its previous action scores are unavailable. A six-stage sequence included two return tasks, parcel sorting and brief-cue flight. In 64 histories, the saved graph could refit its available output coefficients but could create no gates.

| On the two returns | After 8 updates | After 32 updates |
|---|---:|---:|
| Fresh learner with growth | 60.25% | 82.16% |
| Old graph, weights reset, no growth | 79.34% | 80.41% |
| Old graph and weights, no growth | 79.24% | 80.33% |
| Retain and continue growing | 81.14% | 86.77% |

The zero-weight branch led fresh by 19.09 pp after eight updates (95% interval 16.64 to 21.60). At 32 updates it trailed by 1.75 pp (−3.51 to +0.06). Comparing at only one horizon would give an incomplete picture of the retained computation.

### A crossed test of the sensor code

In 64 new histories, the first encounter used either the original code A or a random permutation B. At return the learner received either code after its coefficients were reset and growth was disabled. The permutation applied to both current sensors and their history channels. This table averages the four evaluation checkpoints, unlike the single horizons above.

| First encounter | Return with A | Return with B |
|---|---:|---:|
| A | 80.53% | 47.14% |
| B | 62.84% | 80.06% |

The average of matching cells was 80.29% versus 54.99% for crossed cells, a 25.31 pp contrast [23.90, 26.69]. This cancels additive advantages of either sensor code at either encounter. Intervening tasks used A, which can contribute to the asymmetric off-diagonal cells.

The retained resource includes both circuit definitions and which outputs are available for refitting. These tests localize a useful dependence on experience without identifying a minimal subgraph or showing an advantage over every size-matched random representation.

*Evidence.* F2. The audit reconstructs both the endpoint comparisons and the crossed average. The full table of controls includes frozen, scrambled and growth-enabled alternatives.

<!-- page -->

<!-- part VI   /   LEARNED SEARCH -->

## 18. Assigning credit to a discrete edit

A proposal competes with a specific alternative. If the best candidate is withheld, the learner may install its runner-up. Removing all opportunity to edit is a different control. Let $J_h(e)$ and $J_h(b)$ be expected success $h$ updates after trying the leading or backup proposal under the same continuation rule. Each proposal can fail validation.

A randomized choice tries $e$ with probability $p\in(0,1)$. Conditional on the pre-decision history, its expected return is $pJ_h(e)+(1-p)J_h(b)$. The derivative with respect to this one mixing probability is $J_h(e)-J_h(b)$.

### A single observed continuation

Let $A$ indicate selection of $e$, $Y_h$ be the observed success and $c$ a baseline independent of the randomized selection given the pre-decision information. The estimator

$$
\widehat\Delta_h=\left(\frac{A}{p}-\frac{1-A}{1-p}\right)(Y_h-c)
$$

has conditional expectation $J_h(e)-J_h(b)$. The two baseline terms cancel by conditioning on $A$. This is inverse-probability weighting with a control variate [8]. The calculation concerns the current choice under the specified future policy. It does not recover the outcome of an entire unobserved training trajectory.

| Horizon | Top minus backup, pp | Paired 95% interval |
|---|---:|---:|
| At installation | +1.25 | +0.85 to +1.67 |
| Four updates later | +0.76 | +0.35 to +1.18 |
| Twelve updates later | +0.14 | −0.17 to +0.46 |

Each of 512 learners received twelve scheduled trials. The selection was a fair coin. Both proposals failed in some trials, giving a known zero contribution. The denominator stays at 6,144 slots. The baseline uses other learners at the same slot, and intervals resample whole learners. The shared advisor was disconnected.

Delayed credit has a signal-to-noise problem. In a separate masking calculation, the mean four-update reuse effect was +0.49 pp. The centered estimator recovered that mean but its root mean square error across masks was 1.04 pp. An unbiased label can be too noisy for reliable ranking.

*Evidence.* F3. All three point estimates are reconstructed from the observed assignments and outcomes. The intervals come from the supplied whole-learner bootstrap.

<!-- page -->

<!-- part VI   /   LEARNED SEARCH -->

## 19. Can one controller teach another to search?

A useful transferable object might be a rule for constructing local features. In one experiment an advisor trained on four gliders chose Boolean operators for a new sorter. Its input described the local operands. Each recipient kept its own addresses, wiring and action weights.

A batch contains eight candidate circuits. Rotating the advisor's eight proposed operators among them keeps the operation counts unchanged. On fixed batches the original assignments produced useful circuits 12.49% of the time versus 11.01% after rotation. In live training, correctly assigned operators yielded 56.73% versus 53.48% sorting success, a gain of 3.25 pp [0.88, 5.61] over 64 matched panels.

| Choice rule | Mean sorter success |
|---|---:|
| Random operator | 54.35% |
| Advisor trained on one glider | 57.73% |
| Four gliders | 56.73% |
| Sixteen gliders | 55.91% |
| Local estimate on 128 observations | 57.42% |
| Fit all five operations on 2,048 observations | 62.61% |

The rotation tests context-sensitive assignment. It does not establish that more donors improve the advisor. Local preview was competitive and fitting every operation worked better at higher cost.

### Scaling the pool of donors

A separate experiment trained one advisor on 8,192 donors. On four unfamiliar tasks, the online model ended at 74.41%, compared with 75.24% after scrambling its credit labels and 73.71% for ordinary search. Refitting its outputs on pooled historical data reached 77.67%. A linear scorer on the input descriptors reached 77.41% and local preview 77.91%.

A rerun used 576 paired recipients, each carrying a graph through six new worlds at a fixed 32 fits per update. The growing model scored 72.47% versus 72.69% for linear scoring. Its paired difference was −0.22 pp [−0.45, +0.02]. The advisors chose different candidates in 33.2% of slots on a mechanism test, yet 70.5% of updates installed the same formula or declined to edit under both. Local filtering can absorb a change in advice.

*Evidence.* F4–F6. Training populations, feature descriptions, tasks and score definitions change between studies. The within-study contrasts are the interpretable quantities.

<!-- page -->

<!-- part VI   /   LEARNED SEARCH -->

## 19.1. Does the advisor improve with experience?

The next studies moved supervision closer to the decision being made. One scored candidates by the behavioral effect of the selected winner. Another used separate outputs for immediate, three-update and eight-update returns. A third allowed the advisor to choose inputs and operators at successive stages of construction.

### Confidence in a richer predictor

With winner-based labels, a growing model and a linear comparison reached 68.966% and 68.963% on 640 paired recipient histories across eight unfamiliar worlds. The difference was +0.003 pp [−0.128, +0.134]. On the 128 histories with ordinary search controls, both gained about 1.1 pp over the baseline.

With three prediction horizons, the planned eight-update head trailed the linear comparison by 0.074 pp during screening and 0.082 pp in final selection. Both adjusted intervals included zero. An immediate-return advantage of 0.235 pp in final selection shrank to 0.069 pp in a fresh panel of 480 histories. It did not replicate clearly.

### Learn the construction policy itself

One growing advisor learned from 16,384 students. On 1,152 fresh local learners across twelve unfamiliar worlds, we compared frozen advisor checkpoints. Early success averages updates 1, 2, 4 and 8. Students learn during the test.

| Advisor or search rule | Early | At update 32 |
|---|---:|---:|
| Untrained advisor | 42.74% | 60.15% |
| After 128 students | 46.97% | 64.14% |
| After 16,384 students | 50.37% | 67.06% |
| Linear, same accumulated data | 49.78% | 66.25% |
| First 48 gates, refitted on all data | 50.17% | 66.23% |
| Original local search, 32 fits | 53.33% | 66.84% |

The later advisor gained 3.40 pp early over the 128-student version [2.83, 3.96]. Its early advantage over same-data linear scoring was 0.60 pp [0.04, 1.14]. Refitting the first 48 gates captured most of the early gain. The advisor used eight local fits plus its own search. Ordinary 32-fit search had a different compute budget. This is credible improvement within one training lineage, with limited evidence for the necessity of all 460 gates.

*Evidence.* F7–F9. Intervals describe recipient variation conditional on trained advisors. The 1,152 recipients are not 1,152 separately trained advisors.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 20. Learning against a changing opponent

Tidehold is a family of two-player games. Each participant chooses orders from pairs of offers. Those orders alter shared territory and future resources. Later versions also select between two policies using recent observations. A match win scores one, a loss zero and a draw one half. A score of 50% is even in a direct match.

### Independent rivalries and the credit horizon

In 48 independently trained rivalries, the shared search policy scored 54.87% [50.49, 59.23] against the original 32-fit local method on Forts after 512 updates. Against an eight-fit local method it scored 50.57%. The advantage over a private advisor was 2.88 pp above an even match, with an interval spanning zero.

At update 64, before learned advice was used, the ability to choose among search settings already scored 62.37% against the 32-fit control. An exploratory 24-pair retraining comparison moved the shared-versus-local score from 56.01% to 34.93% when credit extended from one turn to three. The choice of horizon can reverse an architecture comparison.

### One coupled population

In a new league, one growing advisor guided 128 focal players. It chose the credit horizon, search width, program family and input pool. The league played 3,932,160 training games after warm-up. The scripted Quartermaster opponent entered training after update 96.

| Test checkpoint | Quartermaster | Raider |
|---|---:|---:|
| 32 | 69.42% | 97.07% |
| 96 | 59.65% | 86.55% |
| 480 | 80.40% | 92.65% |

Each cell covers 32,768 games. All 128 players beat Quartermaster at the last test. Relative to update 96, 117 beat all other scripts and lost at most three points against each. Relative to update 32 only 42 met that criterion. A control trained without direct Quartermaster exposure could beat the main population. A stronger score against one fixed opponent does not define an ordering of all policies.

Sections 21–25 follow this league. An advisor’s age counts its training updates. We distinguish continuation of the shared advisor from replacement of local players during the transfer at age 960.

*Evidence.* L1–L2. The independent rivalry experiment and the shared league have different replication units. Scripted opponents are fixed policies inside the simulator.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 21. What the strategy selector transferred

A player could use its original strategy or a stored alternative. The opponent changed without an announcement. On matched continuations, players began with the same board, history and future deals. After twelve turns, the fraction selecting the original strategy differed by 74.2 pp between the two opponent types.

| Decision rule | Match score |
|---|---:|
| Always use original | 55.83% |
| Always use alternative | 42.62% |
| Lock the current choice at the change | 46.92% |
| Adapt using observations | 62.69% |
| Supply the true opponent style | 74.09% |

Each policy faced 16,384 fresh games. Adaptive selection gained 6.9 pp over the stronger fixed policy [5.8, 7.9]. The alternative strategy, history statistics and two-way decision were available by design. The behavior requires useful history dependence. It need not involve an explicit representation of the opponent's identity.

### Distillation under a change of observation

At age 960 the shared advisor had grown from 397 to 898 gates. A separate teaching experiment transferred the existing selector's scores to a linear model using two running averages of observed event frequencies. It retained no old rule thresholds or coefficients. A reduced observation included the chosen offer and settlement signs but omitted the rejected offer and the chosen side. Both action policies still saw their original inputs.

| Inputs to new selector | Coefficients | Outcome labels | Teacher scores |
|---|---:|---:|---:|
| Chosen offer and signs, including pairs | 111 | 56.99% | 61.34% |
| Both offers, side and signs, including pairs | 381 | 55.14% | 63.10% |

The parent scored 62.72%. These means use eight fits on disjoint batches of 1,536 teaching games, evaluated on the same 16,384 deals per fit. Including pair frequencies helped the reduced model. The richer model's gap to the parent was +0.38 pp [−0.33, +1.08]. These fits establish that much of the selector's behavior can be transferred through shared events. They leave the value of replacing the action policies or the advisor itself unresolved.

*Evidence.* L3–L4. The reduced selector changes both representation and input access. Teaching examples, identities and independent training lineages are distinct units.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 22. What improved after the handoff?

The shared advisor continued, while 128 successor players began from a transferred policy. Their former players became frozen teachers. The new players kept learning in the league. The sequence is continuous for the advisor but includes a deliberate change of local architecture and initialization.

### Performance can rise while new features hurt

A deterioration prompted a change in the action readout at successor update 384. From the same checkpoint, the old rule scored 16.66% against the teachers at update 416. The revision scored 64.23% on identical deals. It combined shared regression, individual gate reweighting and smoothing.

At successor update 512, advisor age 1,472, the successors scored 73.99% against their own teachers in 16,384 games. All 128 averaged above half. They performed unevenly against opponents that changed midgame.

| Condition | Teacher | Successor |
|---|---:|---:|
| Standard switch | 62.79% | 72.32% |
| Quartermaster throughout | 92.36% | 87.66% |
| Held-out archive throughout | 35.96% | 60.93% |
| Switch under Raids | 58.49% | 18.61% |
| Switch under Siege | 63.07% | 90.72% |
| Switch under Winter | 59.90% | 82.79% |

On separate intervention deals, suppressing the new action and temporal votes **improved** the score against teachers from 73.79% to 77.80%, and the switching score from 71.22% to 78.89%. The accumulated action coefficients and transferred strategy baseline still operated. Suppression removes direct votes at evaluation. It cannot erase effects on earlier training decisions.

### Two strong controls

Across 32 matched identities, continuing the advisor scored 74.90% against teachers. Freezing it at age 960 scored 74.98%. A comparison using teacher examples and refitting actions without growing gates reached 73.07%. The successors clearly learned. Their wins do not establish that continued growth of the advisor or direct contributions from new gates caused that improvement.

*Evidence.* L5. Confirmation, monitoring and intervention deals are distinct. Comparisons use the controls and deals from their own panel.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 22.1. Do the new features add anything?

At age 1,632 the population had received 160 further updates. A new rule pooled evidence across players and learned signed multipliers on direct votes. Against original teachers, scores rose from 73.13% under the previous training rule to 82.39%. Against a hidden opponent switch they rose from 72.21% to 85.26%.

Now silencing all direct votes reduced those results by 2.42 and 4.17 pp. The same intervention had helped at the preceding checkpoint. One multiplier per layer was competitive, and shuffling multipliers within tactic and layer changed the scores by less than 0.3 pp. The full change includes pooling, orientation symmetry and fitting. It is difficult to attribute the gain to fine-grained weighting alone.

### Three different controls

**Mute new outputs.** Keep the deployed coefficients of earlier outputs unchanged. This tests reliance on new votes in the fitted policy.

**Refit earlier outputs.** Fit only the older vocabulary on the same final data. This tests whether the added features contain useful predictive structure that the earlier set cannot readily replace with that fitting method.

**Restrict every fit during training.** Keep growing internally but bar new direct outputs throughout. This changes training trajectories and tests a different policy for using the constructed graph.

| Age 1,632 follow-up | Teacher | Switch | Predecessor |
|---|---:|---:|---:|
| Complete policy | 83.16% | 84.50% | 63.37% |
| Mute newest direct votes | 82.87% | 84.34% | 61.58% |
| Refit older outputs at the end | 83.26% | 84.15% | 63.12% |
| Restrict outputs in every fit | 83.75% | 84.80% | 65.17% |

In direct play against the final refit, the complete policy scored 50.61% [49.95, 51.28]. It scored 47.27% against the throughout-training restriction. New outputs had changed thousands of decisions. Most of the measurable benefit on these tests could be recovered without their final votes.

*Evidence.* L6. The follow-up used 24,576 games per main condition. The earlier-output cutoff is age 1,472 for this comparison. Later studies move that cutoff forward.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 23. Credit for residual predictive value

Suppose a proposed feature $g$ repeats a signal already represented by hundreds of columns of $X$. Scoring it against the target in isolation rewards duplication. The next training rule estimates its incremental contribution after allowing older coefficients to adjust.

For one player and mode, let $f$ be the existing baseline score. The target $y$ is a scaled counterfactual payoff difference less $f$. Fit on data subset $A$ with weights $W$. Write $F(v)$ for fitted coefficients and use the same fit for projection on later subsets.

$$
\begin{aligned}
F(v)&=(X_A^\top W X_A+10^{-7}I)^{-1}X_A^\top Wv_A,\\
z&=g-XF(g),\qquad r=y-XF(y),\\
b&=\frac{z_A^\top W r_A}{z_A^\top W z_A+\lambda},\qquad
m=f+XF(y).
\end{aligned}
$$

The provisional new score is $m+bz$. The reduction in squared loss per observation is $r^2-(r-bz)^2=bz(2r-bz)$. The small ridge penalty means these residuals need not be exactly orthogonal to the original columns. Subsequent admissions use sequential updates. The implemented approximation has no guarantee of finding a globally optimal feature set.

### The next 192 updates

Between ages 1,632 and 1,824, the advisor grew from 1,456 to 1,681 gates. Across 128 focal learners, the new rule added 15,693 action outputs, of which 15,157 read new nodes. The previous rule added 6,645 outputs over the same interval.

| Opponent | Full | Mute new | Refit old | Full minus refit, pp |
|---|---:|---:|---:|---:|
| Frozen teacher | 82.63% | 81.93% | 81.73% | +0.91 |
| Hidden switch | 85.56% | 84.59% | 84.98% | +0.58 |
| Age-1,632 peers | 50.64% | 48.64% | 49.23% | +1.41 |

Directly against its own refit the full policy won 16,561 games and drew 816 of 32,768, scoring 51.79% [51.11, 52.49]. This is evidence of incremental value in the current output set. The larger number of admissions prevents attributing it entirely to better ranking per feature.

*Evidence.* L7. Common-opponent rows pool two deal panels, 49,152 games per policy per condition. The direct duel is separate. Differences use unrounded scores.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 24. Pay for decisions that change

For two actions, write their conditional returns as a common midpoint plus or minus a signed half-gap $D$. Let $d=\mathbb E[D\mid Z,Q]$ and $\bar d=\mathbb E[D\mid Z]$. If the reader chooses the better action in each case, its gain in expected payoff is

$$
V=\mathbb E|d|-\mathbb E|\bar d|,\qquad
0\le V\le \sqrt{\mathbb E[(d-\bar d)^2]}.
$$

Conditional Jensen’s inequality gives the lower bound. The triangle inequality and Cauchy–Schwarz give the upper one. In a fixed $Z$ class, write $P$ and $N$ for the conditional means of the positive and negative parts of $d$. The gain there is $P+N-|P-N|=2\min(P,N)$. An improved forecast can have zero immediate decision value when the preferred action never changes.

### From the identity to an empirical training rule

The league observes a simulated **full** right-minus-left payoff difference $D_i^{\rm sim}$, distinct from the theoretical half-gap. It flips one order or tactic on the same random draws and replays at most six settlements. Orders can react to the new state. Later tactic choices remain as recorded. This is a local counterfactual with restricted continuation.

With the baseline margin $m$, coefficient $b$ and residual feature $z$ from Section 23, the provisional value of adding $g$ on scoring set $S$ is

$$
\widehat V_S(g)=\frac{1}{|S|}\sum_{i\in S}D_i^{\rm sim}
\frac{\operatorname{sign}(m_i+bz_i)-\operatorname{sign}(m_i)}{2}.
$$

A change from left to right earns the signed difference. Reversing it negates that value. Ties get half weight. Unchanged decisions contribute zero and stay in the denominator. For orders, estimates are averaged equally across modes.

Players form four groups of 32. For a focal group, the next three groups cyclically provide fitting, candidate selection and scoring data. The best positive candidate on the selection group is evaluated on the scoring group, including negative outcomes. These groups interact during training. The formula describes one provisional edit. Final coefficients are jointly refitted, and the advisor also receives a transformed reward with a search-cost penalty.

*Evidence.* F2, L7–L8. The mathematical identity assumes optimal decisions under fixed information. The training heuristic estimates changes made by a fitted, bounded policy.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 24.1. A matched continuation in eleven games

Two copies started at advisor age 1,824 with the same 128 focal learners, 96 auxiliary actors, programs, training history and influence estimates. Both continued for 96 updates. One used decision payoff. The other kept the residual squared-error rule. This changes the selection and credit procedure, including its scaling. External draws, seats and training schedules were matched. Live opponents could diverge.

Each branch played 442,368 focal training games. Every match lasts 48 turns. Four pairs of orders arrive per turn. A strategy decision is made every two turns. The learner receives no world or opponent identifier.

| Exposure | Games | Changing constraint |
|---|---|---|
| Returning training | Forts, Raids, Siege | Defense, reversals and erosion |
| New training | Freight, Market, Grid | Queues, bids and reliability |
| New training | Lakes, Race | Depletion and linked contests |
| Evaluation | Winter | Earlier map, altered timing |
| Evaluation | Foundry, Tour | Assembly and alternating boards |

Tour combines familiar and unfamiliar mechanics. All games share a two-choice interface. Only the first eight enter this training phase. Both final checkpoints are preserved at advisor age 1,920. The decision branch was designated for continuation independently of its score.

### Two distinct comparisons

| Test | Decision payoff | Squared error |
|---|---:|---:|
| Switching starting peers | 58.30% | 61.15% |
| Switching final rivals | 50.88% | 49.57% |
| Directly against own older-output refit | 50.67% | 52.07% |
| Gain over refit against starting peers | +0.38 pp | +1.22 pp |
| Gain over refit against final rivals | +1.27 pp | +1.68 pp |

Each main rate uses 67,584 games, with two deal panels, eleven games, 128 identities, twelve deals and both seats. The direct comparison against an older-output refit is internal to each branch. The refits inherit their own branch's historical state. A difference between those two rates is not a head-to-head result.

The decision advisor ended with 1,799 gates and its learners added 6,580 order outputs and 2,567 tactic rules. The squared-error counterparts were 1,766, 7,726 and 2,717. The decision branch scored 50.67% [50.24, 51.10] against its own refit. All four groups of 32 players scored above half.

*Evidence.* L8. The source edition includes the separate squared-error endpoint. Bootstrap intervals describe variation across student identities inside a single shared lineage.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 25. A close match with one large exception

Decision credit scored **50.57%** directly against squared-error credit, with a paired student bootstrap interval of 49.99% to 51.16%. It won 33,610 games and drew 1,132 of 67,584. The equal-weight mean hides a pronounced specialization.

<!-- figure worlds -->

<!-- text table -->

| Game | Wins | Draws | Score | Players above half |
| --- | ---: | ---: | ---: | ---: |
| Lakes | 5480 | 116 | 90.14% | 128 |
| Tour | 3294 | 73 | 54.21% | 86 |
| Freight | 3122 | 92 | 51.56% | 75 |
| Forts | 2997 | 144 | 49.95% | 61 |
| Market | 2832 | 118 | 47.05% | 42 |
| Raids | 2824 | 116 | 46.91% | 41 |
| Siege | 2809 | 56 | 46.18% | 47 |
| Race | 2697 | 116 | 44.84% | 20 |
| Winter | 2637 | 88 | 43.64% | 32 |
| Grid | 2611 | 90 | 43.23% | 17 |
| Foundry | 2307 | 123 | 38.55% | 25 |

<!-- end table -->

*Figure 6. Decision credit against squared-error credit.* Each row covers 6,144 matches. The line at 50% marks even play. Three of eleven game means exceed it. All 128 student scores exceeded half on Lakes.

Lakes has five renewable stocks. Harvesting a depleted site can force a closure and impose penalties. Decision-credit players placed 73.4 orders per game on closed lakes versus 89.3. They harvested 29.2 more units on average and gained 12.20 net points per match. When both arms refitted only their older outputs, the decision branch still scored 90.26% on Lakes. The new outputs' direct votes cannot by themselves account for that advantage.

### How stable is the average?

With Lakes assigned weight $w$ and the other ten games equal shares of $1-w$, the observed head-to-head percentage becomes

$$
S(w)=90.1367w+46.6113(1-w).
$$

It crosses 50% at $w=7.79\%$. Equal weighting gives Lakes 9.09%. Omitting it gives 46.61%. This is a sensitivity calculation on the observed policies. It neither changes the training distribution nor identifies a preferred weighting. Only removing Lakes reverses the lead. Dropping any other game leaves 50.20% to 51.77%.

*Evidence.* L8. Per-game and leave-one-game-out checks include both seats and both deal panels. Reweighting uses the unrounded win and draw counts.

<!-- page -->

<!-- part VII   /   THE CONTINUING LEAGUE -->

## 25.1. Influence and usefulness can diverge

For each admitted order output, the later audit removed its individual vote at the encountered histories and checked whether the winning order changed. Several removals can reverse the same binary decision. The audit replays the alternative once for that decision. Individual output statistics count each relevant output separately.

| Board points per changed order | Decision payoff | Squared error |
|---|---:|---:|
| Provisional estimate on scoring group | +0.1105 | +0.0225 |
| Later replay, any individual removal flips choice | +0.0230 | +0.0693 |
| Later replay, all new votes muted jointly | +0.0650 | +0.1880 |

The first row uses changes under a provisional compensated fit. The second tests individual votes under different, jointly fitted coefficients on fresh histories. The third removes a group. Their denominators differ. The reversal is a failure of the early ranking to carry through deployment under these conditions. It cannot isolate a single cause.

### Follow each output

Of 6,580 admitted action outputs in the decision branch, 6,560 changed at least one tested choice. Across those 6,580, 3,282 had positive total six-settlement effects, 3,228 negative and 70 zero. The Pearson correlation of provisional payoff with later total individual payoff was 0.0017. The analogous correlation for change frequency was 0.2004. For the squared-error branch those correlations were 0.0301 and 0.2486.

These correlations omit rejected candidates. The observations share players and decisions. Adding up overlapping local effects would double-count some choices.

### Hold the fitting data fixed

Refitting both final feature sets on identical fresh data from the starting population gave 60.96% for decision credit and 61.04% for squared error. At equal output counts the difference was −0.28 pp [−0.76, +0.22]. The original baseline and influence model were fixed.

On 2,048 later four-way search choices in the decision branch, the updated advisor disagreed with its starting version 569 times. Its mean training utility was 0.146, versus 0.164 initially and 0.160 under uniform choice. Changing the search policy did not yield a clear improvement.

### The information was present

A separate classifier decoded the eight training games from earlier offers and outcome signs with 91.00% accuracy, versus 90.98% using starting histories. A lookup policy using inferred context scored 43.97% against final rivals, below the unchanged 50.88%. On held-out Foundry, decision credit scored 27.97% against starting peers, versus 78.19% on the partly familiar Tour. Detecting context and exploiting it in a closed loop are separate abilities.

*Evidence.* L8. The audit joins admitted outputs in insertion order within player and role. It reports both the proposal-level correlations and the deduplicated changed-decision estimates.

<!-- page -->

<!-- part VIII   /   INTERPRETATION -->

## 26. What would establish better learning?

Three claims now have different levels of support.

**Exact compression is relative to the observer.** A quotient may preserve every external membership test and lose the starting information needed for minimal edits. A representation sufficient for a future answer may be expensive to maintain. These claims follow from definitions and finite proofs.

**Experience can make later computation cheaper.** Selective withdrawal, crossed sensor codes and matched storage interventions identify resources useful for later tasks. Candidate counts and time to criterion quantify different savings. An earlier computation can reduce both without changing the eventual ceiling.

**Growth alone is an unreliable measure of improvement.** A larger graph can preserve a familiar skill, change many votes or contribute little beyond a refit. The strongest league result concerns incremental value under particular opponents. The evidence does not establish sustained, general improvement in acquisition across independent lineages.

### A discriminating experiment

Before training, reserve task families and specify a mixture over them. Train independent advisor lineages. At a common age, branch each into an experienced state $s_t$ and a matched reference $r_t$. Match clock, raw input access, training opportunities and resource limits. Include a same-size random feature bank, refitted old outputs and a controller that learns normally without new outputs.

Give each state either a useful lesson $L$ or a matched distractor $L_0$. On an unseen target, measure early return $Z$ after the same number of interactions. The quantity of interest is

$$
G_t=\mathbb E[Z(Ls_t)-Z(L_0s_t)-Z(Lr_t)+Z(L_0r_t)].
$$

Estimate age trends within each lineage before averaging lineages. Report familiar-task loss, elapsed time, memory, candidate counts and the full per-family contrasts. Charge the advisor's training and label acquisition separately. A positive $G_t$ at one age establishes a relative learning benefit there. A trend that persists on held-out families under matched costs would address improvement through experience.

For the current advisor, score the same candidates on the same held-out decisions before and after joint refitting. Then move to later histories. Randomize a subset of admissible choices, including proposals the current policy would reject. This separates a change of coefficients from a change of experience.

*Evidence.* This is a proposed protocol. No result in this edition uses the proposed independent-lineage design.


<!-- page -->

<!-- part APPENDIX   /   REPRESENTATION -->

## A. Recovering a hidden tree

Consider a full binary tree with a different Boolean variable at each leaf. The root is AND. Internal gates alternate between AND and XOR at successive depths. Keep exactly the leaf assignments that produce zero at the root. The observer knows the legal assignments and the names of the leaves.

**Proposition S.** A nonempty proper set $S$ of leaves has exactly two distinct nonempty completion rows if and only if it contains precisely the leaves below one node.

**Proof.** First ignore the constraint at the root. In each subtree count the different residual functions of the remaining leaves obtained by assigning the selected ones. A nonempty selection gives at least two, since each variable is essential by fixing its siblings to neutral values along its path. A proper selection leaves a nonconstant residual by the same argument for a free variable.

The entire subtree gives two constant residuals. Selection inside just one child preserves the child's count. Setting the untouched sibling to the neutral value witnesses every difference. It remains to show that any proper selection touching both children gives at least three residuals.

### If the parent is AND

A partially selected child has an XOR root. It gives two distinct nonconstant residuals. With one branch untouched, vary the residual on the selected branch. With both touched, hold a nonconstant residual on a partially selected branch and vary the other. In either case the two branches have disjoint variables.

Write $A,B$ for the resulting distinct, nonempty, proper sets on which this child gives one. The other child supplies distinct sets $C,E$ with $C$ nonempty. The three rectangles $A\times C$, $B\times C$ and $A\times E$ are distinct and proper, even if $E$ is empty.

### If the parent is XOR

Three residuals from one child suffice by fixing the other. Otherwise induction puts the selection in a partially selected AND child inside a single branch. Its two residuals vanish together when the untouched branch is zero, so they cannot be complements. All four XOR pairings are then different. Equality would force the two differences modulo two on disjoint variables to be the same constant.

At the root, a selection in one child leaves every assignment feasible by setting the other child to zero. For a crossing selection the three rectangles have distinct nonempty complements. Restriction to legal rows thus preserves the required counts.

*Evidence.* In the balanced tree of height four, 56,320 leaf strings are legal. All assignments on any eleven leaves occur, yet the full rows identify the 30 proper subtrees. See the earlier finite checks in V3.

<!-- page -->

<!-- part APPENDIX   /   MINIMAL CHANGE -->

## B. Conflicts and independent factors

A **literal** fixes one Boolean coordinate to a value. Write $[\ell]$ for its extent in the legal set $X$. For a feasible literal, setting it at $x$ produces all outcomes in $R_X(x,[\ell])$. A forbidden partial assignment has no extension in $X$. Minimality of a forbidden assignment always refers to deleting literals.

### T1. A hitting-set description

Suppose $\ell$ is false at $x$. Form a family of conflicts from the inclusion-minimal sets of literals true at $x$ on other coordinates that cannot hold together with $\ell$. Then the additional coordinates changed by minimal settings are exactly the inclusion-minimal hitting sets of these conflicts.

**Proof.** Any solution must release at least one literal from each conflict. Conversely, if the remaining literals still preclude the target, some minimal subset of them is a missed conflict. Releasing a hitting set therefore allows a completion. If the set is minimal, every released coordinate must change, since otherwise a smaller release would have sufficed. Boolean values fix the destination.

The dual assertion is the blocker identity [10]. A set containing no conflict has a complement containing a minimal hitting set. Consequently the minimal sets intersecting every minimal hitting set are precisely the original conflicts. Every nonunary minimal prohibition appears by targeting one literal from an extension of the rest.

### T2. Which coordinates interact?

Connect two coordinates if some feasible settings on them give different sets of outcomes in the two orders from some start. The connected components give the finest Cartesian factorization of $X$ on these coordinates.

**Proof.** First connect coordinates sharing a minimal prohibition. No constraint crosses the resulting components. Conversely, a product splitting a minimal prohibition would allow separate feasible extensions of its pieces to be combined, a contradiction.

For two literals $\ell,k$ in a shared prohibition, start at an extension of all its literals except $\ell$. The remainder is a conflict $C$ for $\ell$. Select $k$ and all old literals outside $C$ except the target coordinate. This hits every conflict since none is properly contained in $C$. Pruning to a minimal hitting set retains $k$, its only hit on $C$.

By T1 some setting of $\ell$ destroys $k$. Setting $k$ first has no effect, whereas setting it last guarantees $k$. The orders differ. Across independent factors a change to a foreign factor could always be undone, so the minimal sets of choices are independent and the settings commute. Both graphs therefore give the same components.

<!-- page -->

<!-- part APPENDIX   /   MINIMAL CHANGE -->

## B.1. Unique settings and reconstruction

**T3.** The following four properties of a nonempty Boolean relation are equivalent.

| Property | Requirement |
|---|---|
| Unique update | Each feasible literal has one minimal outcome at every start. |
| Binary constraints | Every minimal forbidden assignment has size at most two. |
| Majority closure | The coordinatewise majority of any three points is legal. |
| Commuting settings | Total successful settings exist, fix satisfied starts and commute for compatible targets. |

In the last row a setting may return a nonempty set. Composition takes the union over intermediate points. Compatible targets have a common legal extension.

**Proof.** With binary constraints every conflict for a feasible target is a singleton. Set all literals forced by the target and leave everything else unchanged. T1 proves uniqueness. This operation overwrites a fixed set of coordinates, and jointly feasible settings agree wherever their masks overlap. A majority respects each unary or binary constraint because any two majority values occur together in at least one witness.

For a larger minimal prohibition, target one literal from a start satisfying the rest. Each remaining literal can survive individually, but all cannot survive together. A unique minimum would be least in the finite support order and would preserve them all. Commutation would do so as well, by moving each already satisfied setting to the end. Finally, take three completions each omitting a different literal of the prohibition. Their majority violates it. This also gives the familiar characterization of bijunctive relations [9].

### T4. Recovering the coordinates from a monoid

Under T3, the multiplication table of all distinct transformations generated by the settings, including identity, determines the points and the coordinate partitions up to relabeling, bit complementation, duplication and constants.

**Proof.** Use chronological products $AB$. The elements $c$ satisfying $Ac=c$ for all $A$ are exactly the constant maps. All constants exist by setting complete legal assignments, and taking $A$ constant proves the converse. These elements name the points. Thus the table gives every fixed set as $\{c:cB=c\}$.

Each word overwrites a fixed mask, so its fixed set is the extent of a partial assignment. Every nonempty such extent occurs by setting its literals. Pair complementary nonempty fixed sets. Every nonconstant coordinate gives a pair. Conversely, two defining assignments for complementary sets must contain an opposed coordinate or an incompatible pair of literals by T3. The first set lies inside the extent of the first literal and the second avoids it. Since they cover $X$, the first set equals that extent.

<!-- page -->

<!-- part APPENDIX   /   STATE AND CONTROL -->

## C. Which bits must a machine remember?

Assume T3 on the state space under study. Remove constants and group identical or complementary coordinates, keeping one representative per group. Call a coordinate **essential** for output $f$ if two legal states differing only there have different outputs.

**T7.** When all feasible elementary settings are available, agreement on the essential coordinates is exactly behavioral equivalence for output $f$.

**Proof.** To reveal an essential difference, set every other coordinate to the common values in a witnessing pair. Neither value of the essential coordinate can be overwritten since both values are compatible with every such setting. The resulting outputs differ.

For the reverse inclusion, connect two points agreeing on the essential coordinates. Among their mismatches, choose a target literal whose setting changes the fewest coordinates. All changes correct mismatches because the destination satisfies the target. If it changes a second coordinate, the new literal there is implied by the first. Setting that second literal would change a subset of the same coordinates. The subset is strict since reverse implication would have grouped the two coordinates. This contradicts the choice. Thus a single change suffices at each step. None is essential, so the output agrees throughout the path. Fixed overwrite masks preserve agreement on essential coordinates after every word.

### T7a. A missing command permits forgetting

Take $p$ freely writable payload bits and one flag. It can be set to one but never returned to zero. There is no prescribed output. The number of partitions for which each command induces a well-defined update, ignoring names of classes, is

$$
2^p+3^p.
$$

**Proof.** Within each flag value a stable partition keeps a subset of the payload. If two merged states differ in a bit, write common arbitrary values to every other bit. This merges every pair differing only there. Repeat over all lost bits to obtain a coordinate projection.

If any class spans both flag values, writing each possible common payload makes the two sides identical everywhere. There are $2^p$ such projections. Otherwise the flag is recoverable. The subset retained at one must be contained in that retained at zero, because setting the flag cannot recreate a forgotten difference. Conversely any nested pair gives valid updates. Each payload bit can be retained always, only before closure, or never. These $3^p$ possibilities complete the count.

*Evidence.* The one-payload-bit example adds exactly the partition with classes $\{00\}$, $\{01\}$ and $\{10,11\}$. See the one-missing-command note in V3.


<!-- page -->

<!-- part APPENDIX   /   STATE AND CONTROL -->

## C.1. Three effects of removing a reset

For two bits, compare independent writes of either value with the device of T7a. Count three different things. First count stable partitions. Next count lists of fixed operations that can be distinguished by inserting other operations into the gaps. Finally ask how much hidden state is needed if every implemented command must be a permutation.

| Quantity | Full writes | One missing reset |
|---|---:|---:|
| Stable partitions | 4 | 5 |
| Distinguishable lists with $n$ slots | $(2n+1)^2$ | $2(2n+1)$ |
| Limiting ratio on doubling $n$ | 4 | 2 |
| States for reversible simulation through $H$ steps | $2^{H+2}$ | $2^{H+2}$ |

### Distinguishing procedures

A fully writable bit remembers which fixed slot last wrote it and which value was written, or that no slot wrote. A probe between competing positions can distinguish them. For the one-way flag, writing one anywhere has exactly the same effect. The only choice is whether it was written. The two counts multiply since each slot and gap admits independent compositions on the two bits. Appendix D generalizes the insertion test.

### Reversible simulation

Use a fixed readout from hidden states to visible states. Prepare one hidden representative for each visible start. Each elementary command acts by one fixed permutation and must give the correct visible result after every word of length at most $H$.

For any visible destination $y$, the command writing its fully writable bit to the destination value has two predecessors. Their disjoint sets of hidden states reached within $h-1$ steps must map injectively into the set for $y$ reached within $h$ steps. Induction gives at least $2^h$ states per destination and $4\cdot2^H$ in total.

For equality give each $y$ nested sets $J_0(y)\subseteq\cdots\subseteq J_H(y)$ of sizes $1,2,\ldots,2^H$ in powers of two. Use disjoint sets for different $y$. For each command, inject the predecessor sets at level $h-1$ into the destination set at level $h$, retaining the injections chosen at smaller levels. At most two predecessor sets need space and all previous images already lie inside the designated set. Extend the final partial injection to a permutation. Start in $J_0$.

*Evidence.* V3, One missing command, Sections 1–2. This counting argument uses elementary writes, with at most two predecessors per destination. A command that overwrites both bits at once changes the problem.

<!-- page -->

<!-- part APPENDIX   /   PROCEDURES -->

## D. A string as a state or an operation

Let $O$ be a binary output on finite words. As histories, $a,b$ are equivalent when $O(av)=O(bv)$ for every suffix $v$. As operations, they are equivalent when $O(pav)=O(pbv)$ for every prefix $p$ and suffix $v$. Appending $a$ sends the history class of $p$ to that of $pa$. Equality of these transformations is exactly the second equivalence. This gives the syntactic monoid [6].

For the language of strings containing 101, histories 0 and 00 agree on every continuation. As operations they differ. Prefix 1 and suffix 1 yield 101 and 1001. Distinguishing procedures requires control of the contexts in which they run.

### T8. Interleaved operations

For a finite monoid $M$, take the distinct functions $x\mapsto axb$ for $a,b\in M$. They form a monoid $B(M)$ under composition, with the right function applied first. Put $M_0=M$ and $M_{k+1}=B(M_k)$. Suppose $M$ consists of operations on a single bit with chronological multiplication and includes the identity. With $n=2^k$, the counts are

| Additional operations in $M$ | Number of functions in $M_k$ |
|---|---:|
| Flip | $2$ |
| Both constant writes | $2n+1$ |
| Flip and both constant writes | $3\cdot 2^n-2$ |

**Proof of the slot representation.** At level $k$, a description consists of $n$ fixed slots with an arbitrary base operation in each of the $n-1$ gaps. Equality means identical resulting transformations for all fillings. The product of two descriptions multiplies corresponding odd slots in order and even slots in reverse order.

For one slot this is the base product. To pass to the next level, evaluate $u x v$ on an arbitrary description $x$ and old gap fillings $y$. In the base monoid the expansion begins

$$
u_1 x_1 v_1\, y_1\, v_2 x_2 u_2\, y_2\, u_3 x_3 v_3\cdots .
$$

The $2n$ constants are freely specified in a fixed permutation. The $n$ entries of $x$ and the $n-1$ old gaps vary independently as representatives. Composing with $x\mapsto rxs$ yields $(ur)x(sv)$. Substituting the alternating product in each old slot puts the first factor first in the new odd slots and last in the even ones. This proves the induction.

<!-- page -->

<!-- part APPENDIX   /   PROCEDURES -->

## D.1. Counting and identifying operations

**Proof of the counts.** Flips retain total parity. For writes, the last fixed write and its value determine the response to all probes. A write between two possible last positions can distinguish them by supplying the opposite value. No fixed write gives an additional case.

With flips and writes, a list without fixed writes has $2^n$ possible flip patterns. If the last fixed write is at position $j$, the written value and the remaining flips give $2\cdot2^{n-j}$ possibilities. Everything earlier is erased.

To see that all these cases differ, empty gaps separate constant transformations from permutations. A probe write in a gap is erased exactly when a fixed write follows it, as seen by trying both probe values. This identifies the last fixed write. A probe writing zero after it reveals the suffix parity. Successive suffix parities recover individual flips. Then the empty-gap result recovers the written value. In the case without writes, total parity supplies the information for the first flip. Adding the counts gives $3\cdot 2^n-2$.

### T9. The cost of identifying a write sequence

Restrict the unknown fixed slots to identity and the two writes. Each experiment chooses an initial bit, sets all probes and reads a single final bit. Choose experiments in advance. With identity and write probes the optimal number is $2n$. Allowing flip probes reduces it to $k+2$.

**Proof.** Consider lists with a single write of $c$ at slot $j$ versus $j+1$. To separate them the last external write must occur in gap $j$ and supply $1-c$. At $j=0$ compare no write with a first-slot write, counting the initial value as gap zero. Each of the $n$ gaps requires both choices. These experiments suffice. The two readings agree for gaps before the last fixed write and disagree thereafter. Their common value identifies the bit written.

With flips, first use both initial values and empty gaps to identify the no-write case or the written bit. Give slots distinct $k$-bit codes with the last code zero. For each code bit, flip precisely in gaps where adjacent codes differ in that bit. After the last fixed write, these flips telescope to its code bit. Remove the known written value by XOR. The lower bound is $\lceil\log_2(2n+1)\rceil=k+2$ because each observation is binary.

> A change in the permissible experiments can reduce the number of observations exponentially in $k$ while leaving the set of candidate procedures unchanged.

<!-- page -->

<!-- part APPENDIX   /   INFORMATION LOSS -->

## E. Noisy means and exact reconstruction

Let $V$ give the visible features of a finite population, one row per possible individual. The observer receives $V^\top\mu$ with coordinate errors bounded by $\eta$, where $\mu$ is an unknown probability vector. For target column $u$, the optimal worst-case absolute error in estimating $u^\top\mu$ is

$$
R(\eta)=\tfrac12\max_{\mu,\nu:\,\|V^\top(\mu-\nu)\|_\infty\le 2\eta}
\left|u^\top(\mu-\nu)\right|.
$$

**Proof.** The midpoint of the two visible vectors can be reported by either population. At least half the target gap is unavoidable. Conversely, given any possible report, predict the midpoint of the least and greatest compatible target means. Compactness gives the extrema and their visible means differ by at most $2\eta$ per coordinate.

For example, mixing 00 and 11 equally gives the same bit means as mixing 01 and 10 equally. Their mismatch rates are zero and one. Even with noiseless reports, the minimax error for the mismatch rate is $1/2$.

### A correction concerning a different kind of pooling

Consider three equally likely complex unit vectors $\psi_1=e_1$, $\psi_2=t e_1+\sqrt{1-t^2}\,e_2$ and $\psi_3=e_3$ for $0<t<1$. A measurement in an orthonormal basis $b_j$ has probabilities $|\langle b_j,\psi_i\rangle|^2$ on input $i$. We measure leakage by the maximum total variation distance between the three distributions. A measurement forgets the input exactly when this number is zero.

Require, in addition, that the same basis with some probabilities $\lambda_j$ exactly reconstruct the average state

$$
\rho=\tfrac13\sum_{i=1}^3\psi_i\psi_i^*=\sum_j\lambda_j b_j b_j^* .
$$

Its three eigenvalues are $(1+t)/3$, $1/3$ and $(1-t)/3$. Since they are distinct, the basis must contain $e_3$ up to phase. One outcome therefore separates the third input perfectly from the other two. Leakage is one even as $t$ approaches zero. At zero a Fourier basis makes every probability $1/3$.

*Evidence.* V3, Stability, Review §2. The next page states what changes when the equality for the average state is relaxed.

<!-- page -->

<!-- part APPENDIX   /   INFORMATION LOSS -->

## E.1. A measurement with zero leakage

For this family, accepting a small error in the average state restores perfect forgetting. The construction comes from the review response. It changes the measurement basis while preserving the three original input states up to a common unitary transformation.

Set $w=1/(3+t)$, $q=(1+t)/(3+t)$ and $\cos\theta=(1+t)/2$. Consider the columns of the matrix

$$
A=\begin{pmatrix}
\sqrt w&\sqrt w\, e^{2i\theta}&\sqrt w\, e^{i\theta}\\
\sqrt w&\sqrt w\, e^{-2i\theta}&\sqrt w\, e^{-i\theta}\\
\sqrt q&\sqrt q&-\sqrt q
\end{pmatrix}.
$$

The coordinate measurement gives probabilities $(w,w,q)$ on every column since $2w+q=1$. The inner product of either of the first two columns with the third is $2w\cos\theta-q=0$. The remaining off-diagonal inner product is $2w\cos(2\theta)+q=t$. Thus $A^*A$ equals the Gram matrix of the three original inputs.

Equal Gram matrices ensure that sending the original vectors to these columns preserves inner products on all their linear combinations. They span the space here, so the map is unitary. Transport the coordinate measurement back by its inverse.

### Reconstruction error in operator norm

In the chosen coordinates the average state is $AA^*/3$. The distribution common to all inputs reconstructs $D=\operatorname{diag}(w,w,q)$. The eigenvalues of $AA^*$ are $1+t,1,1-t$. Hence

$$
\begin{aligned}
\|AA^*/3-D\|_{\rm op}
&\le \|AA^*/3-I/3\|_{\rm op}+\|D-I/3\|_{\rm op}\\
&=t/3+2t/[3(3+t)]\le 5t/9.
\end{aligned}
$$

The exact and approximate claims coexist. At every positive $t$ the exact spectral basis leaks perfectly. A different basis leaks nothing with reconstruction error tending to zero. The construction addresses this complex three-dimensional family. A general stability result would have to quantify the tradeoff over all admissible inputs.

*Evidence.* R1 §4 and V3, Stability. The edition 4 checks evaluate equal probabilities, Gram matrices and the operator bound numerically at six values of $t$. The identities above give the argument for the whole interval.


<!-- page -->

<!-- part APPENDIX   /   LEARNING FROM INTERACTION -->

## F. An experiment can expose a hidden bit

A switch can be essential for prediction and still have no measurable effect under the usual test conditions. Suppose a machine has sixteen control pins. A hidden register affects its public output only when other pins take a particular combination of values. Pulsing one pin while leaving all others at zero can miss the register indefinitely.

A specialized observer chose a background command, inserted probes, estimated the response period and fitted a predictive circuit. It had control of all sixteen pins and one noisy output per calibration step. It then predicted 8,192 responses to random commands without feedback. No reset was available. The table uses 64 paired seeds, opposed switch polarities and 2.5% independent errors in calibration reports.

| Background commands | Perfect continuations | Mean calibration steps |
|---|---:|---:|
| Two fixed | 18 / 64 | 99,053 |
| Two fixed and six random | 48 / 64 | 84,233 |
| Eight rows of a covering array | 64 / 64 | 76,482 |

The two eight-command designs had the same preliminary allowance. The later measurement cost depended on the inferred period. Improved coverage reduced average total expenditure on these instances.

### Why eight backgrounds suffice to cover pairs

Assign each pin a distinct eight-bit column of weight four whose first entry is one. There are $\binom{7}{3}=35$ choices. Use the eight rows as commands. Any two columns share a one. Distinct columns of equal weight must realize both asymmetric patterns. Their union has size at most seven, so they share a zero. Every pair therefore encounters all four assignments.

Pair coverage is guaranteed. Successful inference also depends on the dynamics, the measurement noise and the class of candidate circuits. In a lossy-register test the covering procedure achieved zero perfect continuations in 32 trials.

### Two noise results that must be kept separate

At 10% error, the ordinary procedure achieved 39 perfect continuations out of 40 in the context task and five out of 40 in the opposed-polarity task. The difference concerns which combinations make hidden state observable. The experiment does not show that free control of every pin is necessary for other methods.

*Evidence.* V3, scale study, interaction records, and R1 §3. The observation table reconstructs all six counts and calibration means. The observer was supplied with the measurement procedure.

<!-- page -->

<!-- part APPENDIX   /   LEARNING FROM INTERACTION -->

## F.1. Asking better questions about a machine

A second study allowed resets. A learner pressed buttons, read a terminal light and searched for histories that looked identical under its current tests but diverged after another command. A successful challenge supplied a new test, the continuation that exposed the error. This is the sampled counterpart of the refinement in Section 6.

The learner paid one unit per reset plus the commands actually executed. It cached repeated queries. A proposed challenge joined a known route to a state, a random sequence of two to twelve commands, and a known test. Success meant equality of behavior on the reachable product of the learned and true machines, checked after training.

| How to generate challenges | 64,000 units | 256,000 units |
|---|---:|---:|
| Known history and test | 45 / 120 | 114 / 120 |
| Shuffle each proposed sequence | 9 / 120 | 45 / 120 |
| Match length and randomize symbols | 11 / 120 | 35 / 120 |
| Random words of length 2–22 | 0 / 120 | 3 / 120 |

The 120 trials cover six small network topologies, ten randomizations and two sensor settings. Two settings coincide in 30 cases. Removing these repeats leaves 87, 43, 34 and 3 successes in 90 trials at the larger budget. The controls match parts of the proposal construction. Cache use and the resulting query costs can differ.

### Identification has a cost

The extra structure made it easier to reproduce a useful historical state and to test for a specific difference. It also made the experiment dependent on resets and on previously discovered routes. In a family where a particular nine-command sequence was needed to break silence, just one of 54 runs found it within 64,000 units.

### What was recovered

For the successful small models the post-training checks also identified the hidden counts and command graph up to relabeling. A different procedure for larger networks used prior knowledge of transport rules. Its performance cannot be attributed to the general challenge generator. Both procedures had access to experiments that a controller in a continuing environment might never be allowed to repeat.

*Evidence.* The larger source edition includes Inventing Attributes, pp. 3–6, and the Attribute Discovery Lab. These are earlier reported experiments. The new review did not retrain the learners in this panel.

<!-- page -->

<!-- part APPENDIX   /   LEARNING FROM INTERACTION -->

## F.2. Which observations should share memory?

Here is one model where an optimal memory partition recovers hidden sources exactly. Draw inputs $X_t$ independently from a finite alphabet with full support. A fixed map $h$ selects a source for each input. The response $Y_t$ is the selected source's current sign. Sources are independent stationary fair Markov chains, independent of the inputs. Source $i$ flips each tick with probability $0<r_i<1/2$. Write $\rho_i=1-2r_i$.

Each response is marginally independent of its input, so $I(X_t;Y_t)=0$. The lagged conditional correlation, however, is $\rho_{h(x)}^d$ if $h(x)=h(x')$ and zero otherwise, given $X_t=x,X_{t+d}=x'$ for $d>0$. The population correlations identify the sources.

### The optimal partition for a last-response predictor

Choose a fixed key $g(x)$, predict the last response at that key and then overwrite it with the observed response. Put $p_{ij}=P(h(X)=i,g(X)=j)$, $p_i=\sum_j p_{ij}$ and $q_j=\sum_i p_{ij}$. Stationary accuracy is

$$
A(g)=\tfrac12+\tfrac12\sum_{i,j}
\frac{\rho_i p_{ij}^2}{1-\rho_i+\rho_i q_j}.
$$

**Proof.** Given a current visit to $(i,j)$, the probability that the preceding visit to cell $j$ was $d$ ticks ago and from the same source is $(1-q_j)^{d-1}p_{ij}$. Its expected sign product is $\rho_i^d$. Other sources contribute zero. Multiply by the current mass $p_{ij}$, sum the geometric series and use the identity between agreement and sign product.

For $f_i(z)=\rho_i z/(1-\rho_i+\rho_i z)$, monotonicity gives

$$
2A(g)-1\le\sum_{ij}p_{ij}f_i(p_{ij})
\le\sum_i p_i f_i(p_i)=2A(h)-1.
$$

The first inequality uses $q_j\ge p_{ij}$ and is strict for a cell mixing sources. The second is strict for a source split across cells. Thus the unique optimal partition, up to names, stores one bit per source. The latest sign is also Bayes optimal because its probability of persisting at any known age $d$ exceeds half. Other implementations can realize that same behavior.

*Evidence.* Triad Memory Theorem, fixed-partition result. The argument assumes that each true response becomes known after the prediction. A multiclass rejection would generally leave it unidentified.

<!-- page -->

<!-- part APPENDIX   /   FEEDBACK AND COST -->

## F.3. Feasibility and payoff are different targets

In the Forge production task, a chosen action receives an immediate acknowledgment and may later contribute to a sale. A controller ranks rules for deciding which actions are available. Learning that an action was accepted can remove a suspected obstacle. It does not show that choosing it was a good way to fill an order.

The test used 12 donor histories and 240 sequences of twelve orders per policy. A rule received a score from the log likelihood of actions on successful orders. Other variants also used whether the chosen action was accepted or rejected. All statistics concern actions actually taken.

| How feedback entered the score | Filled out of 2,880 | Rate |
|---|---:|---:|
| Sale alone | 2,401 | 83.37% |
| Equal weights on sale and acknowledgment scores | 1,672 | 58.06% |
| Sale with a penalty for retaining rejected actions | 2,410 | 83.68% |
| Archive fallback | 2,426 | 84.24% |

The equal mix lost 729 orders relative to sale alone. The penalty gained nine, or 0.31 percentage points. A bootstrap over donors gave an interval from 0.00 to 0.94 points for that gain. Individual orders share histories and cannot serve as independent replications.

### What the penalty guarantees

The historical label “veto” refers to subtracting $\ln(19)$ for each observed rejection that the rule still permits. Write $U$ for the sale score and $m$ for that violation count. The fitted criterion before complexity charges is

$$
U-\ln(19)m.
$$

A hard constraint would always choose a feasible option if one existed. A finite penalty guarantees that preference only under an appropriate bound on the competing advantage per violation. No such uniform bound was established. The coefficient for agreement in the equal mixture also depends on the chosen scale.

The large observed effect is the loss from combining the two scores indiscriminately. The weaker evidence for an improvement from a particular penalty does not settle how a learner should combine feasibility and payoff in another environment.

*Evidence.* V3, compound study, Forge, and R1 §3. The edition 4 Forge table counts sales for all ten policies. The interval uses the original paired donor resampling.

<!-- page -->

<!-- part APPENDIX   /   FEEDBACK AND COST -->

## F.4. Geometry of states and cost of wiring

A state metric and a cost of connecting gates apply to different sets. The first can be refined to respect future behavior. The second can guide placement even when it tells us little about the function a group computes.

### A metric on states

Suppose $\rho$ is an ultrametric on the states in Section 6, bounded by one. The least ultrametric dominating $\rho$ and current output disagreement, with every command nonexpansive, is

$$
\rho_*(x,y)=\max_w\max\{\rho(T_w x,T_w y),\mathbf 1[o(T_w x)\ne o(T_w y)]\}.
$$

Each term satisfies the strong triangle inequality. Taking the maximum preserves it. The empty word separates distinct states and the finite state space makes the maximum attainable. Prepending a command restricts the words being tested, so it cannot increase distance. Any admissible metric bounds every term, proving minimality. At thresholds below one this gives the coarsest output-preserving stable refinement of the original threshold partition.

### A cost on gates

The layout study charged for moving signals from producers to readers. Its mesh model measured bit-hops, with activity estimated from earlier blocks. On eight histories, a pooled placement saved 13.54% on fresh instances of returning task families. Fitting on one group of families and scoring on the other gave mean savings of −0.58%. The split withheld families during layout fitting only. Training had already exposed the controllers to all six.

Would the measured relationships reveal which pair of inputs earned a reward? Two copies received identical input words but rewards for different pairwise parities. With capacity released, 18 of 48 matched action models had different final gate records. Only four changed any measured pair strength. The 19 changes among 1,344 entries shared endpoints. In each of the three positive cases, several other pairs changed equally.

> Repeated communication can make a layout economical. Inferring a particular learned relation from that layout requires an additional test of behavior.

*Evidence.* V3, Sharing costs in Triad, refinement lemma and Sections S4–S6. Percentages average per-history ratios. These costs are modeled communication distances. No hardware acceleration is inferred.


<!-- page -->

<!-- part APPENDIX   /   REVIEW GUIDE -->

## G. What was checked

The results span several kinds of evidence. The finite arguments concern all objects satisfying the stated hypotheses. The implementations test selected instances. The experiments estimate performance on particular tasks, often after exploratory work on the same families.

### Mathematical checks

The earlier suite tested 625 ordered full trees with two to eight leaves and a scrambled sixteen-leaf example. It checked 65,808 nonempty Boolean relations through dimension four and recovered 4,352 eligible multiplication tables. It found 104,550 exact two-label instances. For larger cuts it used the criterion in Section 4, which makes agreement there a check of implementation rather than independent evidence for its proof.

The new suite compares the criterion directly with (1) on all 256 maps from the two-bit cube to two-bit codes, using the attained image in each case. It tests 6,496 start and goal combinations. Of the 256 maps, 112 are exact. Separate checks cover the five-state failure, both lamp encodings for three through six switches, and the construction in Appendix E. None of these checks is a proof-assistant certification.

### Experimental checks

| Record | What was repeated in this edition |
|---|---|
| Earlier review | Manifest, summary tables and original finite checks |
| Search budgets | Native sweep, 12,672 matching rows |
| Report projections | Both programs, 112 matching condition rows |
| Saved transfers | 128 comparisons at cycles 12 and 48 |
| Familiar tasks | 80 original controls and 1,400 follow-up rows |
| Later ablations | Paired differences recomputed from recorded trials |
| Competition | Match counts, policy comparisons and credit audit |

Training across the full project was not repeated. The two checkpoint ages cannot verify the trajectory at other ages. Replaying saved states tests consistency with the reported implementation. It gives no new independent training histories.

### How to read intervals

An interval is conditional on the unit named with its experiment. A shared advisor can guide many different players. The resulting variation among players does not estimate variation across independently trained advisors. Likewise, a late intervention on a copied state answers a different causal question from training an entire controller with that component removed.

*Evidence.* The review package includes a verification record, command-line checks, a terminology guide and a claim index. The full edition adds source archives, with both endpoints of the last continuation.

<!-- page -->

<!-- part APPENDIX   /   REVIEW GUIDE -->

## G.1. Finding the underlying records

The identifiers in the evidence notes refer to studies. The numerical references on the next page identify published antecedents. The review package provides the full mapping from study to archive, table and experimental unit.

| Identifier | Topic | Main location |
|---|---|---|
| V3 | Earlier proofs, controller studies and supplements | §§1–16 and appendices |
| I1 | Extra search budget and template counts | §11.1 |
| I2 | Exact and noise-tolerant projection | §12.1 |
| I3 | State interventions at saved ages | §§13.1–13.3 |
| R1 | Response to review and new control experiments | §§9–14 and E–F |
| R2–R3 | Moving cues and composing learned programs | §§14–14.1 |
| R4–R5 | Continued training, retention and capacity | §15 |
| R6–R7 | Sensor reassignment with and without an adapter | §15.1 |
| P1–P5 | Text, calibration, execution and scaling | §§16.1–16.2 |
| F1–F3 | Flight, coefficient fitting and randomized edits | §§17–18 |
| F4–F9 | Shared search policies and transfer | §§19–19.1 |
| L1–L2 | Separate rivalries and a coupled league | §20 |
| L3–L4 | Strategy selection and continuity | §21 |
| L5–L6 | Succession and the role of new outputs | §§22–22.1 |
| L7–L8 | Residual prediction and decision credit | §§23–25.1 |

### Questions for independent review

**Exact abstraction.** Can an established decomposition or update theorem imply T5 or T6 under weaker assumptions? For any counterexample, give the start, permitted goal and both sets of protected coordinates. A three-valued symbol and two protected bits need not induce the same improvements.

**Acquisition.** Compare the effect of hiding a required output in Section 12 with expanding the search in Section 11.1. What equal-cost replacement could account for the same speedup? Specify which cost the original records fail to measure.

**Development.** Reconstruct the eleven-game result and one intervention on its trained policies. Identify the earliest point at which the branches saw different data. Which claim could survive a change in the mixture of games and which requires additional independent training?

*Evidence.* The review addresses the recorded response of 22 December and the independent follow-up of 23 December. Section 26 distinguishes proposed experiments from completed tests.

<!-- page -->

<!-- part REFERENCES -->

## Selected mathematical antecedents

**[1]** C. E. Shannon (1948). A Mathematical Theory of Communication. Bell System Technical Journal 27, 379–423 and 623–656. Entropy and coding under a specified probability law.

**[2]** R. Murgai, R. K. Brayton and A. Sangiovanni-Vincentelli (1994). Optimum Functional Decomposition Using Encoding. Design Automation Conference. Decomposition charts and the number of distinct residual functions. Section 2 uses the transpose convention and explicitly excludes interiors with no legal extension.

**[3]** Z. Pawlak (1982). Rough sets. International Journal of Computer & Information Sciences 11, 341–356. Indiscernibility and lower and upper approximation.

**[4]** M. Winslett (1990). *Updating Logical Databases*. Cambridge University Press. See also A. Herzig, Belief Change Operations, for the possible-models approach to update.

**[5]** E. F. Moore (1956). Gedanken-Experiments on Sequential Machines. Automata Studies, 129–153. Experiments separating states of deterministic machines.

**[6]** D. D'Souza. Algebraic Approach to Automata Theory. Syntactic congruence and monoids. See also J. Rutten, The Method of Coalgebra, chapter 8, for deterministic quotients.

**[7]** D. Blackwell (1953). Equivalent Comparisons of Experiments. Annals of Mathematical Statistics 24, 265–272. Comparison by attainable decision performance.

**[8]** D. G. Horvitz and D. J. Thompson (1952). A Generalization of Sampling Without Replacement from a Finite Universe. Journal of the American Statistical Association 47, 663–685. Inverse-probability weighting. Section 18 derives the randomized two-action version with a baseline.

**[9]** P. Gopalan, P. G. Kolaitis, E. Maneva and C. H. Papadimitriou. The Connectivity of Boolean Satisfiability. Majority closure of bijunctive relations.

**[10]** A. Schrijver. Combinatorial Optimization, Part VIII, Theorem 77.1. Duality of minimal hitting sets as used in T1.

*Evidence.* The references locate standard results and terminology. The internal studies and their limitations are indexed separately. This manuscript makes no claim of priority.
