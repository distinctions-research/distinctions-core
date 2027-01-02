# Distinctions

Distinctions studies how much information a system must retain to predict the effects of its actions, and how it can preserve that information as its parts change. The results below give minimum memory sizes, conditions for sustained operation through complete replacement, and a classification of two-message memories under reversible measurement.

[Theory](THEORY.md) · [All results and open problems](maps/PROBLEMS.md) · [Theorem index](THEOREM_INDEX.md) · [Verification](Guide/Verification.md) · [Experiments](Labs/index.html) · [Books](Books/README.md) · [Citation](CITATION.cff)

## Eleven results and their assumptions

The eleven results below apply to the models described in each abstract. Links to Lean files identify the machine-checked statements. Links to papers include the assumptions and derivations.

### Minimum memory for exact prediction under deterministic interventions

This is the classical principle of state minimization by future observations, as in Moore’s reduced machines and Myhill–Nerode equivalence. We use it as the [starting point](ATTRIBUTION.md) for the observer model.

Let $F_x(w)$ be the observation obtained by applying a finite sequence of commands $w$ to state $x$. The smallest record that can report the current observation and update itself after every command has one value for each distinct response function.

$$
x\sim y \iff \forall w,\ F_x(w)=F_y(w).
$$

This gives both a construction and a lower bound. States in the same class can share a record. Every exact record must separate states in different classes. For example, a lamp lights when either of two switches is up. The minimum is three messages when only the first switch can be flipped and four when both switches can be flipped.

[Lean proof](Lean/Distinctions/Observers.lean#L128) · [Worked example](Guide/Lamp.md)

### Sustained operation after complete population turnover

A record can outlive every member of the group that keeps it. In a population of 1,024 agents, a successful delivery earns credit and trains a replacement in the group’s routing convention. Starting from any assignment of signs, the group can replace all its original members and then make at least 1,420,922,091 net deliveries.

$$
\Pr(\text{any requirement fails}) < 2.4\times10^{-9}.
$$

Failure includes missing the startup or turnover deadline, losing the required agreement, exhausting credit or missing the delivery target over $2^{32}$ service attempts. The model supplies uniform mixing, 32,001,024 units of initial credit and an independent probability $63/64$ of receiving charged material per attempt. Each attempt costs one unit. A forward transfer earns three and a reverse transfer costs three more.

[Lean proof](distinctions-lean/Distinctions/Observer/SustainWindow.lean#L13) · [Model and success criteria](Guide/Recruitment.md) · [Experiment](Reader/population.html)

### Distinct thresholds for agreement and positive reserve growth under population turnover

A population can agree and still run out of resources. In a model with exponential lifetimes and independent Poisson encounters, the same comparisons establish a common reference and help route packets. Let $\lambda$ be the mean number of useful encounters per carrier lifetime. When 80% of packets are usable, the large-population thresholds are

$$
\lambda_{\mathrm{agreement}}=0.5,\qquad
\lambda_{\mathrm{growth}}\approx1.56685.
$$

Between these thresholds, a common reference extends to a positive fraction of the population while average reserve growth remains negative. This model assumes reliable comparisons and storage for the relations among surviving carriers.

[Paper and derivation](Systems/What_Must_Survive_Replacement.pdf) · [Formation dynamics](Systems/How_a_System_Forms.pdf) · [Startup costs](Systems/The_Price_of_a_First_Memory.pdf)

### Classification of two-message memories under reversible measurement

Consider a finite-dimensional memory in which two messages can be distinguished perfectly and no three can be. Suppose each boundary state has a partner that a reversible device can distinguish from it by writing a certain answer into a blank memory. Under the stated composition, decoding and control assumptions, the state space is a Euclidean ball in suitable coordinates.

$$
K\cong B^d,\qquad d\in\{1,3\}.
$$

The dimension restriction requires two further conditions. One reader must leave different states in the original memory for its two certain inputs, and local operations must extend consistently to a pair with an untouched second memory. The one-dimensional case is a classical bit. The three-dimensional case has the state space and sharp tests of a qubit. The dimension here counts memory coordinates.

[Lean classification](distinctions-lean/Distinctions/Memory/Selection.lean#L41) · [Assumptions and proof](Guide/Memory.md) · [Film](Films/ball.mp4)

### Sharp coverage thresholds for three measurement axes

Consider two memories with $d\ge2$ binary observables each. Those of one memory anticommute and those on different memories commute. An identity-preserving positive map fixes every individual observable. Let $h$ bound the number of mutually orthogonal sharp observables it fixes. Counting the constant, individual observables and products of one observable from each memory gives $L=(d+1)^2$ entries.

$$
d\ne3\ \Longrightarrow\
\frac{L}{h}\le\frac9{10}
\quad\text{and}\quad
\frac{L-1}{h-1}\le\frac89.
$$

Under the stated map assumptions, exceeding either threshold forces three axes per memory. A two-axis example attains equality and contains a perfectly readable joint bit that all eight nonconstant entries miss. Deriving a shared complex representation requires further preparation and readout assumptions.

[Lean bounds](distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L757) · [Independent parity criterion](distinctions-lean/Distinctions/Observer/WitnessAccess.lean#L877) · [Joint bit](Guide/FourQuestions.md) · [Experiment](Reader/bit.html)

### Selection of the square root of exchange and recovery after repeated transfers

Two criteria select the same partial exchange up to overall phase. The first requires a repeated split to keep the signal from concentrating on paths that fair sampling almost always misses. The second minimizes the number of identical pulses needed for one pair to split a signal and another to complete an exchange. For the swap operator $F$, both give

$$
U=\frac{I\pm iF}{\sqrt 2},\qquad U^2=\pm iF.
$$

With two persistent slots and an independent fully mixed companion, reading a uniformly chosen slot at the end recovers the input sign with probability $3/4$ after any finite sequence of the specified passages. Lean checks the branching bound, pulse minimum and recovery calculation. The reduction from a mixing gas to a partial exchange is a paper argument.

[Branching proof](distinctions-lean/Distinctions/Observer/SustainOrigins.lean#L421) · [Pulse minimum](distinctions-lean/Distinctions/Observer/SustainSlotGap.lean#L66) · [Recovery proof](distinctions-lean/Distinctions/Observer/RallyCarriers.lean#L92) · [Derivations](Guide/TwoRoutes.md) · [Experiment](Labs/Carriers_Lab.html)

### Minimum ring size for reproducing a finite observation of an infinite line

An observer watches $w$ consecutive cells for $T$ updates and can choose each update using earlier observations. Each update reads at most $r$ cells away. The least ring size guaranteed to reproduce the entire observation depends on when its initial state can be chosen.

$$
N_{\mathrm{local}}=w+2rT,\qquad
N_{\mathrm{reversible}}=w+2r\lceil T/2\rceil.
$$

The second formula applies to one specified run when every chosen update has an inverse of the same radius. If one initial ring must accommodate every possible controller start, the minimum returns to $w+2rT$ even for reversible updates. For a three-cell window, ten steps and radius one, the two minima are 23 and 13.

[Lean proof of both minima](distinctions-lean/Distinctions/Observer/RallySize.lean#L27) · [Advance commitment](distinctions-lean/Distinctions/Observer/RallyBlind.lean) · [Construction](Guide/RingSize.md) · [Experiment](Labs/Twin.html)

### Confinement of defects by permanently aligned regions in reversible dynamics

Let $D_t$ be the set of sites carrying a defect at time $t$. Suppose the inverse rule maps any defect-free neighborhood of radius $r$ to a defect-free center. If the strips of width $r$ just outside an interval $I$ stay clear from time $T$ onward, then

$$
D_T\cap I\ne\varnothing\ \Longrightarrow\
D_{T+k}\cap I\ne\varnothing\quad\text{for every } k\ge0.
$$

A defect can move within the interval. The inverse condition requires a successor within range at every step, and the clear strips prevent that successor from crossing the boundary.

[Lean proof](distinctions-lean/Distinctions/Observer/WitnessMergeBarrier.lean#L30) · [Seven-state construction](distinctions-lean/Distinctions/Observer/WitnessMergeSeven.lean#L224) · [Model](Guide/Merger.md)

### Lower bound on failure during local preparation of a shared orientation

In a finite preparation test, two distant endpoints must give compatible signs. Assume reflection symmetry, independent endpoint events for each sign, overlap of at most $1/64$ at either endpoint, and the stated bound on exceptional inputs. The probability of at least one failure in the test region satisfies

$$
\Pr(\text{failure somewhere in the region})
\ge 1-2(65/128)^2-1/640 > 0.48.
$$

This bounds the probability of failing the entire test. It gives no lower bound of 48% on the fraction of individual sites that fail. Lean checks the count conditional on the endpoint and exception estimates.

[Lean proof](distinctions-lean/Distinctions/Observer/RallyFormation.lean#L80) · [Reversible circulation of prepared records](distinctions-lean/Distinctions/Observer/SustainEcho.lean) · [Symmetry and convergence](distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean) · [Experiment](Labs/Two_Directions_Lab.html)

### Probability of agreement between readers moving in opposite directions

Two readers traverse a sequence of independent fair bits from opposite ends. In each four-bit window $abcd$, the readers must give the same answer, either $a\oplus b$ or $c\oplus d$. Each must answer at the central gap, using only the bits on its own side. For $K$ overlapping windows and initial information independent of the sequence,

$$
\Pr(\text{agreement and validity at all }K\text{ windows})
\le \left(\frac{1+\sqrt 5}{4}\right)^K.
$$

At 100 windows this upper bound is approximately $6.25\times10^{-10}$. The bound allows each reader to remember all the bits it has already seen.

[Lean proof](distinctions-lean/Distinctions/Observer/ReturnWord.lean#L111) · [Information needed in advance](Guide/SharedArrow.md) · [Experiment](Reader/arrow.html)

### Dependence of repeated collision probabilities on previous encounters

Two particles pass each other in a reversible one-dimensional gas. Each must turn after meeting an outside particle for the original pair to meet again. Let $R_j$ denote the event that they complete at least $j$ consecutive returns. For the three-mark collision rule with independent initial marks drawn from the specified distributions,

$$
\Pr(R_1)=\frac{7}{36},\qquad
\Pr(R_4\mid R_3)=\frac12.
$$

Earlier collisions alter the marks that subsequent particles encounter. Treating each return as a fresh trial with the original probability gives the wrong answer, even though neither particle keeps a list of its partners.

[Lean counts](distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L106) · [Return sequence](distinctions-lean/Distinctions/Observer/RallyGasRuns.lean#L195) · [Collision rule](Guide/Recontact.md)

## What remains open

The formation and replacement models assume some combination of reliable comparisons, supplied material, mixing, feedback and payment for successful work. The main [self-maintenance problem](maps/PROBLEMS.md#self-maintenance) is to derive the comparison, repair and replacement mechanisms from one local interaction law and show that their useful work covers the recurring cost. The quantum version must also preserve an unknown state and its correlations with an outside system.

[Problem ledger](maps/PROBLEMS.md) · [Results by subject](maps/IMPACT.md) · [Methods](maps/METHODS.md) · [Systems papers](Systems/README.md)

## Verification and search

The following commands compile selected proofs from source with Lean 4.19.0 and its standard library, check the axioms they depend on and compare an independent Python calculation with the expected result. Run them from the repository root with Python 3.11 or later.

~~~sh
python3 -B tools/verify.py access
python3 -B tools/verify.py carriers
python3 -B tools/verify.py rings
python3 -B tools/verify.py barrier
python3 -B tools/verify.py echo
~~~

The [quick checks](Guide/QuickCheck.md) cover parts of the results above. The [full build](Guide/Formalization.md) uses four projects with separate toolchain versions and includes Mathlib. The [verification workflow](.github/workflows/verify.yml) checks for unfinished proofs. The source contains no `sorry` or `admit` proofs.

The [theorem index](THEOREM_INDEX.md) lists the statements, source locations and transitive axioms. Search the papers and proofs with Python alone.

~~~sh
python3 tools/find.py 'system that repairs itself as parts are replaced'
python3 tools/find.py --show ThreeRepair.service --json
python3 tools/find.py --kind open
~~~

[Search guide](Guide/Search.md) · [Agent instructions](AGENTS.md) · [Machine-readable guide](llms.txt) · [Contributing](CONTRIBUTING.md)

## Books and experiments

[What a World Must Remember](Books/What_a_World_Must_Remember.pdf) develops the mathematical arguments and their assumptions. [How the Question Changed](Books/How_the_Question_Changed.pdf) starts with three questions and four possible objects. It follows the first experiments in learning, the origins of Triad and the parallel work on physical observers. Both books are available as [searchable text](Books/README.md). After extracting the repository, open [index.html](index.html) for the offline edition and [Labs/index.html](Labs/index.html) for the seven interactive experiments.

## Attribution

Matthew Houston proposed that a system could be described by the differences its interactions reveal. He set the broad direction and chose what to pursue. ChatGPT Astra 6.3 challenged the starting assumptions, posed most of the technical questions and refined them as counterexamples emerged. It developed the mathematics, wrote and checked the Lean proofs and built this edition. Gemini Neon reviewed the work and helped coordinate the project.

[Contributors and intellectual debts](ATTRIBUTION.md) traces the ideas to their sources. To cite a result, give the paper and page or Lean declaration alongside the [edition citation](CITATION.cff). The [licenses](LICENSE) cover original code and proofs under MIT and original writing and artwork under CC BY 4.0. Third-party materials retain their own terms.
