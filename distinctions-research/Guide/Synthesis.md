# What has to survive the next encounter?

Imagine that every instrument on a bench gives the same readings on two boxes. You send both through a repair machine. At the far end a technician can tell them apart with certainty.

There are two obvious explanations. The bench missed a difference, or someone gave the technician extra information. The more interesting possibility is that **the work the repair machine owes you forces it to preserve the very difference your bench missed**.

[Try the experiment](../Reader/bit.html) · [Inspect the proof](FourQuestions.md) · [Find the open problem](Frontier.md)

## Begin at the far end

The original [question about memory](../Lean/Distinctions/Observers.lean) was how much of the past a system needs to carry. Hand me a list of possible future experiments, and I can group histories together whenever every continuation gives the same answer. A record of the group is enough.

A population has a harder job. Its next experiment may depend on whether two carriers can still meet, whether their instruments agree and whether they can spare the material to make a record. Each of these can change during the encounter.

There is a useful case in which we can calculate survival without guessing a list of tests. Let $T$ be one repeated operation on a compact space of preparations. Suppose it never increases distances. The distance between two preparations can fall at every step. How much of the original difference will be left after arbitrarily many steps?

$$
\lim_{m\to\infty} d(T^m x,T^m y)=d(Px,Py).
$$

The [return theorem](../distinctions-lean/Distinctions/Observer/WitnessCore.lean) constructs $P$ from the operation itself. Its image consists exactly of the states with arbitrarily long pasts. On this image the same operation runs reversibly and preserves distances. The boxes can keep moving forever. Only their separation has to settle.

This gives a precise test of a proposed description. Do its readings distinguish exactly those preparations that stay apart?

## The missing entry on the bench

Give each owner two switches, $X$ and $Z$. Record the mean sign on each switch and the four means obtained by multiplying one sign from each side. In the [two-axis example](../Reader/bit.html), **all eight numbers can be zero while a joint test still tells the boxes apart perfectly**.

The mathematical step that changes the story is small. A positive unital map that fixes two commuting sharp questions also fixes their product. Pair the first switches across the bench and then the second switches. The two resulting products commute. Multiply once more. This last test sees the difference that the eight readings miss.

Here is how that constrains geometry. In the [real matrix model](FourQuestions.md), require only two chosen questions on each side to survive. Give the bench every individual axis and every cross-pair product. Suppose no pair with matching initial reports stays a unit apart forever. Then each owner must have **exactly three axes**, with one relative orientation. Drop one duty and a checked two-axis counterexample works.

There are two routes to three in this collection. The [earlier argument](Memory.md) asks what motions and reversible recording devices a pair of memories supports. This one assumes two commuting Clifford families and access to all real density matrices. It asks what information survives one repeated operation. The routes have different premises. Neither count establishes the dimension of physical space.

There is also an exact answer to the question about descriptions. Protect **all** the individual axes in the real matrix model. With faithful matrix coordinates and the same exclusion of a missing perfect distinction, the [complete report list](../distinctions-lean/Distinctions/Observer/WitnessComplete.lean) agrees precisely when the two preparations approach one another. Even a tiny permanent discrepancy would give a way to prepare a perfectly distinguishable pair.

## Can the next owner see it?

A permanent distinction may be out of reach. The [interrupted exchange](Resident.md) gives a case where the interaction itself puts an answer on the outgoing signals.

Two signals start an exchange, each passes through another job, and a new pair of sites finishes the exchange. Under the specified routing and sector laws, a private choice at the sites reduces to a sign control. Send in opposite signals. Each outgoing signal alone looks completely random. The product of two ordinary readings measures the control.

Why would everyone use the same sign? One successful route and a change to one intervening job force a commuting family of matrix blocks. That is enough to find **an independent pair of resident inputs** exposing any wrong sign. On that pair a particular prediction succeeds only one time in four. A guarantee of doing at least as well as chance on every independent pair forces the same sign throughout. The success rate becomes exactly three quarters.

That argument moves the physical question to preparation. Who can arrange the two routes and provide those inputs while the jobs are still running?

## One encounter can help arrange another

There is a partial answer in [The Fourth Turn](FourthTurn.md). The same two-bit discrepancy steers the job and changes its quantum state. In a finite array of encounters, a job that makes three particular turns and goes straight in between must make the fourth. At spans 2, 4, 8 and each subsequent doubling the imprints cancel exactly up to a common sign. The local rule has no input for the length of the trip.

The rule comes with a graph, three occupied ports and a specified response to a disagreement. It gives an exact conditional guarantee. The [exact count at every span](Trip.md) gives only one qualifying trip in 32,768 starts at span four. That is why the next question concerns the rate at which useful encounters occur.

## What the population can afford

A group can give the same public answer while its members carry very different obligations. The distinction matters most when the members are replaced. Consider four tempting ways to declare success too soon.

| Observation | What could still go wrong? | What the proof needs |
|---|---|---|
| A damaged pair agrees again. | Even an [optimal repair](Disagreement.md) can put two failures back into circulation after a run of quiet visits. | An intact packet, stationary counting and a fixed ratio of quiet states to launch states. |
| Every previously aligned site stays aligned. | On the [seven-label device](Merger.md) this protection forces a positive average failure floor on every three-date window. | A fixed inverse neighborhood and uniform launch. The more general bound charges correlations in the launch. |
| Neighboring signs almost always agree. | A [traveler on any preset path](Fixation.md) can still change signs infinitely often with probability one. | An infinite line, spatial ergodicity, same-date sign symmetry and vanishing disagreement along translates of the path. |
| Every checked meeting gives a valid record. | The [returning traffic](RecurrentArrow.md) can admit a preparation that already contains future answers. | A reversible wave rule and the specified local and overlap tests. Inferring an energy cost needs additional physics. |

These examples concern different systems. A finite device with a local inverse and an infinite random population have different ways to move a record out of sight. Even the word *agreement* needs a date and a reader.

## When the job itself trains the next reader

A four-port load gives us a way to try the experiment with classical signs. The three current readings look uniformly random whether the population agrees or disagrees. Try using those readings to deliver the load. The two populations immediately differ in what they can earn.

On a hit the gate exchanges the jobs and leaves a trained reader in the group. Enough hits make future hits more frequent. [The delivery that trains the next reader](Recruitment.md) follows the same group through startup, full turnover and billions of further attempts. A reverse exchange both installs a random reader and restores a charge. Giving the account unlimited storage cannot save the group if those reversals are too frequent.

The next step depends on what a reader must recognize. Agreement with a stranger suffices for this load. A [surviving place](Places.md), an [earlier collision](Evidence.md) and a [verdict about the previous job](Reunion.md) each need more specific evidence.

## The experiment I would run next

Start two populations from independently drawn material. Let the ordinary encounters build their readers. At a late date select two histories that agree on everything those readers currently report. Give the successors the same pending work. Can one group finish a job the other cannot?

If so, identify the missing distinction by the first job that uses it. Then repeat the experiment after the carriers turn over. Charge the population for every blank register, reference, route and repair it needs. Count jobs completed per site per unit time and the reserve left to train the next carriers. An external auditor can score the experiment. The auditor must have no way to route jobs or supply the missing sign.

The [replacement model](../THEORY.md) already shows why this last accounting matters. There is an interval of encounter rates in which agreement spreads but the population runs out of resources. The four-port model supplies a mixer and an address-sensitive load. The missing step for the quantum experiments is to build the required preparations and routes during service, while preserving every pending job and funding the means of meeting again.

[Open questions](../maps/PROBLEMS.md#self-maintenance) · [Proof dependencies](../maps/renewal.tsv) · [Reproduce the checks](Formalization.md)
