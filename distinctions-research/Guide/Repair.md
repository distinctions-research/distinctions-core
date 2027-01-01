# The fourth visit

A machine writes a bit on two exposed sites. On any visit, an adversary may overwrite either site or leave both alone. The adversary always writes the same bit, chosen secretly at the start. The reader sees the two sites and its own memory. On a clean visit it must return the bit correctly.

Allow one mistake over the whole run. **How many visits can the writer plan in advance?**

Try three. On the first visit write opposite bits, with the message first. If the reader sees 00 or 11, it has learned the hidden bit. It may have answered incorrectly, but it can repair the next two visits perfectly. On those visits, write two copies of the message. When they disagree, the original must be the complement of the hidden bit.

What if the first pair still contains opposite bits? The reader gets that message right. On the next two visits it still receives two copies. It tries the repair rule for hidden bit zero on the second visit and for hidden bit one on the third. At least one rule is right. The reader can use its memory, yet the writer always follows the same calendar.

A fourth visit changes the problem. On at least one date the writer must choose its code using something that happened earlier. A clock alone can no longer tell it what to write.

What if the reset itself can change? [Waiting for the first fault](FirstFault.md) considers a hidden sequence of rotations, a warning from a neighbor and a reader that must check the rule for itself.

## Count the dates

The [finite policy proof](../distinctions-lean/Distinctions/Observer/Scheduled.lean) allows arbitrary deterministic writing and reading tables and arbitrary private state. A date counts as adaptive if two reachable histories on that date give different writing tables. An unused branch in the program cannot inflate the count.

| Restriction | Sharp limit for a budget of $m>0$ mistakes |
|---|---|
| The answer for each input and fault is independent of earlier history. | At most $2m$ visits. |
| The writing table is scheduled. The reader can remember. | At most $3m$ visits. |
| Both may use memory. | Among $N$ visits, the minimum number of adaptive dates is $\max(0,N-3m)$. |

Why three? On a scheduled date that uses anything except the two words 00 and 11, the adversary can force an error even for a known law. That accounts for at most $m$ dates. For scheduled dates that use 00 and 11, run the two laws in parallel. Opposite messages can be damaged to the same pair. A common answer costs one of the runs a mistake. Together they can afford at most $2m$ such dates. Clean visits keep the two private states together on other dates.

The upper construction uses three private states, meaning unknown, zero and one. It adds the adaptive dates between the initial probes and the two blocks of guesses. While it is still unsure, it probes. Once it learns the secret, it writes two copies. The proof checks every permitted sequence of messages and faults.

## Could a quantum writer keep the fourth date fixed?

Give the machine an arbitrary finite quantum memory. On each visit it applies the same unitary to that memory, two exposed qubits and an incoming bit. The outgoing bit answers the preceding visit. A final zero input collects the last answer. The adversary may reset one qubit to the hidden computational basis state. A reset discards the old qubit. The machine receives no report of what was discarded.

Three requirements matter.

* On a clean gap, the two basis inputs and their equal superposition must come back exactly. Testing the superposition rules out leaving a copy of the input in the rest of the machine.
* Immediately after writing, the private system together with the old answer and any reference must reveal nothing about the fresh qubit. This includes off-diagonal matrix elements. Otherwise the machine could hide the message inside.
* The mistake budget applies to **every possible complete record** of basis inputs, exposures and reported answers, even a very unlikely one.

The [minimum in Lean](../distinctions-lean/Distinctions/Observer/LearnerOptimal.lean) is still $\max(0,N-3m)$ for $m>0$. In fact, a change can be detected by asking a particularly crude question. For a given input, could a measurement of the two exposed qubits possibly give 01? Ask the same question about 00, 10 and 11. Count the dates when any answer varies with the public past. A change of relative phase alone goes unnoticed by this test.

### Where the two words come from

[Two uses of the collision](../distinctions-lean/Distinctions/Observer/CollisionCut.lean) identify a reader and a writer on the states the device can reach. Fix one reset law. If the next answer cannot be wrong, the reader must perfectly separate the two messages after every allowed reset. The [one-visit proof](../distinctions-lean/Distinctions/Observer/PerfectVisit.lean) combines those orthogonality equations with erasure. Only 00 and 11 remain, one for each input. Even their assignment to the two inputs must agree across the occupied subspace. Apply the same argument to the sum of two vectors to see why.

Now compare two runs. For the picture, assign 11 to message one and 00 to message zero.

![The first run loses its first one and the second loses its last zero. Both show 01. A common answer gives one run a mistake.](../Reader/reset.svg)

The first writes 11 and loses the first qubit to zero. The second writes 00 and loses the second qubit to one. Both show 01. Could their private memories still give them away? [Erasure forces the same possible private states](../distinctions-lean/Distinctions/Observer/QuantumDate.lean) after conditioning on any common answer. The runs can continue together, and one just made a mistake.

The proof tracks the span of all amplitudes compatible with a public record. It includes both hidden components of a reset. [Summing the squared norms](../distinctions-lean/Distinctions/Observer/QuantumHistory.lean) gives a positive weight exactly when that span is nonzero.

Give the two laws different budgets $m_0,m_1$. The [calendar bound](../distinctions-lean/Distinctions/Observer/CollisionSchedule.lean) permits at most

$$
m_0+m_1+\min(m_0,m_1)
$$

fixed dates. The two matched words cost the paired runs one error between them. Any other fixed pattern lets **either** law force a mistake. Even the cheaper question “could some input and fault cause an error?” can have a history-independent answer within each law on at most $m_0+m_1$ dates.

### A gate that meets the bound for equal budgets

A three-state controller can forget how it reached its current state. A reversible gate must keep enough information to go back. The [permutation](../distinctions-lean/Distinctions/Observer/LearnerGate.lean) appends one record to a private tape on each call. The tape length tells it the date. Clean inputs leave the same record whichever bit was returned. Other inputs can also leave the damaged word.

Along a public reset history the [occupied space stays one-dimensional](../distinctions-lean/Distinctions/Observer/LearnerExposure.lean). Each address gives a definite exposed word for each input. This is why the machine attains the same number of changes even if we compare the full exposed states.

[One extra private bit](../distinctions-lean/Distinctions/Observer/LearnerReversal.lean) gives the permutation a time reversal that fixes the launch. The [Hamiltonian construction](../distinctions-lean/Distinctions/Observer/LearnerSpectrum.lean) resolves the doubled permutation into frequency components. One unit of evolution under a fixed Hermitian generator performs the collision. The proof places no locality restriction on this generator. The tape also leaves open how much private memory is necessary.

A [separate amplitude bound](../distinctions-lean/Distinctions/Observer/LearnerPaths.lean) allows finite products of noise operators on one site per gap if every factor preserves the same basis ray. It excludes records over budget. The minimum above uses the two reset laws.

## Three operations on a qubit

A different question also has an answer of three. Suppose each pair of opposite points on the Bloch sphere can be brought closer by some sequence of available operations. The sequence may depend on the pair. Is there one sequence that contracts **all** distances by a common factor below one?

Yes. With affine maps of the Bloch ball given by finite Kraus matrices, [three individual operations suffice](../distinctions-lean/Distinctions/Observer/NoiseQubit.lean). One example explains why two can fail. Dephasing keeps the vertical axis and removes the other two coordinates. A Hadamard rotation exchanges the vertical and first axes and reverses the second. Dephase, rotate, then dephase again. The final point is the center for every input. [Each shorter word](../distinctions-lean/Distinctions/Observer/NoiseWordExample.lean) preserves the distance between some opposite points.

The [general argument](../distinctions-lean/Distinctions/Observer/NoiseWord.lean) on a real ball of dimension $d$ takes at most $d(d+1)/2$ letters. Look at directions that survive every word of length at most $k$ without losing length. If that space ever stops shrinking before it reaches zero, all operations preserve it forever. This gives a bound on how long the next decrease can take. Iterating a strictly contracting word approaches a replacement by its fixed point. Its contraction factor controls the speed.

### Why the order of the reset tests matters

In a comparison of two histories, a complex matrix records the cross terms between their encoded states. For replacement targets $(0,0)$ and $(+,+)$, taking the products in one order tests only 14 of the 16 dimensions. The [kernel calculation](../distinctions-lean/Distinctions/Observer/ResetRank.lean) exhibits both missing directions. Reversing the order as well gives rank 16 **on the same matrix**. Two histories can supply different matrices.

The [two-site argument](../distinctions-lean/Distinctions/Observer/ResetAlternatives.lean) starts with a nonzero witness, both orders of cross-site zeros and vanishing partial traces. Distinct compatible laws must change both targets to orthogonal rays. At most two laws survive. Deriving those simultaneous constraints from the histories after the first error remains the missing step.

### Can both local bases move?

There is a separate constraint on encodings made of product states. Suppose one message uses two unit spinors and the other uses their orthogonal complements. Permit the spinors, private vector and relative phase to depend on history. Now test erasure on the cross terms **between** histories.

[One site has a fixed ray](../distinctions-lean/Distinctions/Observer/MovingCode.lean). The other site's Bloch vectors lie on a common great circle. To see the first constraint, compare two histories. Their off-diagonal erasure equation forces agreement on at least one site. If a pair differs on the first site, every third history must agree with them on the second. The circle follows by taking three histories at a time and showing that the oriented volume of their three Bloch vectors vanishes. These hypotheses concern product codes across histories. They are stronger than testing each history in isolation.

## A launch can come back

Suppose a machine normally waits for a trigger. An early launch can pass through the rest of the machine and return to the waiting space. Recording whether it launched would change the experiment. A probability computed for the recorded history can therefore miss interference in the actual output.

One way to compare the two experiments is to multiply each visit to the marked input by the same phase $z$. For a run of $n$ steps, choose $z$ uniformly from the $m$th roots of unity with $m>n$. Keep it fixed for that run. Every path that visits the mark contributes a positive power of $z$ of degree at most $n$. [Averaging the output vector](../distinctions-lean/Distinctions/Observer/PhaseFilter.lean) kills every such term.

Write $x$ for the nominal input and $P_i$ for the trigger projection at step $i$ in nominal coordinates. Set $y_0=x$ and $y_{i+1}=y_i-P_i y_i$. Let $D$ be the mean **squared distance** of the full runs from the nominal output. The [exact identity](../distinctions-lean/Distinctions/Observer/MarkedReturn.lean) is

$$
D+\|x-y_n\|^2+\sum_{i<n}\|P_i(2x-y_i)\|^2
=4\sum_{i<n}\|P_i x\|^2.
$$

The last two terms on the left measure exactly how much slack remains in the upper bound for $D$. The proof uses [orthogonal splitting at each step](../distinctions-lean/Distinctions/Observer/QuietBranch.lean). The marked and ordinary columns preserve total squared norm. A new launch is orthogonal to the ordinary output and lies in the next marked input. The projections can fail to commute.

[What it costs to prepare the apparatus](Supply.md) · [Hidden pairings](Pairings.md) · [Earlier repair bounds](../Books/REPAIR.md)
