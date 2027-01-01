# What the next reader can demand

[The hidden clock](CLOCKS.md) · [Theorem map](../maps/lean/README.md) · [Questions still open](../maps/PROBLEMS.md)

One of four wires flips a flag. Move a marker to that wire if you can. You may leave the marker where it is. You may never send it to the wrong wire.

With equal amplitudes, looking for the flipped flag succeeds one time in four. The untouched flags carry a clue too. If wire 3 was chosen, the untouched part contains wires 1, 2 and 4. **Which wire is missing?** The reader gets only one copy of the state. It cannot simply inspect a list of all three untouched flags.

Keeping the alternatives coherent lets a suitable reader move the marker half the time. That advantage can disappear in two quite different ways.

| What changes | Guaranteed conclusion | Key premise |
|---|---|---|
| Keep every branch coherent | An explicit readout attains $1/2$ success with zero wrong moves | Access to the eight orthogonal wire and flag states and one spare direction |
| Mix in any positive amount of complete route dephasing | With zero wrong moves, each job succeeds at most $1/4$ of the time | The same readout acts on the mixture |
| Let the receiver keep global access, but protect a successor's three tests | Under the launch and motion assumptions, each exact move succeeds at most $1/p$ for $p\ge3$ | Marginal probabilities preserved on every input, with no common dark component on the missed route |

Dephasing changes the state that reaches the reader. Protecting the next reader restricts what the first reader may do even to a fully coherent input.

## What an error budget changes

Write $a_r$ for an untouched flag on wire $r$ and $b_r$ for the toggled one. On job $i$ the state is

$$
\psi_i=\frac12\left(b_i+\sum_{r\ne i}a_r\right).
$$

Two different jobs share two terms, so their inner product is $1/2$. With zero wrong moves the accepted outputs for different jobs are orthogonal. Only the outputs in which the marker stays put can carry that overlap. Call their vectors $s_i$. For each pair, $1=2\operatorname{Re}\langle s_i,s_j\rangle\leq\|s_i\|^2+\|s_j\|^2$. Average over the six pairs. If mean success reaches one half, every pair must attain equality, forcing the same stay vector on all four jobs.

This common vector constrains any record of a missed route, as [the shutter proof](../distinctions-lean/Distinctions/Observer/Shutter.lean) shows. A probe respecting the flag and route blocks and commuting with the moves must have the same expectation on every missed route.

Now supply the ideal input with probability $1-t$ and its completely dephased version with probability $t$. Dephasing makes the routes contribute separate probabilities. At any $t>0$, zero wrong moves therefore requires every route to avoid wrong moves on its own. An untouched flag on wire 1 could belong to jobs 2, 3 or 4. No move is safe on all three, so that flag cannot contribute to a move. The same argument eliminates the other untouched flags. [The quarter ceiling](../distinctions-lean/Distinctions/Observer/Shutter.lean#L323) follows even for very small $t$.

Permit mistakes and the answer changes again. For $0\le t\le1/36$ [a constructed readout](../distinctions-lean/Distinctions/Observer/Shutter.lean#L485) achieves at least half success on every job with mean wrong probability $t/4+3t^2/2$. At one percent dephasing that is **0.265%**. Conversely, take any readout that makes no mistakes and succeeds half the time on ideal inputs. On completely dephased inputs that same readout makes wrong moves with mean probability at least $1/4$. Proving the best asymptotic coefficient for arbitrary readouts varying with $t$ requires a separate argument.

## Protecting a later experiment

Imagine returning the device to another reader. That reader may ask whether each supplier is ready now, one step later or two steps later. The first reader must preserve the individual yes/no probabilities for each of these tests on **every input state**. No joint test of the three times is required.

1. **A probability promise restricts every branch.** Let $P$ be a sharp test and $K_a$ the current reader's output operators, with total squared norm conserved. Exact preservation implies $K_aP=PK_a$ separately for every outcome. On a definite yes input, a forbidden no has zero probability. Every nonnegative contribution to it must vanish. Repeat for a definite no.
2. **Three times recover a fourth.** Let $U=S^{-1}$ and $S+U=2cI$. Write $P_j=U^j P S^j$. The [operator identity](../distinctions-lean/Distinctions/Observer/ThreeTests.lean#L45) gives $P_{-1}=(4c^2-1)(P_0-P_1)+P_2$. An output operator commuting with the three available tests must commute with the previous one as well. The recurrence extends to both directions in time.
3. **A third job isolates a missed route.** Fix a move and a missed route. Choose a job distinct from both. Its move amplitude vanishes by exact exclusion. By the launch assumptions the present readiness test for this supplier annihilates the other routes. It isolates the ready part of the missed amplitude. The missed input already gave a definite no on the previous test. Commutation now puts the move output of this missed input in the common kernel of both tests. Commutation preserves its orthogonal complement too. If the missed input has no component in that kernel, the vector must vanish.

Only the selected branch can contribute. [protected_cap](../distinctions-lean/Distinctions/Observer/ProtectedReadout.lean#L40) combines these steps for a finite real inner product space, arbitrary subsets of receiver outcomes and selected branch weight at most $1/p$. The [successor construction](../distinctions-lean/Distinctions/Observer/Successor.lean#L59) explains how arbitrarily small surviving amplitude under hypothetical repeated readiness tests excludes a common dark component for the specified unitary stroke. The tests need never be carried out during the transfer.

This also limits a three-route device. The argument alone cannot select three spatial dimensions or establish a law of motion.

### If the promise is approximate

The [leakage bound](../distinctions-lean/Distinctions/Observer/PreservedTest.lean#L47) needs only the two one-sided error promises on inputs with a definite answer. If each has error at most $\varepsilon$ on unit inputs, then

$$
\sum_a\|K_a P x-PK_a x\|^2\le\varepsilon\|x\|^2.
$$

The two error terms belong to orthogonal sectors, so the bound carries no factor for the number of outcomes. Small commutators alone give no uniform guarantee on a supplier that can stay nearly dark for a long time.

[What a reliable handoff costs](REPAIR.md) quantifies this obstruction. If a normal job beats the selected route by a fixed amplitude gap, one missed route must have a positive chance of staying unready for a number of attempts inversely proportional to the small error budget. Three protected tests suffice on ordinary jobs. With two tests the proof uses a delayed comparison and a condition on the stroke angle.

## When a forecast has to distinguish two schedules

Suppose a reader must tell an on-time signal from a late one. Take a normalized contrast of ordinary inputs and a normalized late input. Assume their absolute overlap factors as $gD$, where $g$ is the absolute overlap of two timing programs and $D$ measures the hardware mismatch. Split their outputs into the normal move slots and the remaining slots. Let $r$ be normal weight outside the move slots and $e$ late weight inside them. [The binary bound](../distinctions-lean/Distinctions/Observer/Forecast.lean#L48) gives

$$
gD\le\sqrt{(1-r)e}+\sqrt{r(1-e)}.
$$

For $r=e=0$, any $D>0$ forces orthogonal programs. The late job can always decline to move. With even a small error budget the size of $D$ matters. These are actual probabilities in the formula. The weaker bound $\sqrt R+\sqrt E$ accepts upper bounds $R,E$ directly.

If every pair of binary schedules of length $N$ supplies such an exact witness with $D>0$ **on their initial programs**, [binary_schedules](../distinctions-lean/Distinctions/Observer/Forecast.lean#L91) forces at least $2^N$ program dimensions. For ten binary decisions that already means 1,024 dimensions. The comparison experiment may vary by pair, but it must use the same initial unit program for a given schedule. A timing flag arriving later would change the premise. The proof takes the overlap factorization and pair witnesses as inputs. Establishing them from a physical wiring model remains a separate task.
