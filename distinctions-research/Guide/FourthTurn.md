# Three turns force a fourth

A job turns left, stops at a second site, waits and turns right. Nobody counts how far it went. Yet the length of this trip decides whether the job comes back intact.

**The last turn is compulsory at every positive span.** Recovering the original quantum state is more selective. At spans 2, 4, 8 and every subsequent doubling, the four imprints cancel up to a common sign. At every other positive span, the finite model has equally many qualifying patches with and without cancellation.

[Scale law](../distinctions-lean/Distinctions/Observer/WitnessTurnResult.lean) · [Restoration with a reference](../distinctions-lean/Distinctions/Observer/WitnessTurnJob.lean) · [How to count a patch](../distinctions-lean/Distinctions/Observer/WitnessTurnPopulation.lean)

## Which trip counts?

Each encounter has a public pair of bits $e$ and a private pair $h$. A single disagreement, 01 or 10, cycles the three ports and applies one of the Pauli operations $X$ and $Z$. With 00 or 11 the job keeps its direction and state. There are three occupied paths. A job can travel left, travel right or return to the same column after two time steps.

Put the right column at $d$ and the left at zero. Count the age of a reading backwards in local visits. A horizontal step to the right preserves that age. The route has these four corners.

| Corner | Column | Age | Change of port |
|---|---|---|---|
| A | $d$ | $3d$ | Right to left |
| B | 0 | $2d$ | Left to waiting |
| C | 0 | 0 | Waiting to right |
| D | $d$ | 0 | Right to left |

A trip qualifies if A, B and C turn and every intervening visit is straight. The test leaves D completely free. The patch includes columns $0\le j\le d$ and ages $0\le t\le 2d+j$. Its shape accounts for the waiting time.

## Shorten both legs at once

Write $+$ for XOR and $S$ for swapping the two bits. The incoming control $u$ is the left neighbor's label, with a free input at the boundary. The local operation writes $z=e+h+u$ and updates $(e,h)$ to $(Se+Sz,z)$. For a fixed control it has an [inverse on every input](../distinctions-lean/Distinctions/Observer/WitnessTurn.lean).

Let $a_j(t)$ be the parity of the public word. Eliminating the labels gives

$$
a_j(t)+a_j(t+1)=a_{j+1}(t)+a_{j+1}(t+1)+a_{j+1}(t+2).
$$

Suppose the two legs have matching parities at every column except possibly the last. Replace each column by its sum with the next. This preserves the equation. Adding two consecutive equations also gives

$$
a_j(t)+a_{j+1}(t)=a_j(t+2)+a_{j+1}(t+3).
$$

The shifts on the right are just what the far leg needs when we shorten the trip by one. Hence the shorter trip still has matching legs up to its last column. Induct down to span zero, where the two readings coincide. On expanding the trip again, the known penultimate pair cancels and the last pair must match.

The [proof](../distinctions-lean/Distinctions/Observer/WitnessTurnRoute.lean#L49) is stronger than the route test. Corresponding visits on the two legs may even turn in pairs. Only equality of their parities matters. In particular the internal waiting readings play no part in this implication.

## Why restoration knows the powers of two

Keep both bits. Let $L$ increase age by one. The same elimination now gives $A e_j=B e_{j+1}$, with

$$
A=I+SL,\qquad B=I+LA.
$$

The operators commute. Connect two successive links and square the operators. Each repeated cross term vanishes in binary arithmetic and $S^2=I$. The result has delay two and no swap. Repeat this step. At $d=2,4,8,\ldots$ the endpoint columns satisfy

$$
(I+L^d)e_0=(I+L^d+L^{2d})e_d.
$$

Apply $I+L^d$ once more. Only the four corners survive.

$$
e_0(0)+e_0(2d)=e_d(0)+e_d(3d).
$$

This [identity](../distinctions-lean/Distinctions/Observer/WitnessTurnEcho.lean#L95) holds on every legal patch at these spans. No turn test has entered yet. On a qualifying route each corner applies $X$ or $Z$. The four operations multiply to $I$ or $-I$. Lean carries two arbitrary coefficients throughout, so each coefficient can itself be a vector in a reference space.

## Why the rest split in half

For a span with an odd factor greater than one, perturb the original history by adding either 00 or 11 at each visit. This never changes the parity, so the route stays put. We need a change that reverses the restoration result.

On these even perturbations the swap acts as the identity. The polynomial test for corner cancellation becomes

$$
(1+x^{2d})(1+x+x^2)^d=(1+x^{3d})(1+x)^d.
$$

[Remove factors of two](../distinctions-lean/Distinctions/Observer/WitnessTurnScale.lean) by undoing a square on each side. At odd span greater than one, cancel $(1+x)^2$ and set $x=1$. The left gives one and the right gives zero.

Choose a coefficient where the two sides differ. In column $j$ at age $t$, read that coefficient from $x^t(1+x)^j(1+x+x^2)^{d-j}$. The resulting [binary history](../distinctions-lean/Distinctions/Observer/WitnessTurnToggle.lean) satisfies the neighbor equation. [Restoring its private labels](../distinctions-lean/Distinctions/Observer/WitnessTurnLift.lean) produces a legal patch whose four words sum to 11. Span one needs a [separate construction](../distinctions-lean/Distinctions/Observer/WitnessTurnRoute.lean#L166) because two off-route parities must change together.

Add this patch to any qualifying patch. The operation is its own inverse. It exchanges a total of 00 with a total of 11, pairing every success with a failure.

## How often does the trip happen?

The formal count assigns equal weight to distinct legal patches and counts each once, regardless of extensions beyond the boundary. The count identity remains true if no trip qualifies. A probability of one half needs a positive denominator.

The [finite rank check](../tools/check_turn.py) takes independent, uniform words along the initial diagonal and left boundary. For spans 1 through 128 it checks the number of independent conditions, the final turn and the exact restoration counts. Here are four of those results.

| Span | One qualifying trip per | Restored among qualifying trips |
|---|---|---|
| 1 | 16 starts | Half |
| 2 | 256 starts | All |
| 3 | 4,096 starts | Half |
| 4 | 32,768 starts | All |

A perfectly reliable trip can be very rare. The [all-span count](Trip.md) now follows from an independent uniform launch on the physical cut. The [next meeting](Reunion.md) costs another set of fresh comparisons. The ports and the response to disagreement are still supplied. See [the larger question](Synthesis.md).
