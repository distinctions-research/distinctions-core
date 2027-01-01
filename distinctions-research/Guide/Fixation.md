# If the neighbors agree, when can I stop changing my mind?

Imagine that the chance of finding a disagreement between neighbors falls to zero. Pick a seat and watch its sign over time. You might expect to see a last change. Under two symmetries, **that last change has probability zero**.

The same conclusion holds for a traveler following a route chosen in advance. Take a countable list of routes, with no speed limit. Almost surely every one of those travelers changes signs infinitely often, provided disagreements vanish along the routes and their translates.

## Where a final sign would have to live

Work on the integer line. The readings must translate with the underlying state. Assume that a spatially invariant event has probability zero or one. This is the ergodicity assumption. Also assume a transformation that preserves the probability law and exchanges the two readings everywhere **at the same dates**. A time reversal that exchanges yesterday with tomorrow is weaker.

Now translate the chosen path one seat to the right, then two seats, and so on in both directions. Any fixed pair of these paths has only finitely many bonds between them. If the chance of a disagreement on each bond goes to zero, [the paths agree with probability tending to one](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L82). Even a single common subsequence of dates tending to infinity suffices.

Suppose some translate eventually displays plus and another eventually displays minus. They would disagree at all sufficiently late dates. For fixed paths and fixed starting dates this event has probability zero. There are only countably many such choices.

The event “some translate settles on plus” survives a shift of the whole line. So does the corresponding event for minus. Each has probability zero or one. Sign exchange gives them equal probabilities. Since they [cannot occur together](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L102), both have probability zero.

[No final sign](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L122) · [A countable family of routes](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L154)

A route chosen by watching the signs can evade the proof. A shared coin can also change the conclusion. If every site shows the same permanent fair coin, sign exchange and agreement hold, but the spatially invariant event of showing heads has probability one half. [A version for a supplied layout](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L110) states exactly which invariant events must survive sign exchange.

## A price for reading nearby cells

At one date let every site read the same rule on $m$ consecutive cells. Call a disagreement a wall. Take $m+1$ independent uniform symbols and move the first to the back, flipping it on its way. Each turn presents the reader with two adjacent windows. After $m+1$ turns every symbol has flipped.

If flipping all inputs reverses the reading, the sequence must cross at least one wall. Each rotated block has the same law. Thus [the wall probability](../distinctions-lean/Distinctions/Observer/WitnessFormationOdd.lean#L96) is at least $1/(m+1)$. The rotation belongs to the proof. The physical array can run on an infinite line.

There are two ways to refine this argument.

- If the reader fails to reverse with probability $d$, then $(m+1)p+d\ge1$, where $p$ is the wall probability. [The bound](../distinctions-lean/Distinctions/Observer/WitnessFormationRobust.lean#L29) works for any finite block law preserved by the turn.
- Group blocks into cycles under the same turn. If even one block in a cycle reverses its reading under the half-turn, that cycle needs [a wall in each direction](../distinctions-lean/Distinctions/Observer/WitnessFormationOrbit.lean#L60). Short cycles can therefore raise the cost.

A different question arises when two halves of a damaged timing pattern look identical. Suppose a repair must set opposite levels at their roots. If the roots see independent private inputs and each selects the high level with probability $q$, then the chance of repair is at most $2q(1-q)\le1/2$. [The two-view theorem](../distinctions-lean/Distinctions/Observer/WitnessFormationCones.lean#L63) counts both accepted layouts. The [covariance identity](../distinctions-lean/Distinctions/Observer/WitnessFormationCones.lean#L36) shows how unequal biases or shared information change that ceiling.

## Where the old opinions went

An odd population of $N=2m+1$ can display a single common sign while retaining every original choice. Take the parity $P$ of the initial signs. A change at any one input changes $P$. Encode the other information in $m$ pairs of bits $(a_i,b_i)$.

One pair compares the incoming prefix parity with the first sign in that pair and with the final parity. Write $b_{m+1}=0$. The decoder needs only the display, the local pair and the next correction bit.

$$
s_0=P\oplus b_1,\qquad
s_{2i-1}=P\oplus a_i\oplus b_i,\qquad
s_{2i}=P\oplus a_i\oplus b_{i+1}.
$$

[The decoder](../distinctions-lean/Distinctions/Observer/WitnessFormation.lean#L56) recovers the whole input. [Every possible ledger](../distinctions-lean/Distinctions/Observer/WitnessFormationArchive.lean#L39) occurs with either final sign. Global sign exchange leaves the ledger unchanged. Any injective encoding with one displayed bit needs [at least $N-1$ hidden bits](../distinctions-lean/Distinctions/Observer/WitnessFormationArchive.lean#L54), so this encoding meets the minimum.

That count concerns a single consensus cut. The sweep uses a prepared archive and an order of visits. A complete physical implementation must still supply them and keep the old work available. See [which failures must return](Disagreement.md) and [who pays for the next encounter](Frontier.md).
