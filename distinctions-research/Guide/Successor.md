# When the reader disappears

In this model two particles can answer a question together. After six encounters they lose that ability. Two other particles, moving the opposite way, can now answer the same question about the original pair.

How much of that history could you infer by examining the new pair? **Even if you know both particles’ complete states, only 8 of the 4,096 compatible histories follow this particular relay.** The ability to answer survives the loss of the first reader. Evidence of who handed it on lies elsewhere.

## What counts as the same answer?

Each particle has a three-bit key and one sign bit. Write $\oplus$ for bitwise XOR. A visitor crosses two residents in order. Give the residents signs $a,b$ and the visitor an unknown sign $u$. We ask that the residents stay intact, that the visitor keep its key, and that its sign become

$$
u \oplus (a \oplus b).
$$

The change in the visitor’s sign reports whether the residents differ. Someone who sees only the final sign and has no information about a fair input cannot read that change.

[The service test](../distinctions-lean/Distinctions/Observer/RallyTransferStrip.lean) requires this behavior for all eight sign assignments. Theorem `serves_iff` gives the full list. Both residents must have one common key $k$ in $\{0,1,6,7\}$. The visitor must bring $k\oplus 2$.

## A change of carriers

Let visitors $X,Y,Z$ arrive with keys $k\oplus3,k\oplus2,k$ and arbitrary signs $c,d,e$. [The six encounters](../distinctions-lean/Distinctions/Observer/RallyTransfer.lean) give the following exit states by `transfer`.

| Particle | Key | Sign |
|---|---|---|
| Original $A$ | $k\oplus5$ | $d$ |
| Original $B$ | $k\oplus1$ | $d\oplus e$ |
| Visitor $X$ | $k\oplus5$ | $c$ |
| Visitor $Y$ | $k\oplus1$ | $b\oplus c$ |
| Visitor $Z$ | $k\oplus1$ | $a\oplus c$ |

The old keys differ. The new keys match. The two copies of $c$ cancel when a visitor with key $k\oplus3$ crosses $Y,Z$. On the way there, after $Y$ has passed, the signs encoding the answer ride on $B$ and $Y$, moving apart.

The longer example starts with eight particles and no adjacent equal keys in either stream. At $k=0$ the two key lists are $(3,1,7)$ and $(6,2,3,2,0)$. The second visitor has already received the first answer after two rows of encounters. The third row can change its sign again. Theorems `first_service` and `complete_block` expose both stages. After any finite number of prescribed relays, `founders_to_service` gives the answer on a fresh probe. Retaining every departure lets `recover_generations` reconstruct earlier inputs.

## Why changing a key can matter without raising the supply

Keep the eight-particle example fixed and vary the first key of the second stream. Only the relative key $6$ produces a working last pair just before the third row. For an offset $k$, that key is $k\oplus6$. The [intervention proof](../distinctions-lean/Distinctions/Observer/RallyTransferAncestry.lean) covers all sign assignments and all four allowed offsets.

Now fix any two residents. Give three visitors independent, uniformly random keys. Exactly **32 of 512** triples produce a working last pair, even if the residents themselves cannot perform the service.

The stronger fact behind `working_count` is a permutation. With a resident fixed, the visitor’s outgoing key determines its incoming key. Recover the first visitor in this way, update the residents, then recover the next visitor. This works along any finite strip of older particles. Theorem `triangular_law` preserves the entire uniform distribution on outgoing key triples. Reversibility of a two-particle gate by itself would be insufficient. A swap, for instance, would give the visitor the fixed resident key every time.

## Which parent did the pair have?

Here the sample changes. Draw **all five incident particles** independently and uniformly. Fix the entire working exit $Y,Z$, including both signs. Let $h$ be their common key. The specified relay occurred exactly when the remaining exit keys on $A,B,X$ are

$$
(h\oplus4,\ h,\ h\oplus4).
$$

All eight sign choices on those three particles are possible. Theorems `observation_count` and `relay_count` work for any set of allowed triples. Among $m>0$ allowed triples the conditional probability is $1/m$ if the required triple remains possible, and zero otherwise. Inspecting one matching key raises the probability from $1/512$ to $1/64$. Inspecting all three decides the question.

A second kind of parent is possible. The pair might already have been working when $B$ crossed it. Relative keys $1,2,7$ preserve both signs. These account for $3\cdot8^2=192$ triples, disjoint from the relay because its $B$ has relative key zero. This leaves **319 of 512** triples with neither certified parent. The [root count](../distinctions-lean/Distinctions/Observer/RallyTransferRoots.lean) uses just these two rules of descent. Longer routes might carry the same information.

## What happens after a turn?

Once $Y,Z$ take over, the next arrival may cross earlier departures before reaching them. Treating the key at the new pair as freshly sampled would skip those encounters. [The moving cut](../distinctions-lean/Distinctions/Observer/RallyTransferTurn.lean) keeps the old outputs on both sides and advances each new particle through its actual strip. Only keys entering from the unexposed boundary are sampled independently and uniformly. The permutation argument survives every turn.

| Starting with a working pair | Weight of at least $g$ successes |
|---|---|
| Immediate transfers in succession | $(1/512)^g$ |
| Transfers allowing any number of safe visits before each | $(1/320)^g$ |
| Individual steps, each a safe visit or an immediate transfer | $(193/512)^g$ |

For the middle row, sum over the possible number of safe visits. The first transfer has weight $\sum_{j\ge0}(3/8)^j/512=1/320$. Theorem `route_rates` proves all three rows. Summing the tails gives $512/319$ working nodes including the present one, and $1/319$ future changes of carriers on average. See `mean_nodes` and `mean_changes`.

Count both orientations at one crossing. A working pair has four possible common keys among 64 ordered key pairs, so the expected number of working nodes is $2\cdot4/64=1/8$. Of those, a fraction $319/512$ begin a new path. Theorems `local_intensities` and `accounting` in the root proof give

$$
\underbrace{\frac{319}{4096}}_{\text{starts per crossing}}
\times
\underbrace{\frac{512}{319}}_{\text{mean nodes per start}}
=
\underbrace{\frac18}_{\text{working nodes per crossing}}.
$$

These are exact counts and series for an encounter order with a specified boundary law. They do not construct an infinite gas or prove its spatial ergodicity. A central physical question remains. Can the inherited answer itself improve the chance of meeting the next compatible partner? Here all trajectories stay straight regardless of the signs.
