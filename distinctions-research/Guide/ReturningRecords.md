# How far away is the answer that clears a bit?

At a crossing, two travelers compare signs. A small register records whether both were present and agreed. The travelers leave at one site per round in opposite directions. The register rides with the right traveler.

After three rounds the right sign is here. The left sign is six sites away. Does the register need a fresh blank?

## A test for reversible erasure

Let $V(x)$ be everything the gate can inspect in history $x$. Let $b(x)$ be the old report. A reversible gate can clear the report while returning every visible symbol unchanged exactly when

$$
V(x)=V(y)\ \Longrightarrow\ b(x)=b(y).
$$

If two histories look identical but have opposite reports, clearing would send two inputs to one output. A reversible gate cannot do that. Conversely, if every visible state determines the report, compute the answer from the view and XOR it into the old bit. The same gate writes it back.

This [criterion](../distinctions-lean/Distinctions/Observer/ReturnErase.lean) works for any view, even one with infinitely many possible values. It establishes the existence of a permutation. The time, circuit size and energy required to implement the decoder are separate questions.

## A sharp radius

Take a fixed delay $r$. The view at the reporter includes both headings and all lanes from zero to $R$ sites behind. The two source lanes are known after transport. The report tests equality of two present signs. A missing sign counts as a failed comparison.

The [direct clearing theorem](../distinctions-lean/Distinctions/Observer/ReturnErase.lean) gives the exact condition $R\ge 2r$. At that distance the gate reads both signs. Below it, leave every visible site occupied with the same sign. Changing only the distant left sign changes the report and preserves the entire view.

The proof quantifies over all sign arrays in these moving coordinates. It assumes that the old signs survive at the indicated offsets. A relay, an earlier conversation or a restriction on reachable arrays can change the answer. Copying the report out also creates another copy to account for.

## What if the travelers relay the record?

With four bits per traveler, [one reversible rule](Home.md) delivers a record to two new owners in two visits. It starts with correlated words and a specified sequence of crossings. A mismatch keeps traveling. The return solves a transport problem while leaving repair open.

## Which other facts survive the journey?

| Question | Lean result | Assumptions that matter |
|---|---|---|
| Can I restore an unnamed sequence of ports? | [Contact order up to reversal](../distinctions-lean/Distinctions/Observer/ReturnStar.lean#L444). [One global orientation](../distinctions-lean/Distinctions/Observer/ReturnStar.lean#L510) remains ambiguous across a connected network. | Each list has distinct ports. The local neighbor data and the reversal-sensitive probes must match. Existence is separate. |
| Can two neighbors choose their roles independently? | [One choice of root fixes a path](../distinctions-lean/Distinctions/Observer/ReturnRole.lean). The other solution flips every role. | The signed links are fixed. |
| Must an encounter exchange its records? | [A separating exit swaps them](../distinctions-lean/Distinctions/Observer/ReturnCharges.lean#L83). Conserving energy alone allows a bypass. | Two participants, total level and signed level conserved. |
| Does a long run imply one job has seen every site? | [Yes when $2j>n(n-2)$](../distinctions-lean/Distinctions/Observer/ReturnFlight.lean#L193). | A ring of $n\ge2$ sites and $n$ jobs. Each of the $j$ successful steps advances one job in each direction. |
| How much survives a missed transfer? | [A queue of $m$ jobs delivers exactly the smaller of $m$ and the total available hits](../distinctions-lean/Distinctions/Observer/ReturnMiss.lean#L50). | Successful transfers remove a prefix of the packed queue. No stochastic law for hits is assumed. |

## The unresolved link

The [echo schedule](Echoes.md) prices the returns once their dates are known. The [information bound](SharedArrow.md) prices a record when each input is seen only once. [Reusing two occupied records](MakingRoom.md) and [finishing an interrupted exchange](InterruptedGate.md) show concrete ways that a device could keep operating.

What returns does the physical service itself guarantee? Follow the same unknown job through every detour. Charge each lane, delay, retained address and clearing interaction. A proof that they supply enough returns would give a recycling mechanism. A proof that they cannot could force a continuing demand for fresh capacity.
