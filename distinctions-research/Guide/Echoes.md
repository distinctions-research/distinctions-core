# When a signal returns too soon

A reader has six memory cells. It receives one new bit each round for 200 rounds. Each bit must remain readable from memory alone at the end of its first four rounds, or until the experiment ends. The reader can use each incoming signal as a control without changing it. Each signal returns once. The reader must work for every sequence of bits.

Increase the delay from three rounds to four and the reader can save **194 outgoing bits**. Delay it by three more and 65 bits have to leave again.

| Delay after arrival | Minimum bits sent away | What happens to the first bit |
|---|---:|---|
| 3 rounds | 194 | It returns in round 4, when the reader still owes the fourth answer. |
| 4 rounds | 0 | It returns in round 5 and can clear its own cell. |
| 7 rounds | 65 | If kept, it occupies a spare cell through rounds 5, 6 and 7. |

Clearing works by flipping the cell if the returning bit is one. Either stored value becomes zero, and the same operation undoes the change. Without a usable return, the reader can swap the old bit into a fresh blank packet that leaves permanently.

At delay seven, four live answers leave two spare cells. Every three consecutive waits overlap. One bit from each complete triple must leave. Of 196 duties that end before the final round, 195 form 65 triples. The last bit can wait. Lean checks the [example](../distinctions-lean/Distinctions/Observer/ReturnEchoWindow.lean#L84) and the [general minimum](../distinctions-lean/Distinctions/Observer/ReturnEchoExact.lean#L80).

## Can the blanks arrive too soon?

Yes. A blank available only while the old answer is still due can be [useless](../distinctions-lean/Distinctions/Observer/ReturnEchoExact.lean#L103). To check any fixed schedule, mark the last required read of each bit $i$ at round $d_i$. Mark its first later return at $e_i$, using a date beyond the experiment for a missing return.

Start with blank memory and suppose the live answers fit. Let $c_t$ count spare cells after round $t$ and $Q(t)$ count all blank bits supplied through that round. For every pair of cuts $0\le a<t$ through the final round, check

$$
\#\{i : a\le d_i<t<e_i\}\ \le\ c_t+Q(t)-Q(a).
$$

Each counted bit still needs a place at cut $t$ or a packet sent after cut $a$. The [dated test](../distinctions-lean/Distinctions/Observer/ReturnEchoCalendar.lean#L131) is necessary and sufficient. Spend each available blank on the waiting bit whose echo comes last. For any future cut, this gives priority to every bit that cannot clear by then.

The [classical converse](../distinctions-lean/Distinctions/Observer/ReturnEchoDecode.lean#L61) allows joint coding and assumes reversible steps with the stated controls. The [circuit construction](../distinctions-lean/Distinctions/Observer/ReturnEchoCircuit.lean#L81) supplies permutations for a given schedule. A [fixed crossing rule](Home.md) supplies one return in two visits on a prepared launch. It leaves open how to provide a general schedule under damage. The count measures packet capacity in bits. A heat estimate would require a physical model of the packets.
