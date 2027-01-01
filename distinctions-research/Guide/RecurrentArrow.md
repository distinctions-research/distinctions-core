# Can a short run reveal how the records were prepared?

Two travelers arrive with matching records. They make a comparison, write a new record and depart. At this meeting they can satisfy their duty in either of two ways. The old record can match today's comparison, or the new one can.

Could a whole population change its mind about which record to use from meeting to meeting?

**One repeated neighboring test can leave at most two initial patterns.** In the first, travelers issue today's comparison and receive it back two visits later. In the second, they receive today's comparison and issue one that will be true two visits from now. The latter is possible because the traffic follows a reversible rule. The initial records can already contain the needed information.

[The classification in Lean](../distinctions-lean/Distinctions/Observer/WitnessGasRealize.lean#L118) gives a test for a proposed initial block. It requires three properties of the comparison history, explained below. Each surviving pattern extends to a run that succeeds indefinitely. The two patterns can coincide on a particular block.

## A choice at one encounter

Write each comparison as a two-bit word $d$. Use $+$ for bitwise XOR and write $u(a,b)=(b,a+b)$. Each traveler carries an outward word $P$ and a returning word $R$. Compute $h=u(P_L+P_R)$ using both outward words.

On each port, exchange the values $d$ and $d+h$ if the returning word equals either one. Leave every other value alone. This gives the new outward word. The old outward word becomes the returning word. The local duty requires equal incoming returns and agreement with $d$ on the way in or out.

This rule has an [inverse even on failed encounters](../distinctions-lean/Distinctions/Observer/WitnessGasCone.lean). Every issued word reaches its original site after two flights. A different traveler can carry it back.

On a successful patch write $W_t(x)$ for the word issued at site $x$ on date $t$. At a passing encounter the exchange acts by adding $h$. Consequently

$$
W_{t+2}(x)=W_t(x)+u\big(W_{t+1}(x+1)+W_{t+1}(x-1)\big).
$$

For the rest of the argument the comparisons $d$ must obey this same recurrence. This is the first requirement on the traffic.

## How a change of mind would show up

Let $E$ measure the difference between the current comparison and the newly issued word. Let $F$ measure the difference from the return. At least one vanishes at every passing encounter. Both obey the wave equation. A third wave, $D_t=d_t+d_{t+2}$, comes entirely from the traffic. In particular

$$
D_t=E_t+F_{t+2}.
$$

This [decomposition](../distinctions-lean/Distinctions/Observer/WitnessGasDiamond.lean#L89) turns a question about hidden initial records into a question about observed comparisons.

Draw a square using the two flight directions as axes. The second requirement is that each tested square admit no decomposition using both kinds of nonzero discrepancy. Inside each square, one reading then works throughout. Squares centered two sites apart must share a point with nonzero $D$. This overlap condition [forces the choices to agree](../distinctions-lean/Distinctions/Observer/WitnessGasPatch.lean#L20).

A flight changes site and date together. The parity of their sum stays fixed. That leaves [two choices per parity](../distinctions-lean/Distinctions/Observer/WitnessGasPatch.lean#L119). A recurring task on one neighboring link tests whether the difference of the two comparisons matches the difference of the returns or of the two newly issued words. The third requirement is that the marks rule out both opposing choices somewhere in those link tests.

Now the words issued on dates two and three fix the incoming records on date four. [Four inverse steps](../distinctions-lean/Distinctions/Observer/WitnessGasCone.lean#L116) recover the initial block, using a margin of five sites. The argument allows a proposed preparation chosen with full knowledge of the traffic.

## Which assumptions carry the numbers?

A row and column, counted once at their intersection, [determine an entire finite wave](../distinctions-lean/Distinctions/Observer/WitnessGasCross.lean#L118). For a square with $n$ sites per side, that gives $2n-1$ free words. If the overlap vanishes, only two words on a suitable cross remain free. Under uniform wave sampling the exceptional fraction is at most $4^{-(2n-3)}$.

For a fixed opposing choice, the neighboring test accepts seven of sixteen pairs of residual words. If those pairs are independent and uniform, passing all $m$ tests has probability $(7/16)^m$. [The finite count](../distinctions-lean/Distinctions/Observer/WitnessGasSample.lean#L81) allows overlapping squares. It bounds how often even one incorrect preparation can succeed across the block.

| Finite conclusion in Lean | Inputs still required |
|---|---|
| [One million sites, 53 rounds](../distinctions-lean/Distinctions/Observer/WitnessGasSample.lean#L125). At most $6.413\times10^{-7}$ of samples allow successful but misaligned preparation. | Uniform wave and link coordinates with the specified multiplicities. The assumed fraction of squares allowing both discrepancies is at most $(26n+72)4^{-n}$ for $n=25$. |
| [Failure somewhere exceeds 48%](../distinctions-lean/Distinctions/Observer/WitnessGasStart.lean#L113) even without the link test. | The wave and mixed-square bounds, the stated window sizes, symmetric endpoint choices with joint ambiguity at most $1/64$ each, and independent or negatively correlated endpoint events. |

The counts concern traffic samples before conditioning on success. These are distributed checks. No one traveler collects a million reports in 53 steps. The Lean proofs use the mixed-square estimate as an input. Deriving these sample counts from a physical traffic law remains open in Lean. They assign no heat cost. Compare the assumptions of the [single-pass information bound](SharedArrow.md).

## What if the records are split between readers?

In a separate retrieval experiment each reader knows a different part of a frozen bank. A writer can see both parts. Suppose the two contributions range independently and uniformly over $m$ and $n$ possibilities, with $m\le n$. Given the smaller contribution, distinct larger contributions must yield distinct answers.

With $k$ public symbols the exact joint success fraction is $\min(k,n)/n$. The [matching proof](../distinctions-lean/Distinctions/Observer/WitnessGasMatching.lean#L62) pairs the contributions by cyclic shifts. For each fixed smaller contribution every writer symbol can identify only one correct partner. Failures may disagree.

Without a common writer, the distance to the missing information matters. Order independent coordinates from deepest to nearest. Let $R(i)$ count coordinates with depth at least $i$. A link carries $b$ bits per round. A deadline of $H$ rounds allows at most $b\max(0,H+1-i)$ of those coordinates to cross.

[The scheduling theorem](../distinctions-lean/Distinctions/Observer/WitnessGasDeadline.lean#L92) proves that every cut bound together suffices. Adding $e$ to each capacity allows up to $e$ omissions in total. Omit the deepest coordinates first and pack the rest backwards from the deadline. The proof assumes an ordered basis, fixed routes and available wires. It does not build the basis or provide the physical registers.

The common question is what reaches a particular reader before that reader has to act. See [the cost of a delayed return](Echoes.md) and [how agreement survives a crossing](Home.md).
