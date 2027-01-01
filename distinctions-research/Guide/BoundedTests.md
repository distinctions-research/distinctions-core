# What can a bounded experiment tell you?

At noon your instrument reports three bits. By tomorrow it will have recorded every change in those bits and every action you took in response. Could you tell whether the instrument sits on an infinite line or on a ring?

**A ring can reproduce the whole record exactly.** There is a different question a short experiment can address. How often could a particular way of preparing the records succeed? In the gas below, a symmetric local start fails somewhere in a specified box with probability above 48%, under explicit assumptions on the traffic.

[The ring experiment](../distinctions-lean/Distinctions/Observer/RallyTwin.lean#L117) · [The endpoint calculation](../distinctions-lean/Distinctions/Observer/RallyFormation.lean#L80) · [The gas test](../distinctions-lean/Distinctions/Observer/WitnessGasStart.lean#L113)

## An experiment that changes its own rule

Watch sites 0, 1 and 2. At each step, the middle bit chooses a neighbor for everyone. If it is zero, each site compares its bit to the neighbor on the left. If it is one, everyone looks right. All sites update together, writing 1 for different bits and 0 for equal bits.

Put ones at sites $-3$, 0 and 2 on the line, and zeros elsewhere. Set a deadline of two steps. Copy sites $-2$ through 4 onto a ring, giving `0010100` in that order. The extra one at $-3$ stays on the line.

| Date | Line window | Ring window | Next comparison |
|---|---|---|---|
| 0 | 101 | 101 | Left |
| 1 | 111 | 111 | Right |
| 2, the deadline | 000 | 000 | Left |
| 3 | 100 | 100 | Left |
| 4 | **110** | **010** | Right |

After one step, site $-2$ holds a 1 on the line and a 0 on the ring. This difference takes time to reach the window. The readings happen to match for one step beyond the deadline.

### Why adaptation cannot expose the join in time

Fix a window of $w>0$ cells, a neighborhood radius $r$ and a horizon $T$. Copy the initial window and $Tr$ cells on each side onto a ring of $w+2Tr$ sites. Start both controllers in the same state.

The [protocol](../distinctions-lean/Distinctions/Observer/RallyTwin.lean#L15) lets the controller inspect the window and its own memory before selecting the next state. Every site uses that same new controller state and its own radius-$r$ neighborhood. The controller can change the update rule globally. The radius limits the neighborhood inspected at each site.

At date $t$ the two runs agree on the window plus $(T-t)r$ sites at each end. The controller therefore makes the same decision in both. Trim $r$ sites from each end. Every remaining cell has exactly the same inputs in both runs. This [shrinks the agreed region](../distinctions-lean/Distinctions/Observer/RallyTwin.lean#L80) by at most $r$ per side, leaving the full window at the deadline.

`Distinctions.Observer.RallyTwin.Protocol.twin` equates the two records at every date from 0 through $T$, including the controller states. Guess which world you saw. Your answer is identical on both records, hence [correct on exactly one](../distinctions-lean/Distinctions/Observer/RallyTwin.lean#L126). Under equal prior odds this gives success $1/2$. A common random tape in the initial state works one tape at a time.

The ring size depends on the deadline. The model grants no outside advice identifying the world. A finite number of sites can still hold unbounded information here. The theorem allows infinite sets of cell values and controller states. The proof needs neither reversibility nor a probability law on initial cells.

Could the record settle whether [disagreements](Disagreement.md) disappear on average in the long run? That argument needs two random preparations on the line, with identical distributions in the initial window enlarged by $Tr$ on each side. Showing that the distributions match and that the long-run averages differ remains written work. The [seven-letter simulation](../distinctions-lean/Distinctions/Observer/WitnessMergeSeven.lean#L386) verifies the encoding under its gate hypotheses.

[How small a ring will do?](RingSize.md) Changing when the ring must be ready changes the answer, even for fully reversible cell updates.

## A test that can detect a bad start

In the [record gas](RecurrentArrow.md), two travelers meet and compare their marks. They pass the local test if their returning words agree and either the return or the newly issued word matches the comparison. One way to succeed is to issue today's comparison. Another is to receive it back today after issuing it two dates earlier. Call these the two readings.

The preparation question asks whether independent cells can supply that coordination using information within radius $r$. Require uniform independent marks and an output distribution unchanged by the collision reflection that exchanges the two readings. An externally supplied common sign could coordinate distant choices and would change the question.

For a preparation radius $r$, choose $k$ with $r+2\le 2^k$ and put $n=k+10$. The central interval contains $2r+7$ sites. Its endpoints are far enough apart to consult independent inputs and close enough for a passing test to constrain both.

### Try radius one

Take $r=1$, $k=2$ and $n=12$. Number the nine central sites 0 through 8. At each end the two possible readings depend on marks at most two sites away. Allowing one more site for preparation, the left test uses inputs from $-3$ through 3 and the right test from 5 through 11. They share no input.

Add five sites at each end to obtain 19 centers. Test each center and its $n$ neighbors in either direction from date 0 through $2n+2$. That makes 43 sites over 27 dates. **Failure means one or more misses among the 1,161 transactions.** The bound gives no particular site a 48% chance of failure.

For this example the estimate has three ingredients.

1. At one endpoint, let $p$ be the probability of matching the first reading. Reflection gives the second reading the same probability. A sample can match both. If the overlap is at most $1/64$, then $2p\le 1+1/64$, so $p\le65/128$.
2. The endpoints are eight steps apart, hence of the same parity. Except on rare traffic patterns, passing the whole box requires a common reading there. Each shared choice has probability at most $(65/128)^2$ by independence across endpoints. Add the two probabilities to cover either choice.
3. Allow $19(26\cdot12+73)/4^{12}$ for exceptional traffic, as explained below. The chance of passing every transaction is at most $0.516184$, rounded up. The chance of at least one failure exceeds 48%.

### What the two formation proofs assume

Both proofs live under `Distinctions.Observer`. They count all samples before conditioning on successful service.

**`RallyFormation.formation`** takes [counts in a common sample space](../distinctions-lean/Distinctions/Observer/RallyFormation.lean#L15) of positive size. It assumes equal sign counts, a union that fits in the sample space, the overlap bound and exact factorization across endpoints for each reading. It assumes the pass count is at most the sum of the two shared-reading counts and the exception count.

For the $2r+17$ centers, the [arithmetic proof](../distinctions-lean/Distinctions/Observer/RallyFormation.lean#L63) shows

$$
\Pr(\text{exception})\le \frac{(2r+17)(26n+73)}{4^n}\le \frac{1}{640}.
$$

The first inequality is an input. The second holds uniformly over the allowed sizes. Even the larger allowance leaves $2(65/128)^2+1/640<0.52$.

**`WitnessGas.Echo.Line.Count.formation`** works from actual finite samples of record histories. It [derives the coverage by common endpoint choices](../distinctions-lean/Distinctions/Observer/WitnessGasStart.lean#L113) using the gas equations. It allows each same-sign joint probability to be *at most* the product of its marginals. Its exception allowance of $1/500$ also suffices.

| Part of the argument | What Lean checks |
|---|---|
| [Local collision](../distinctions-lean/Distinctions/Observer/WitnessGasEcho.lean#L34) | The mark and record reflection undoes itself. On a passing patch, the issued words satisfy a [wave recurrence](../distinctions-lean/Distinctions/Observer/WitnessGasCone.lean#L84). |
| [Initial records](../distinctions-lean/Distinctions/Observer/WitnessGasPatch.lean#L119) | On a passing box, assume the comparison wave, unmixed squares and informative overlaps. The initial interior follows one choice per parity, allowing up to four patterns. |
| [Blank overlaps](../distinctions-lean/Distinctions/Observer/WitnessGasCount.lean#L92) | When the shared comparisons carry no distinction, two free words and an outside label identify the sample. The bound needs a limit on the number of such labels. |
| [Additional link test](../distinctions-lean/Distinctions/Observer/WitnessGasSample.lean#L81) | With further sampling hypotheses, one repeated neighboring check limits opposite choices on the two parities. The 48% result already works without that check. |

### Where the numerical inputs come from

The [two discrepancies](../distinctions-lean/Distinctions/Observer/WitnessGasDiamond.lean#L89) measure a mismatch with the incoming return and a mismatch with the outgoing word. The written estimate for a square admitting both kinds of mismatch somewhere is $(26n+72)/4^n$. Under uniform wave sampling the chance of an uninformative overlap is at most $4^{-(2n-3)}$. Replacing that term by $4^{-n}$ and summing over the centers gives the allowance above.

To see where $1/64$ enters, write $d_t(x)$ for the comparison at date $t$ and site $x$. For both readings to fit, the comparisons at $x-2,x,x+2$ must agree at date zero. Two comparisons at $x-1,x+1$ must also agree one date earlier, reconstructed by inversion. With independent uniform four-valued comparisons on these two dates, the chances multiply to $(1/16)(1/4)=1/64$.

The connection to a microscopic preparation remains conditional in Lean. One must justify the sampling laws, the mixed-square estimate, the reflection exchanging endpoint events and the independence of their input regions. No extra link test enters this calculation.

## Can a site eventually settle on one sign?

That question compares infinitely many dates. [The fixation theorem](../distinctions-lean/Distinctions/Observer/WitnessFormationFixation.lean#L122) assumes spatial ergodicity, translation of the readings with the state and a probability-preserving sign exchange at the **same** dates. It also assumes neighboring disagreement probabilities tend to zero, at least along a common sequence of late dates. Then almost surely each site sees both signs arbitrarily late.

A collision reflection can reverse time. The fixed-date symmetry requires a separate justification. See [why neighboring agreement can coexist with endless changes](Fixation.md).
