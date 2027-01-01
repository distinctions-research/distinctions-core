# Waiting for the first fault

Imagine a pair of quantum memories in a device that has worked perfectly for a year. One day a replacement part arrives. It can go in either socket. The reader gets one chance to recover the bit and can retire immediately afterward.

**How much space did the device need yesterday?** In the pulse experiment below, a reader that can handle its first replacement perfectly on any day from day 5 through day 100 needs at least 20 independent quantum states. The bound already applies if the replacement is the last thing the device will ever have to handle.

**When does one bit stop being enough?** Two stations that can warn each other have an exact threshold. After one or two isolated missed reports, sending only the current flag works. With three misses in six jobs, even a helper who sees both stations' mistakes cannot compress the news to one bit and keep the best guarantee.

Two variations ask what to do when the rule can change. [Two stations](#which-report-can-arrive-late) can warn each other. A [single station](#when-to-probe-a-changing-law) can spend a chance to get the answer right in order to learn the rule.

## What the reader knows

A technician sends a plus or minus pulse each day. Each pulse turns the second replacement state forward or backward by a fixed angle. The replacement for the first socket is always $|0\rangle$. At date $N$, after $j$ minus signs, the second socket would receive

$$
b(\phi)=(\cos(\pi\phi),\sin(\pi\phi)),\qquad
\phi=(N-2j)\frac{\sqrt5-1}{2}.
$$

For the test, keep the final pulse positive. At day five that still leaves net counts $5,3,1,-1,-3$. Pick just one history for each count. The reader can know the date and the last sign. Whatever else it knows about the pulses must arrive in the returning register. Count every accessible memory of the past in its dimension $D$.

The [experiment](../distinctions-lean/Distinctions/Observer/FirstExperiment.lean) imposes three conditions at each date from 5 through $T$.

1. Each history supplies a finite mixture of program states. One isometric write encodes the program and the bit into two qubits and private material. The write can depend on the date.
2. Erasing the two qubits must erase the letter even in a coherent comparison between different programs. Write $\chi_x(p)$ for the output on letter $x$ and program $p$. For all $p,q$ in the span used on this date,
   $\operatorname{tr}_{AB}|\chi_x(p)\rangle\langle\chi_y(q)|=\delta_{xy}T_{pq}$.
   The matrix $T_{pq}$ is independent of the letter. Checking only $p=q$ for the listed histories would leave cross terms uncontrolled.
3. One binary measurement on the damaged pair and private material answers the question. Nobody announces the socket or the angle. For **each** history, letter and socket, the error averaged over that history's mixture must be at most $\epsilon$.

The [dimension theorem](../distinctions-lean/Distinctions/Observer/FirstReplacement.lean) gives

$$
D\ge \lfloor T/5\rfloor\quad(\epsilon=0),\qquad
D\ge\frac{\min(T,1/\sqrt\epsilon)}{756000}\quad(\epsilon>0).
$$

The second constant is loose. Even at error $10^{-8}$ the second inequality gives less than one. Its use is to rule out a family of ever more accurate devices whose memory grows too slowly. Dimension counts independent directions. A register of $q$ qubits has $2^q$ directions.

The bound permits a different span and a different apparatus every day. A device that must move between dates by its own dynamics has an extra constraint. The proof only tests the first hit. It places no restriction on how the device reaches the date or answers a clean job. The [numerical examples](../research/repair/README.md) also exercise a candidate construction. Proving the general matching upper bound in Lean remains open here.

## Why two histories have to be compared

Start with a tempting shortcut. Suppose the reader first estimated the angle. One could count how many estimates it needed. A quantum program may instead act directly on the incoming bit without ever producing an estimate. A lower bound on the first procedure could miss the second completely.

The proof compares what the **same measurement** must do with a zero from one history and a one from another. A change of coordinates puts each replacement in the zero direction. The [measurement rotates with the state](../distinctions-lean/Distinctions/Observer/FirstEffect.lean). The apparatus never receives that rotation as advice.

~~~mermaid
flowchart TD
    P["Joint privacy"] --> W["Common write planes"]
    M["Four error tests"] --> S["One vector per history"]
    S --> C["Two possible word orders"]
    W --> C
    C --> A["One order on a short arc"]
    A --> H["Bound on program overlaps"]
    M --> H
    G["Spacing of pulse angles"] --> R["Gram rank"]
    H --> R
~~~

**Choose the vectors.** The four average errors sum to at most $4\epsilon$. At least one component of positive weight has a sum that small. Choose it once for all four tests. The [private blocks](../distinctions-lean/Distinctions/Observer/FirstPrograms.lean) give two families of slices with identical Gram matrices and mutually orthogonal spans. Both fit in the four dimensions of the exposed pair. Each span therefore has dimension at most two.

**Fix the order.** In coordinates aligned with a replacement, the dominant directions approach 00 and 11, up to phase. On its own that conclusion allows one history to call 00 a zero and another to call it a one. On a short arc the [opposite assignments](../distinctions-lean/Distinctions/Observer/FirstService.lean) would bring two orthogonal vectors too close. This is where the shared write matters.

**Count the directions.** Put $d=4\sqrt{56\epsilon}$. For $d\le 10^{-3}$, comparing both orders gives the [overlap bound](../distinctions-lean/Distinctions/Observer/FirstHistory.lean)

$$
|\langle p_i,p_j\rangle|\ |\sin(\pi(\phi_i-\phi_j))| \le 250d.
$$

At least one pulse count in every five lands on the selected arc. The [spacing proof](../distinctions-lean/Distinctions/Observer/FirstPackingArc.lean) keeps distinct counts from landing too close. At zero error the selected vectors are orthogonal. At positive error the [Gram calculation](../distinctions-lean/Distinctions/Observer/FirstPackingGolden.lean) bounds the sum of squared overlaps. Use a date early enough that this sum is still small. Only the selected vectors need embedding in dimension $D$. The write never has to act on unused directions.

### A correction to the product count

The fourteen matrix entries outside the two corners are visible to the original reset products. An earlier argument allowed two products for each entry. The diagonal at 11 needs three in that list. With $P_i=|i\rangle\langle i|$, one decomposition is

$$
P_1\otimes P_1=P_1\otimes I-I\otimes P_0+P_0\otimes P_0.
$$

A [witness matrix](../distinctions-lean/Distinctions/Observer/FirstCornerCost.lean) forces the sum of coefficient magnitudes to be at least three. Seven entries cost one product, six cost at most two and the last costs three. When each product tests at most $2\sqrt e$ with $e=4\epsilon$, the squared mass outside the corners is bounded by $4e(7+6\cdot4+9)=160e$. That fits inside the $224e$ used later. The [example attaining the product bound](../distinctions-lean/Distinctions/Observer/FirstCornerBounds.lean) is a matrix witness. Physical encoders must satisfy further constraints.

## Which report can arrive late?

Two stations each write a bit on two sites and try to recover it. A job is clean or resets either site to the station's current hidden bit. A change from an equal pair to 10 raises a flag. That flag flips the **other** station's hidden bit before its next job. The stations see their own received words and the flags released on schedule. Neither learns whether an answer was right.

Start with unknown, independently chosen bits. Run three jobs at each station. The two directions lose the same one of the two timely reports.

| Flags unavailable at the next answer | Minimum worst-case mistakes at each station |
|---|---:|
| After job one | 1 |
| After job two | 2 |

Why would the earlier loss help? Both stations begin by writing opposite bits in the attaining strategy. A reset that makes the pair equal reveals the hidden bit and may cost a mistake. An unequal pair still gives the original message. These first writes cannot raise a flag. There is no news to lose. By the second job the stations may be using equal pairs for perfect repairs. A missing flag can now hide a change.

For a fixed calendar, let $L$ count the missed edges between jobs. Misses must be isolated and common to both directions. A good contact delivers the current flag and can include a previous late flag. The [minimum cap per station](../distinctions-lean/Distinctions/Observer/DeadlineOptimal.lean) is

| Initial knowledge | Minimum cap |
|---|---|
| Both initial bits known | $\lceil 2L/3\rceil$ |
| Both initially unknown | $1+\lceil 2(L-f)/3\rceil$, where $f=1$ if the first edge is missed and $0$ otherwise |

The known-start result also gives the whole tradeoff. Two integer allowances $x,y$ suffice exactly when $2L\le x+y+\min(x,y)$. For three missed edges, $(2,2)$ and $(1,4)$ both work. The pair $(1,3)$ fails despite having the same total as $(2,2)$.

The [adversary](../distinctions-lean/Distinctions/Observer/DeadlineLower.lean) can spend at least two units of that sum plus minimum on every missed edge. To attain the bound, one station guesses that the flags match and the other guesses that they differ. Exactly one guess is wrong. When both flags arrive, both stations know whose allowance to reduce. If one station runs out, the [policy](../distinctions-lean/Distinctions/Observer/DeadlinePolicy.lean) has its partner suppress its flag and cover both possible mistakes.

**What if each good contact carries just one current flag?** For up to two misses after excluding the free initial loss when applicable, [restarting discovery](../distinctions-lean/Distinctions/Observer/DeadlineFresh.lean) still attains the optimum. Three misses give the first separation.

### Why yesterday's flag can matter

Take six jobs, known starting bits and missed edges after jobs 1, 3 and 5. The two directions have the same schedule. The [exact cap](../distinctions-lean/Distinctions/Observer/DeadlineChannel.lean) is **two** if a good contact can carry both flags and **three** with one bit. Start with the simplest one-bit protocol, which delivers the current flag.

| After job 2 | History A | History B | Visible to the first station with current flags only? |
|---|---|---|---|
| Its own two observations, including flags | Same | Same | Yes |
| Partner's current flag | Same | Same | Yes |
| Partner's missed flag | 0 or 1 | Opposite of A | No |
| Who made a mistake on job 2 | Partner | First station | No |
| Rule facing the first station on job 3 | One value | The other value | No |

These two histories can be forced against any proposed strategy with cap two. At the start the budget potential is exactly six. Spending two actual mistakes in the first pair of jobs would leave too little for the last two misses. Both stations must be perfect on job 1. After a single error on job 2 they have allowances 1 and 2 in some order. The [same argument](../distinctions-lean/Distinctions/Observer/DeadlinePressure.lean) forces perfect answers on job 3.

To build the table, choose the first station's initial flag so its partner can err on job 2. The first station must then be perfect on that job. Flip the partner's hidden flag. A [pair of local challenges](../distinctions-lean/Distinctions/Observer/DeadlineCollision.lean) keeps the first station's observations fixed while making its answer wrong. The partner must now be perfect, so it can reproduce its old current flag.

Discard yesterday's flag and the first station must make a perfect repair under opposite rules with identical evidence. No local binary code can do that. This [first contradiction](../distinctions-lean/Distinctions/Observer/DeadlineThree.lean) works even if the partner kept the late information.

### Could a smarter bit do better?

Try sending the parity of the flags. It tells the recipient whether its rule has changed over the two jobs. But the recipient also needs to know which station can afford the next mistake.

Give a [helper](../distinctions-lean/Distinctions/Observer/DeadlineOracle.lean) the actual jobs, error counts and both stations' observations. After each pair of jobs the helper may choose either of two continuations for the receiving station, separately for each pair of local observations. Even the partner's initial rule and strategy for each new pair can be chosen afresh. The physical flags still change the receiver's rule. The helper gets no say in the challenges. The proof uses this extra freedom only for the lower bound.

The adversary can arrange identical receiver observations in the first two jobs. The [three possible histories](../distinctions-lean/Distinctions/Observer/DeadlineFork.lean) below show why even that helper runs out of messages.

| Who made the mistake | Next rule at the receiver | Remaining allowances, receiver first |
|---|---:|---|
| Receiver | 0 | (1, 2) |
| Receiver | 1 | (1, 2) |
| Partner | One of 0 or 1 | (2, 1) |

Job 3 demands perfection. The first two rows use up both messages because a single code cannot be perfect for both rules. The third row has to reuse one of them. It must agree on the rule with that row. Now the same receiver, using the same strategy under the same rule, faces two different divisions of the remaining allowance.

Repeat the comparison on jobs 3 and 4. This time the receiver can be left with zero mistakes to spend, under either rule. In the other history the partner has zero. Protecting that partner requires the receiver to suppress a flag on job 5. A code perfect under **either** rule allows both flags under **both** rules. So neither of the two continuations can serve the third history.

This proves the [one-bit separation](../distinctions-lean/Distinctions/Observer/DeadlineChannel.lean) even when the restriction applies in just one direction. Sending the current flag and restarting attains three. The unrestricted two-flag policy attains two. Whether three distinct messages suffice is a finer question.

The strategies in Lean are deterministic local trees with binary encoders and decoders. The jobs at the two stations can be chosen independently. Consecutive losses, different calendars in the two directions and arbitrary quantum instruments require further arguments.

## When to probe a changing law

A lone reader can check the current rule by writing opposite bits. A probe costs half an expected mistake. Ordinary repairs cost nothing when the last observation is still right and one mistake when it is wrong. Fix the hidden path before drawing the probe locations.

First probe once, then repair twice. At the start of every later block let $t$ be its first departure and $j$ the number of changes seen between probes. Choose one slot uniformly in a block of length

$$
L(t,j)=2^{\max(2,\lfloor\log_2\sqrt{t/(1+j)}\rfloor)}.
$$

An earlier verifier rounded the quotient directly to a power of two. It omitted the square root. Both rules passed the old tests for growth and available random bits. The [new boundary tests](../distinctions-lean/Distinctions/Observer/ProbeScale.lean) distinguish them.

| Changes seen | Correct length at 4,095 | Correct length at 4,096 | Old length at 4,096 |
|---|---:|---:|---:|
| 0 | 32 | 64 | 4,096 |
| 3 | 16 | 32 | 1,024 |

The [finite calculation](../research/repair/probe_cost.csv) shows the price of being ready. Over 65,536 departures with a constant rule, the corrected schedule pays about 380 expected errors against 7.5 for the old one. Allow one switch at the worst date for each schedule and those costs become about **523** and **16,391**. The two worst dates differ.

For $m$ departures and at most $K$ switches, with $1\le K<m$, [the full recurrence](../distinctions-lean/Distinctions/Observer/ProbeRun.lean) gives at most $29\sqrt{mK}$ expected mistakes. The reader never needs to know $K$. To see why the square root survives adaptation, fix the history that chose this block. If $k$ slots disagree with the entry prediction, the average ordinary loss is at most $2k$. Detection has probability $k/L$. This lets the proof charge $2L$ on a detection and average over locations.

Two successive detections must [spend distinct switches](../distinctions-lean/Distinctions/Observer/ProbePath.lean). A [single budget](../distinctions-lean/Distinctions/Observer/ProbePotential.lean) pays for both the passing time and the count of detections. A short final block still draws from all $L$ positions. If the appointment falls beyond the horizon it costs nothing and the old prediction stays in force.

This is an upper bound for conditionally uniform probes. Lean checks the supply of binary strings needed for the next draw. A derivation of that sampling law from physical repair directions and the minimax lower bound remain separate problems.

[Run the four checks](../research/repair/README.md) · [Earlier fixed-rule experiment](Repair.md) · [Open proof obligations](../maps/PROBLEMS.md#open-proof-obligations-for-the-observer-models)
