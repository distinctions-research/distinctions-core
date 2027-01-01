<!-- part READER MEMORY   /   IMMEDIATE ANSWERS -->

# When does remembering a bit help?

A reader has access to one group of private bits at a time and a public message about the entire batch. How much communication can the reader save by remembering past inputs? With immediate answers, even unlimited memory leaves the asymptotic price unchanged. With one tick of delay, one bit of memory can halve the price. We give an exact shortest-path formula for directed cycles with changing memory budgets at both sender and readers.

### 1. A bound that survives memory

Consider any sequence of groups. Each has independent binary inputs, specified private observations at each reader, and requested binary outputs. Observations and requests are binary linear maps of the group's inputs. One sender sees all $N$ input bits. Before reading the groups everyone receives the same fixed-length message. Every answer is due in its own group.

For group $j$, let $C_j$ be the largest number of inputs on which fixed local functions of that group's private observations can answer correctly. The readers may carry arbitrary state forward. At each fixed public message,

$$
\boxed{\#\{\text{successful inputs}\}\le\prod_j C_j.}
$$

Indeed, in the tree of successful inputs, fix a prefix ending just before group $j$. Every reader's state is now fixed. The distinct next inputs having any successful continuation therefore admit fixed local functions and number at most $C_j$. Multiply the branching bounds. Equality is possible for one fixed message by using separate maximizing sets and ignoring all state.

The successful inputs can be far from a Cartesian product. For instance each of two readers knows one bit and wants the other. In the first group predict the known bit. On successes the two bits agree. In the second group predict the current bit plus the stored first bit. The allowed second pairs depend on the first pair, but there are still exactly two choices after each successful prefix.

<!-- page -->

## 1.1. Consequences for observation capacity

Write $H=N-\sum_j\log_2 C_j$. With any memory budgets and any $B$ public bits, the success probability on uniform inputs is at most $\min(1,2^{B-H})$. Exact decoding takes at least $H$ bits. Even with zero memory one can attain exact decoding using

$$
\left\lceil\log_2\left\lceil (N+1)2^H\right\rceil\right\rceil
$$

bits. Translate the product of maximizing sets by independent uniform input vectors. With the inner ceiling many translates the expected number of missed inputs is at most $2^N e^{-N-1}<1$. Send a covering index. Linearity allows each reader to undo the observation shift and restore the output shift.

This bounds the finite difference between memory budgets by $O(\log(N+1))$. The bound is uniform over partitions, so optimization over common group sizes preserves equality of the limiting rates.

### Application to the entropy curve

For the two batches in §4 of *What interactions reveal*, use common groups of at most $w$ elementary tasks. The preceding theorem leaves the entire limiting cost curve from its §9 unchanged for every forward memory budget, even one growing with batch length. In particular the excess above $2359+1427t$ still satisfies

$$
D_w(t)\ge\frac{t}{30+48\lceil\log_2(2w+1)\rceil}.
$$

Here $t$ is the fraction of the second batch. Staying within a fixed factor of the unrestricted excess still requires $w\ge2^{\Omega(\sqrt{\log(1/t)})}$ near zero. These numerical consequences use the strengthened bound in the companion paper *Small networks and the entropy cone*, §3.1. The memory argument itself uses only the branching bound.

### Beyond a common order

Draw an arrow from one group to another if information can pass between them outside the public message. Contract strongly connected components. In a topological order the same proof bounds the count by the product of the $C$ values for pooled components, each reader retaining its own private information. This bound assumes private memory stays with its reader.

<!-- page -->

## 1.2. Charging only the backward information

Fix any order on the groups. Suppose a reader may also use private information from later groups, carried through specified finite channels between that reader's local computations. Assume every full input with fixed public message determines a run, and every local output is a function of its current observation, public message and incoming channel values.

Let $Z$ be the tuple of channels going backward in the chosen order. On the uniform law on any nonempty successful set for a fixed public message, let $X_j$ be the inputs of group $j$. Then

$$
\begin{aligned}
\log_2\#\{\text{inputs in the set}\}
&= H(Z)+\sum_j H(X_j\mid Z,X_{<j})\\
&\le H(Z)+\sum_j\log_2 C_j.
\end{aligned}
$$

Here $H(\cdot)$ denotes entropy in bits. Given the backward values, the earlier groups can be simulated in order. Each branch again has size at most $C_j$. The entropy charge is at most the sum of backward channel capacities. We can minimize that sum over orders, or delete any channels making the remaining graph acyclic and charge just the deleted channels.

### The coefficient one is sharp

Take $m$ groups of one bit each followed by $m$ more. Reader one knows the first list and needs the second. Reader two knows the second list and needs the first. Every $C_j$ is one. One backward bit per matched pair, with the other bit passed forward by its owner, permits one public sum per pair. Each reader subtracts its own bit. On a fixed public sum vector the backward bits have entropy $m$ and precisely $2^m$ inputs succeed.

Actual time does not permit a private bit to go backward. Allowing a later answer to an earlier request creates a related opportunity. We now price that opportunity directly.

<!-- page -->

## 1.3. An exact charge for adaptive delay

Return to common groups with a sender who knows the batch in advance. After reading a group a reader may defer any of its answers and emit them later. Write $K$ for the number of individual answer bits deferred across at least one boundary, counted once each. Readers choose privately which answers to defer. There is no limit on their forward storage.

**Theorem.** For uniform inputs and $B$ public bits, with $H$ as in §1.1,

$$
\mathbb E\big[\mathbf1_{\{\text{success}\}}2^{-K}\big]\le 2^{B-H}.
$$

Simulate each reader while issuing immediate answers. For every bit still unanswered at the end of its group, give an independent random guess. Continue the original simulation unchanged, ignoring guesses. Conditional on each successful original run the immediate answers are all correct with probability $2^{-K}$. Fixing the random tapes gives an ordinary immediate protocol, so §1 bounds its success. Average over tapes to finish the proof.

### Why adaptivity is inexpensive here

There is no charge for identifying the deferred subset. For exact protocols Jensen's inequality gives $B+\mathbb E K\ge H$. More sharply, for $a>0$,

$$
\Pr(\text{success and } K\le H-B-a)\le 2^{-a}.
$$

On the entropy curve, let $D_{w,\rho}$ denote the limiting excess with at most $\rho$ expected deferred answers per whole batch and common groups of size at most $w$. The finite bound applied before optimizing the partition gives

$$
D_{w,\rho}(t)\ge D_w(t)-\rho .
$$

This remains true with a lower limit in place of a limit. Thus even unbounded delay lengths leave the bounded-group obstruction intact if deferrals are sufficiently rare. The coefficient one is sharp. For $m$ opposite pairs in §1.2, give one first-list bit and then one second-list bit per pair. Delay each first request until the partner arrives. Here $H=2m$, $B=K=m$.

<!-- page -->

<!-- part READER MEMORY   /   DELAYED ANSWERS -->

## 2. Storage on both sides of a broadcast

Take a directed cycle of $k\ge2$ readers, with cyclic indices. A job of type $i$ releases one bit privately to reader $i+1$ at tick $r$. Reader $i$ must output that bit once between $r$ and its deadline $d$, inclusive. All $N$ bits are independent. Within each type the jobs are ordered with releases and deadlines both nondecreasing. The schedule is known, with ties fixed.

Reader $i$ can retain $s_i(t)$ bits across the cut after tick $t$. The causal sender sees every bit on release and retains $M(t)$ bits across that cut. Public history and computation within a tick are free. Packet lengths are fixed by the schedule. Output records are write-only and private. A reader may choose its answer times from local information, with all retained information charged to its state.

### The prefix graph

Use one chain of prefixes for each type. Identify the empty prefixes as $o$ and the full ones as $q$. Write $R_i(t),D_i(t)$ for the prefixes released and due by tick $t$. Add the following directed arcs at every applicable tick.

| Arc | Length |
|---|---:|
| Advance one job along a chain | $1$ |
| Go back one job along a chain | $0$ |
| $R_{i-1}(t)\to D_i(t)$ | $0$ |
| $R_i(t)\to R_{i-1}(t)$ | $s_i(t)$ |
| $R_i(t)\to R_j(t)$ for every ordered pair | $M(t)$ |

The last two families apply at cuts between ticks. Keep parallel arcs. All memory budgets are nonnegative integers.

**Theorem.** The least exact public length is $N-\operatorname{dist}(o,q)$. Unlimited sender memory gives the same optimum as a sender who knows every input in advance and sends one message before the first tick. The reader-memory constraints hold in either model.

*Notes.* The jobs here ask for the released bits themselves. Delaying a requested parity that includes an additional private summand might require storing that summand as well.

<!-- page -->

## 2.1. A simultaneous code

Label each prefix by its shortest distance from $o$. Labels increase by zero or one along a chain. Select the jobs where the label increases, and give each its new label as rank. Every rank up to $\operatorname{dist}(o,q)$ occurs once per type.

Send unselected bits immediately. Within a rank take the first arriving bit as a reference, breaking ties publicly. Send the difference from that reference at each subsequent arrival in the rank. The first difference is known to be zero. This saves one broadcast bit per rank.

Write $p_i(t)$ for the label at $R_i(t)$. The sender holds one reference for each started but unfinished rank. Their number is

$$
\max_i p_i(t)-\min_i p_i(t)\le M(t).
$$

### What each reader retains

To answer a selected job of type $i$, reader $i$ waits until both that job and the predecessor job of the same rank have arrived. Its private predecessor bit and the two public differences give the answer. By the deadline arc the predecessor has arrived whenever the requested job is due.

The only retained data at reader $i$ are predecessor bits whose partners have not yet arrived. These are precisely the ranks above $p_i(t)$ and at most $p_{i-1}(t)$. Their number is

$$
\big(p_{i-1}(t)-p_i(t)\big)_+\le s_i(t).
$$

All slot assignments follow from the schedule. This code meets every storage and timing constraint simultaneously.

### Why the converse needs a new argument

A fixed public transcript can leave many earlier private words uncertain. A bound based on storing those entire words can overcharge the reader. Instead we will compare two executions and trace only information on which they differ. A cycle of differences must cross a shortest path in a place where a bit or a state was charged.

<!-- page -->

## 2.2. A cycle of disagreements

Compare two different complete inputs with identical public transcript. Use vertices $(i,t)$ for readers at ticks. Draw two kinds of directed edges.

**Input.** For each differing job of type $i$ released at $r$, draw an edge from $(i,a)$ to $(i+1,r)$, where $a$ is the earlier of its two answer times.

**Storage.** If the two states of reader $i$ after tick $t$ differ, draw an edge from $(i,t)$ to $(i,t+1)$.

At each input edge's tail the two executions differ in the act of answering or in the answer itself. At a storage edge's tail they differ in an outgoing state. In either case, current private inputs or previous private states must differ since the public histories agree. Thus every vertex with an outgoing edge has an incoming edge. Following predecessors gives a simple directed cycle. It uses an input edge since storage alone moves forward in time.

### Counting the crossings

Count just the input edges in this cycle. Every type occurs the same positive number $h$ of times, since each input edge advances the reader index and storage edges preserve it. Give each prefix $P$ a value $z(P)$ equal to its number of counted jobs. Thus $z(o)=0$ and $z(q)=h$.

Let $a_i(t)$ count cycle input edges leaving reader $i$ by time $t$. Their answer times are in the required windows. Summing flow balance over vertices of reader $i$ through tick $t$ gives

$$
\begin{aligned}
z(D_i(t))&\le a_i(t)\le z(R_i(t)),\\
z(R_{i-1}(t))-a_i(t)&=\mathbf1_{\{\text{cycle uses storage at }(i,t)\}} .
\end{aligned}
$$

Hence $z$ cannot increase along deadline or backward arcs. Along a forward job arc it increases only on a differing bit. Along a reader-memory arc it increases only on differing states. This already gives a converse when sender memory is unlimited.

<!-- page -->

## 2.3. A path that also charges the sender

Choose a shortest path from $o$ to $q$ with the fewest arcs. Record the public transcript. For each forward job step record its bit. For each reader or sender memory step record the corresponding state at its specified cut. The extra record has at most $\operatorname{dist}(o,q)$ bits.

### A shortcut property

Before a sender step at cut $t$ the path cannot visit any $R_i(t)$ until it reaches the tail of that step. Otherwise jump directly from that earlier visit to the step's destination for the same sender charge, using fewer arcs.

In particular, all preceding memory steps have cut times strictly less than $t$. To see this, call a vertex early if it is strictly before the released prefix at $t$ on its chain. Until a released prefix is visited the path stays early. A unit advance cannot skip that prefix. A deadline arc out of an early prefix must use a time before $t$, and so must a memory arc. Their destinations are at or before the corresponding released prefixes. The shared endpoints obey the same rule.

### Splicing at the first differing cut

Suppose two different inputs give identical records. Take the first sender step on the path where the inputs differ somewhere by its cut $t$. Splice the first input through $t$ to the second input after $t$. The recorded sender states agree, so the hybrid has the same transcript. Compare it to the second input using §2.2.

Through $t$ all recorded reader states still agree, and recorded job bits agree everywhere. Earlier sender steps have no differences by their cuts, so all released prefixes there have value zero. Consequently $z$ cannot increase on the path up to the chosen step. Yet all differing inputs have been released by $t$, so its tail has value $h>0$, a contradiction.

If there is no such step, compare the original inputs along the whole path to contradict $z(q)>0$. The record is injective. Counting inputs proves the theorem. With a noncausal sender omit sender arcs entirely and use the whole-path argument.

<!-- page -->

## 3. Complementary resources

Take two types with $n$ arrivals of the first followed by $n$ of the second, one bit per tick. Every deadline is $L$ ticks after release. Let $M$ be sender storage and $s$ the storage of the reader who wants the second block. The other reader needs no storage. The exact saving is

$$
\boxed{\min(n,L,M,s).}
$$

The rank code is optimal by §2. At the block boundary every rank requires a reference at the sender and a private bit at the second reader. For $h$ ranks the first selected bit arrives by tick $n-h+1$ and its partner no earlier than tick $n+1$, forcing $L\ge h$. Conversely match the last $h$ of the first block to the first $h$ of the second in order.

### A discontinuity at one tick

For alternating arrivals of the two types, starting with the first, a one-tick allowance and a single bit at the sender and second reader suffice to pair all consecutive opposite jobs in an even stream. Each pair costs one public bit. With immediate answers every bit must be sent by §1. With no memory at the second reader, repeated alternating pairs can still exploit storage at the first reader by shifting the pairing. With zero storage at **both** readers no rank can be formed across distinct ticks.

### An exact capacity region

For a fixed schedule, every simple path $P$ gives an inequality for saving $h$ bits,

$$
a_P+\sum_t b_{Pt}M(t)+\sum_{i,t}c_{Pit}s_i(t)\ge h.
$$

The coefficients count forward steps and the indicated memory steps on $P$. These inequalities are necessary and sufficient on integer budgets. They can be separated by one shortest-path computation. As a function of any one storage budget the saving has diminishing increments. Across budgets the block example shows complementarity, since one resource can have zero value until the other becomes available.

<!-- page -->

## 4. Checks and extensions

### Reproducible finite calculations

The accompanying program memory7.py compares the path formula with direct enumeration. It tries all tuples consisting of one job per type and all disjoint packings of feasible tuples. It imposes no rank order on those tuples. Each selected tuple must meet the deadlines and both kinds of storage constraints. The program also checks the shortest-path shortcut, symbolically verifies all XOR answers and counts the actual references and private bits held at each cut.

| Test | Cases |
|---|---:|
| Fixed budgets on short two- and three-type streams | 10,464 |
| Varying budgets, simultaneous arrivals and ordered deadlines | 3,000 |
| Two consecutive blocks | 1,625 |
| Stateful fixed-message trees for immediate answers | 200 |

These checks exercise the construction and finite examples. The disagreement-cycle argument supplies the converse for arbitrary nonlinear protocols.

### Further problems

The proof uses a common order for releases and deadlines within each type. With nested windows a pair of jobs can have opposite orders. Does an exact packing description survive, or can linear combinations beyond paired differences improve the price?

On a general directed graph one can use the same comparison of two executions to find a cycle of disagreements. A fixed set of input and storage edges meeting every possible cycle gives a lower bound on the public length when the sender is unrestricted. Which graphs admit a matching packing argument?

Finally the causal result in §1 limits the value of memory for immediate answers to at most logarithmic overhead in total bits. Can private state ever remove a growing part of that overhead for repeated copies of one fixed group?

*Notes.* This note addresses Problem 3 in §14 of *What interactions reveal*. Its §9 concerns the common grouping model. Its §7 is the cycle case with unrestricted reader memory. All logarithms here use base two.
