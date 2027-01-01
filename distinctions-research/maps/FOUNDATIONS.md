# Which distinctions survive?

Two machines pass every inspection of two outputs at a time. Give each output its own reader and ask everyone to compute at once. One machine needs a one-bit broadcast. The other needs 101 bits. What did all those inspections miss?

A smaller puzzle starts with just two switches. A display preserves enough information to answer every question about the switches, yet editing the display suggests the wrong way to change them.

The 23 papers on abstraction, shared computation and identification trace both failures back to what the observer can ask. The [companion reading guide](../Series/12-Identification/Research_Connections.pdf) compares the last eight papers. The [searchable table](foundations.tsv) gives each result a short identifier, a source location, a technique and the scope of any linked Lean proof.

| Start with a question | First example | Next step |
|---|---|---|
| When can I replace a detailed state with a summary? | [Two input flips](#when-an-answer-survives-but-an-edit-fails) | [Observer stability](#changing-the-observer) |
| How much can local measurements miss? | [One bit versus 101](#what-local-views-can-hide) | [Pooling across copies](#the-last-bit-and-the-cost-of-failure) |
| Which experiment should I run next? | [Two jobs for five bits](#from-a-five-bit-code-to-an-experiment) | [Identification with a hidden table](#when-feedback-pays) |
| Why remember a parity? | [Three readers at two ticks](#four-bits-instead-of-five) | [Remaining questions](#questions-still-open-in-this-series) |

**Reading the evidence.** For a written result, follow the paper link. For a formal result, check the declaration and its hypotheses. A Lean proof sometimes covers just one step of the paper. Finite searches check enumerated cases, and learning experiments report particular runs. A resolution here concerns the stated model and carries no claim of priority.

## When an answer survives but an edit fails

Suppose a summary records $g(x)$ and a reader needs $f(x)$. A decoder on the observed values exists exactly when

$$
g(x)=g(y)\quad\Longrightarrow\quad f(x)=f(y).
$$

To answer many questions, put their answers in a row and use that row for $f$. If the questions include every possible future command sequence, two equal rows remain equal after the same next command. Every later test was already available with that command prefixed. [What can a distinction do?](../Series/01-Manuscript/Distinctions_Manuscript_v4.pdf) develops these tests. [Observers.lean](../Lean/Distinctions/Observers.lean) proves `factor_iff`, `future_stable` and `future_coarsest`.

Now ask for an edit. Let the display show $(u,u\oplus w)$, the first switch and the XOR of both switches. You can recover $w$ from the two lights, so the display retains *all* the input information.

Start at $00$ and ask for the second light to come on. Flipping $w$ gives $01$. Flipping $u$ gives $11$. Both moves cost one switch flip. Editing the display directly would keep only $01$, since reaching $11$ changes two lights. Even a check of independence can miss the problem. Under uniform inputs the lights are independent. Fix $w=0$ and they agree every time, exposing their shared dependence on $u$.

| Question | Resolution | Technique |
|---|---|---|
| How many possible destinations suffice to expose a failed edit? | [Finite orders, §§5–6](../Series/02-Addendum/Distinctions_v4_Addendum.pdf) gives the sharp bound $m+1$ when each destination has at most $m$ minimal detailed representatives. | Check that every coarse improvement is available and at least one representative has no extra rival. One rival per representative witnesses the second failure. |
| When do minimal edits agree on full Boolean cubes? | [Minimal change and independence](../Series/03-Intervals/Distinctions_Boolean_Intervals.pdf) characterizes exactness for an onto map by disjoint active inputs or, equivalently, pairwise independence on **every uniform face**. | Restrict an onto map to a minimal face with a shared input. See [Intervals.lean](../Lean/Distinctions/Intervals.lean), `uniform_iff_exact`. |
| Is the absence of cycles enough on restricted spaces? | [Computing together, observing separately, §§18–20](../Series/07-Blocks/Distinctions_Computation_in_Blocks.pdf) gives a six-label obstruction to realizing a minimal enlargement. | Interval containment rules it out. A finite search excludes smaller obstructions under the stated minimality condition. |

The same [addendum](../Series/02-Addendum/Distinctions_v4_Addendum.pdf) studies when search and rule transfer help a learner. Sections 1–4 report controlled experiments. Their outcomes depend on the training schedule and search budget. The theorem in §§5–6 concerns finite orders.

## Changing the observer

Change a single rule about what the observer can measure, when it can stop or which answers it can combine. Each change below calls for a different test of the representation.

- **Representation.** The [response table](../Series/01-Manuscript/Distinctions_Manuscript_v4.pdf) stays the same under faithful recoding when the interface is kept fixed. Counting distinguishable histories and estimating the dimension of a linear readout answer different questions. A related [finite-language proof](../distinctions-lean/Distinctions/Core/FiniteLanguage.lean) turns indefinite survival of two distinct residuals into a reachable cycle when there are finitely many residuals.
- **Noise.** Suppose a finite table gives each case a vector of visible values and one scalar target. Estimate the mean target of an unknown mixture from its visible averages, each measured with absolute error at most $\eta$. Two mixtures whose visible averages differ by at most $2\eta$ in each coordinate can report the same midpoint. Half their largest possible target gap is the exact minimax error. To see the upper bound, predict the midpoint of the smallest and largest target values consistent with the report. The lower bound follows because the same report could come from either mixture.
- **Time.** In the [stopping example](../Foundations/13-Companions/Distinctions_Active_Observers.pdf), a cue gives no information about the hypothesis but tells the observer when to keep looking. At the same expected duration of 1.01 ticks, using the cue increases the probability of seeing the marker a hundredfold.
- **Reuse.** If a learner may start with at most one archived result, its saving is the best positive improvement among permitted starts. Adding another entry helps only by the amount it beats the current best. [What a distinction must remember, p. 14](../Foundations/07-Reuse/What_a_Distinction_Must_Remember.pdf) explains the resulting diminishing returns and what changes with multiple inputs.
- **Joint constraints.** Requiring even parity on three bits leaves exactly four admissible states. Any pair of bits still takes all four possible values. [Distinctions and computation, p. 2](../Foundations/13-Companions/Distinctions_and_Computation.pdf) uses this example to separate a vocabulary of questions from the allowed combinations of answers.

### A separate planar result

Place $q$ unit vectors along one axis and $q+1$ along the other, for a total of $N=2q+1$. Score a configuration by summing the absolute inner products raised to a positive power over pairs. Write $p_N$ for the endpoint of the initial range of powers for which this arrangement minimizes the energy. The formal counterpart of Conjecture 3.3 of Ben Av, Chen, Goldberger, Kang and Okoudjou gives [strict increase toward two](../Planar/Lean/Conjecture.lean) for $q\ge1$. The [sharper asymptotic](../Planar/Lean/Rate.lean) is $N(2-p_N)\to1/\ln 2$. Classification of all tying configurations lies outside these proofs.

## What local views can hide

Which inputs can share a public message? Within a group assigned the same message, no reader may see the same private information twice and need different answers. [Who needs to see which inputs?](../Series/04-Sharing/Distinctions_Shared_Computation.pdf) applies this test to shared computation. The Lean statement is [`fiber_criterion`](../Certified/Extensions/Communication.lean).

In [Local evidence and global computation](../Series/05-Local/Distinctions_Local_to_Global.pdf), two machines each have 502 active inputs and 202 outputs. For every output pair a relabelling of inputs makes the two truth tables agree. The relabelling can change with the pair. One machine needs **one** broadcast bit. The other needs **101**. A single global encoding has to work across every pair at once.

Let $d$ count outputs. Call the machine that needs fewer bits the easy one. The gap depends on how many rows you inspect together and how many bits you allow the easy machine.

| Observation | Answer in the parity model with disjoint private inputs | Scope |
|---|---|---|
| Can one bit conceal nearly the full $d$-bit cost under pair tests with linearly many inputs? | No. The hard price is at most $d/2+O(1)$. Near-full concealment first occurs at input scale $d^{3/2}$ with leading constant one. | [Observation thresholds, §§4, 21](../Series/06-Thresholds/Distinctions_Observation_Thresholds.pdf) |
| How many rows certify feasibility with one bit? | Four suffice. Matching triples can hide a one-versus-two-bit gap. | [Thresholds.lean](../Lean/Distinctions/Thresholds.lean), `four_rows_one_bit`, `triples`, `hard`, `two_bits` |
| With triple agreement and a fixed two-bit easy budget, what is the sharp coefficient of $d^{3/2}$? | $\sqrt2$. For a fixed easy budget $b\ge2$ the coefficient is $2/\sqrt{2^{b-1}}$. | [Blocks, §§10–13](../Series/07-Blocks/Distinctions_Computation_in_Blocks.pdf) |

Let the easy price grow and the picture changes. With linearly many inputs, inspections of any fixed number of rows can then miss nearly the full cost.

## From a five-bit code to an experiment

Two types of job in [What interactions reveal](../Series/10-Interactions/Distinctions_What_Interactions_Reveal.pdf) differ in just one entry of a five-reader request table. Either job costs three public bits. With $p$ instances of one type and $q$ of the other, the optimal price is

$$
3(p+q)-\min(p,q).
$$

One instance of each costs five bits together and six separately. Two readers know opposite halves of a missing pair, so each can use the same public XOR to recover the bit it needs. For the converse, fix the message and count how many inputs could have produced it without any wrong answers. [FiveReaders.lean](../Certified/Extensions/FiveReaders.lean) proves the exact finite price and additivity across disjoint columns even with a joint nonlinear encoder.

Build $K$ separate five-reader blocks. Give each of $m$ names a row of $K$ signs. Each sign selects one of the two types in that column. If the workload proportions are $w$ and the sign columns are $u_1,\ldots,u_K$, the total price per instance is

$$
C(w)=\frac{5K}{2}+\frac12\sum_{j=1}^{K}\left|w\cdot u_j\right|.
$$

Here $w\cdot u_j$ is the difference between the two job proportions in block $j$. Taking its absolute value hides which job was more common. Reversing every sign in one column or permuting columns leaves every price unchanged. The goal of identification is to predict all future prices.

```mermaid
flowchart TD
  F["Five-reader code"] --> S["Sign-table price"]
  S --> E["Both tables given"]
  S --> H["Table hidden"]
  E --> W["Shortest test by moment search"]
  E --> G["Largest gap by clique reduction"]
  H --> R["Exact recovery by row refinement"]
  H --> P["Approximation after dividing by width"]
```

Given both tables, do you want the smallest test or the largest price gap? The [minimum-order witness](../Series/12-Identification/Finding_a_Distinguishing_Experiment.pdf) uses as few names as possible and can be found in polynomial time. Asking whether the largest gap clears a threshold is NP-complete. [Witness.lean](../Certified/Extensions/Witness.lean) checks the reachable-span argument in rational linear systems. The complexity reduction is in the paper.

### When feedback pays

Hide the table and measure only the optimal prices. Give it 100 names and eight columns, and permit at most four names per test. A [fixed panel](../Series/12-Identification/How_Many_Experiments.pdf) needs at least $\binom{100}{4}=3{,}921{,}225$ tests. Adaptive measurements need at most $8(100-1)=792$. A fixed panel must hit every possible hidden four-set. Feedback lets the observer keep a small basis of sign patterns and split only the classes still in doubt.

Fix the width $K\ge2$ and a sufficiently large bound on names per test. To guarantee a number of tests linear in the number of names, a deterministic strategy needs exactly $K$ rounds of feedback, counting the first batch as round one. The upper construction tolerates errors **strictly below one quarter bit per instance**. [The price of precision](../Series/11-Capacity/The_Price_of_Precision.pdf) studies errors per column. Divide the total tolerance by $K$ before comparing the two conventions.

In [directed exchange networks](../Series/11-Capacity/How_Many_Exchanges.pdf), feedback can lose its entire advantage. For the [single missing coalition](../Series/12-Identification/Collective_Computation.pdf), follow the answers the intact network would give. At each step the alternatives ruled out by a query form a clique. With 16 labels and one possible loss of size eight, a query exposes at most nine of 12,870 candidates. An explicit fixed design reaches **1,430** queries. Adaptation cannot improve that worst-case count.

The last construction uses Chan’s clique count. Section 6 gives a proof of the greedy-code claim in Jørgensen’s Conjecture 4.15 for $n=2k$ a power of two, using Welter’s game. [Collective.lean](../Lean/Distinctions/Collective.lean) checks the cover argument under incidence assumptions. Network realization and the greedy-code proof require additional arguments.

## Four bits instead of five

Three readers each hold a bit for each of the other two. They see a public message, retain one private bit each and answer one tick later. If each remembers whether their two outgoing bits differ, **four** public bits suffice. Keeping one preselected raw observation per reader requires **five**.

For the four-bit solution, publish the parity of each incoming pair. Choose one bit per pair and publish the parity of these three chosen bits. Each reader can use the pair parities to convert its stored XOR into the XOR of the other two readers’ chosen bits. The fourth public bit now gives the reader its own chosen bit. The incoming parity recovers the other.

The [four-page argument](../Series/12-Identification/Three_Readers_One_Bit.pdf) builds on two results. [Deadlines](../Series/12-Identification/Irreversible_Decisions.pdf) turn each write and read into separate events. [Six readers](../Series/12-Identification/Six_Reader_Networks.pdf) classifies the asymptotic saving with cycles and one exceptional nine-edge graph. The three-reader example has exactly six events.

The [direct Lean argument](../Lean/Distinctions/Memory.lean) bypasses that general classification. [Fifteen cut inequalities](../Lean/Distinctions/Networks.lean) characterize feasibility of a six-variable integer packing. The theorem `unit_capacity_separation` checks both optimum values. The comparison assumes that the raw bit’s identity is fixed before its value is known.

What if no reader can wait a tick? With [immediate answers](../Series/11-Capacity/Memory_and_Deadlines.pdf), fixing a successful prefix fixes all carried state and bounds the number of possible next inputs. With nested deadlines, an eight-job counterexample saves two bits when a fractional cycle packing saves at most one and a half.

## The last bit and the cost of failure

[The last bit of a shared computation](../Series/08-LastBit/Distinctions_The_Last_Bit.pdf) bounds the benefit of pooling binary linear tasks when private inputs are disjoint. Joint cost is always at least half the separate cost. Two different tasks can attain equality. One fixed task with repeated ownership stays strictly above half whenever it requires communication.

The same paper gives a 201-reader task with exact price $117n+1$ at every positive length $n$. The rate $117+1/n$ tends to 117 bits per copy. No finite batch reaches that limit. [Batch.lean](../Lean/Distinctions/Batch.lean) explains why lengths attaining a linear lower bound must be closed under addition. Constructing tasks with prescribed attainment patterns is a separate step.

### Two questions solved by the next paper

Section 12.1 of [Composition and the entropy cone](../Series/09-Entropy/Distinctions_Composition_and_Entropy.pdf) singled out two problems. [What interactions reveal](../Series/10-Interactions/Distinctions_What_Interactions_Reveal.pdf) answers both in §§4–6.

1. **Can the price on a single line of mixtures escape every description by finitely many polynomial inequalities?** Yes. Mix two prescribed batches on 102 readers in proportions $1-t$ and $t$. For small $t>0$ the excess over $2359+1427t$ lies between positive constant multiples of $t/\log(1/t)$ and $t/\sqrt{\log(1/t)}$. Those logarithmic bounds exclude the power laws that a semialgebraic curve would have to follow near zero.
2. **Can repetition erase the failure probability in the sparse task?** No. In the 9,111-reader example with at most three ones per row and column, every protocol using $5467n$ bits for $n$ copies fails on at least a $2^{-15}$ fraction of uniform inputs. The proof recovers one common approximate addition table from the successfully decoded triples.

Later work reduced the reader count in the first problem and raised the failure floor in the second.

| Branch | Progress | Verification boundary |
|---|---|---|
| **Entropy** | [Composition](../Series/09-Entropy/Distinctions_Composition_and_Entropy.pdf) embeds an entropy test into mixtures. [Small networks](../Series/11-Capacity/Small_Networks_and_Entropy.pdf) reduces the example from 102 to 30 readers. On the [two-parameter plane](../Series/12-Identification/The_Entropy_Boundary.pdf), the excess over the specified affine price for $0\le z\le1$ and $x\ge0$ vanishes exactly when $x\ge2z$ at every group limit of at least 360. | [Boundary.lean](../Certified/Extensions/Boundary.lean) proves the geometric implication from hypotheses including endpoint costs. The group limit 360 is sufficient. Its minimality remains open. |
| **Reliability** | [Sparse stability](../Series/11-Capacity/Sparse_Stability.pdf) reduces success to three root words. The failure probability at the counting budget is at least one percent for every positive length in this example. In the 9,111-reader example at two copies and 10,934 public bits, the [upper bound](../Series/12-Identification/Sparse_Error_Thresholds.pdf) drops from 48 to 40 successes out of 64. Affine readers reach 32. | [Sparse.lean](../Lean/Distinctions/Sparse.lean) checks a sharp local agreement bound of 10 out of 16. The paper must also recover a single assignment satisfying all gates simultaneously. |

Can an algorithm decide whether the last bit will ever disappear? Even given the limiting rate and a guarantee of at most one bit of overhead, the existence of **any** positive length attaining the rate is undecidable. This holds even for unit triangular binary tasks with at most three ones in each row and column. The argument in *Composition*, §§7–10, encodes operator equations. [Operators.lean](../Lean/Distinctions/Operators.lean) proves the finite-dimensional obstruction used in the explicit example.

## Questions still open in this series

Each row gives a bound or construction and a question it leaves unanswered. The [table](foundations.tsv) separately records which parts of existing arguments await formalization.

| ID | Known result | Next question |
|---|---|---|
| `open-noise` | Under small proportional noise the optimal fixed-panel exponent scales as $\delta^{-2}$. The adaptive lower exponent scales as $\delta^{-2/3}$. | Find the adaptive exponent for per-column target error $\delta$. |
| `open-rounds` | At width four the deterministic query exponents for one through four rounds are $3,4/3,8/7,1$. | Can randomization with error probability at most one third improve them? |
| `open-relay` | Scalar query counts can be exponential with many hidden relays. | Can polynomially many relays force exponential counts? |
| `open-time` | Fixed answer times permit a two-bit saving criterion. | What changes when readers choose answer times with finite storage? |
| `open-size` | Six-reader prices are piecewise linear. Thirty suffice for a non-semialgebraic line. | Locate the smallest reader count in the interval from seven to thirty. |
| `open-33` | The two-copy sparse task admits 32 successful triples. No protocol reaches 41. | Can any nonlinear protocol reach 33? |
| `open-pair` | Pairing works near both endpoints of the four-reader distortion problem at even lengths. | Does a larger group improve the interior for unrestricted rules? |

## Using the result index

[foundations.tsv](foundations.tsv) has one row per result, example or question. Each path starts at the repository root. The `status` field uses `lean`, `paper`, `empirical`, `open` or `guide`. For `paper` rows with Lean pointers, read `scope` before using the declaration. It describes the smaller step covered by that file.

The `relations` field names earlier rows. `uses` identifies a mathematical ingredient, `extends` a change of scope, `specializes` a narrower model and `parallel` a related question. These are reading relationships. For example, `parity` uses `nine` and `deadline` in the written argument although its formal proof takes another route. A dash marks a field with no entry.
