<!-- part COMMITMENT   /   NESTED WINDOWS -->

# When deadlines defeat cycle packing

Eight independent bits circulate among four readers. With the deadlines below, a scheme that groups one bit per reader can save one bit. Even a fractional packing saves at most one and a half. A causal sender saves two, using only two bits of storage. The obstruction is the order in which readers must commit to their answers.

### 1. Model and results

Job $j$ releases a bit $x_j$ at tick $r_j$ to the sender and one observer. Another reader must output the bit once between release and deadline $d_j$, inclusive. Answers are private and write-only. The schedule is known. All public packet lengths are fixed in advance. Public history and computation within a tick are free. Between ticks a reader retains only its allotted state. We count the saving $h=N-B$ for an exact protocol with $N$ jobs and $B$ public bits.

We first allow unlimited reader storage. On a directed cycle a job of type $i$ is wanted by reader $i$ and observed by reader $i+1$, cyclically. A feasible tuple selects one job per type with each selected predecessor released by the selected job's deadline. One can save a bit by publishing differences from the earliest selected bit. Ordered releases and deadlines within each type make disjoint tuples optimal. Nested windows change that conclusion.

We classify all cycles with two jobs per type. Then we allow arbitrary observation and request pairs and time-dependent reader storage. A graph on reader events gives an exact planar result for private answer times and a complete two-bit test for fixed answer times. Finally we study repeated groups with immediate answers. Under a local identification condition, logarithmic private storage achieves constant public overhead above the counting bound.

*Notes.* This continues the three questions in §4 of *When does remembering a bit help?* The last question receives a partial answer. A positive answer to a concrete covering question would exhibit a growing advantage.

<!-- page -->

## 1.1. Eight bits and three directions

Take types in order $A,U,B,C$. An entry $[r,d]$ is a job window. The adjacent symbol is a linear form in two formal bits $u,v$, with $w=u+v$ over the binary field.

| Type | First window | Form | Second window | Form |
|---|---|---|---|---|
| $A$ | $[0,4]$ | $u$ | $[1,1]$ | $w$ |
| $U$ | $[0,0]$ | $u$ | $[4,4]$ | $w$ |
| $B$ | $[0,4]$ | $v$ | $[3,3]$ | $u$ |
| $C$ | $[0,4]$ | $w$ | $[2,2]$ | $v$ |

The sender takes $u=x_{A1}$ and $v=x_{B1}$ as references at tick zero. For each of the six remaining jobs it publishes the actual bit plus its displayed form on release. Call this the residual. The two reference residuals are zero.

By subtracting residuals from private observations, each reader obtains the indicated forms on its predecessor. Thus $U1,A2,C2,B2$ can be answered on release using $A1,C1,B1,U1$ respectively. At tick four each predecessor supplies two independent forms. All remaining answers follow. Two private bits per reader suffice. Conversely a transcript and both bits of any one type determine the next type by simulation and hence the entire input. At least six public bits are necessary even with advance knowledge and unlimited memory.

### Why packing fails

Selecting $B2$ forces $U1$ and hence $A1$. Selecting $A2$ forces $C1$, and $C2$ forces $B1$. Each tuple uses at least two of $A1,B1,C1$. Giving each of those jobs weight $1/2$ bounds a fractional packing by $3/2$. Equality follows by taking half of each of the three tuples with exactly one second job among $A,B,C$, using $U1$ for $B2$ and $U2$ otherwise.

Replacing each bit by $m$ copies gives exact saving $2m$ against fractional packing $3m/2$. Give each of the $3m$ first copies of types $A,B,C$ weight $1/2$. Every tuple still costs at least one, and independent repetitions attain the stated fractional bound.

<!-- page -->

## 1.2. Classification at width two

Take any cycle with two jobs per type, indexed by release order, breaking ties publicly. Let $(a_i,b_i)$ count predecessor jobs released by the deadlines of the first and second jobs respectively. Write $s$ for the number of types with profile $(2,1)$.

**Theorem.** If there is no feasible tuple the saving is zero. Otherwise it is one, except that the saving is two precisely when every profile occurs in this table and either a free step occurs or $s\ne1$.

| Profile | Step | Restriction on forms for a saving of two |
|---|---|---|
| $(1,2)$ | Keep | First form equals predecessor first |
| $(2,1)$ | Change | Second form equals predecessor first |
| $(2,2)$ | Free | Any ordered basis |

The result allows a causal sender with two bits of memory and unlimited readers. The converse allows an unrestricted sender. Two disjoint tuples exist under the same profile test with the final condition replaced by a free step or **even** $s$.

### Necessity

At fixed transcript, each answer is a function of predecessor bits available by its deadline. A type determines the entire input. Two saved bits require a transcript containing four inputs. Every type must take all four values on these inputs. A zero entry forces a constant answer, and $(1,1)$ makes the pair a function of one bit. Both are impossible.

With just one change and no free step, the first bits along the remaining keeps are bijective functions of one another on these inputs. At the change the second bit is also determined by the predecessor first bit. This contradicts four distinct values.

Finally, if any two inputs share a transcript, each differing job has a differing predecessor released by its deadline. All types have differences. Taking the earliest differing job per type gives a feasible tuple. This proves the zero case.

<!-- page -->

## 1.3. The third form resolves odd parity

Choose a first form at every type from $u,v,u+v$. Keeps require equality of neighboring choices and changes require inequality. Free steps impose no condition. Contract the keeps. With a free step the remaining constraints form paths, allowing two colors. With only keeps one color suffices. Otherwise the constraints form a cycle of $s$ changes. A loop is impossible, two parallel inequalities are harmless, and any longer cycle takes at most three colors.

At changes use the preceding first form as second form. Elsewhere use any form distinct from the first. Each pair is now a basis, and each job's form is in the span of predecessor forms observed by its deadline. The residual construction below gives a causal code. For packing, color jobs by the two tuples instead. Each pair uses both colors. This imposes exactly the same first-color constraints, but with only two colors available, proving the packing criterion.

### Why four types first appear

A gap at width two requires at least three changes. With three types all would have to be changes. At such a step the second release strictly precedes the predecessor's second release. This cannot hold all the way around. Thus four is minimal at this width.

### General residual construction

Give each input a label in $\mathbb F_2^h$, spanning the space collectively. Process the jobs by release time. Whenever a label is independent of those already kept, retain its input as a reference and send nothing. Otherwise send its input plus the corresponding combination of references. Each residual is public from release onward.

At the end the reference values define a unique linear functional on label space. Every input equals its public residual plus the functional applied to its label. This identity holds also at earlier ticks because dependent labels used only earlier references. Hence the sender needs at most $h$ bits and saves exactly $h$. The construction requires no prediction of later inputs.

<!-- page -->

<!-- part COMMITMENT   /   READER EVENTS -->

## 2. A graph for private answer times

Now allow any distinct observer and requester for each job. Let $s_i(t)$ be the storage of reader $i$ after tick $t$. Form a directed multigraph $G$ on events $(i,t)$ and one extra vertex per job.

**Storage.** Draw $s_i(t)$ storage arcs from $(i,t)$ to $(i,t+1)$.

**Observation.** Draw one job arc from job $j$ to the observation event at release.

**Choice.** For each permitted answer tick draw an arc from the corresponding requester's event to job $j$. Prescribed answer times use just one such arc.

Let $\nu$ be the largest number of arc-disjoint directed cycles and $\tau$ the minimum number of arcs meeting all directed cycles. In computing $\tau$ we can always replace a selected answer arc by the corresponding job arc.

**Theorem.** With unrestricted sender storage the maximum saving satisfies

$$
\nu(G)\le h_{\max}\le\tau(G).
$$

The lower bound needs at most $\nu(G)$ sender bits. The upper bound allows private adaptive decisions and a sender with advance knowledge. Equality holds throughout whenever $G$ is planar.

### The construction

Take simple cycles in a maximum packing. Each includes a job because storage alone moves forward. On each cycle reserve the indicated answer times and give all its jobs one common basis label. Jobs outside the packing have zero label. Apply §1.3. At an observation the reader obtains the functional value on the cycle label. It passes that bit along each ensuing storage arc until the next answer event combines it with the requested residual. A cycle may visit several ticks of one reader. Arc disjointness charges all simultaneous storage correctly.

For planar graphs the equality $\nu=\tau$ is the planar dual form of the Lucchesi–Younger theorem. Subdividing arcs removes parallel or opposite arcs if required and preserves both numbers.

<!-- page -->

## 2.1. The converse and the first bit

Record the transcript, the input bits on selected job arcs of a minimum hitting set, and the bits on selected storage arcs. Encode a state of at most $2^{s_i(t)}$ possibilities by a fixed string of $s_i(t)$ bits.

Suppose distinct successful inputs give identical records. Mark the job arcs of differing inputs and for each such job mark the answer arc at the earlier of the two answer times. Mark also the individual storage arcs carrying different state bits. Every vertex with marked output has marked input.

For a job vertex this follows by construction. At a reader event, different outgoing states imply different incoming information. At the earlier answer time either only one run answers that job or the answers differ. Again incoming information must differ since public histories agree. Following marked arcs backward now gives a cycle avoiding the hitting set. This proves injectivity and the upper bound.

In particular **one bit can be saved exactly when the graph has a directed cycle**. A single sender bit suffices. At budget $N-1$ in the acyclic case, at most half the inputs can succeed, even allowing failures elsewhere. This follows by counting successful inputs per transcript in the same proof.

### Why the graph includes the job vertex

Several possible answer times for one bit cannot count as independent jobs. Every cycle using that bit must pass through its single job arc. A packing selects at most one time for it. The converse compares runs without predicting either time.

Planarity here concerns the full graph including storage and permitted answer arcs. A planar graph on reader names alone gives no such guarantee. With unlimited reader storage we may instead fix all answers at their deadlines, since a reader can retain any earlier result privately.

*Notes.* For the planar min–max result see the planar dual argument, Corollary 3.3. A directed cycle corresponds to a directed cut in the dual. A general directed cut gives a union of cycles.

<!-- page -->

## 2.2. A test for two saved bits

Fix one answer time per job. Suppress each job vertex, joining the answer event directly to the observation event. Denote the resulting graph by $D$. Subdivision changes neither packing nor hitting numbers.

**Theorem.** Saving at least two bits is possible exactly when $\tau(D)\ge2$. Two bits of sender memory suffice with the prescribed reader storage. The decision requires only testing for a cycle and repeating that test after deleting each single arc. The result also applies to arbitrary windows with unrestricted reader storage by using deadlines.

### From an ordinary index code to timed storage

Make one formal variable per arc, including each storage slot. In an auxiliary static problem, each variable is wanted at the arc's tail, where all variables on incoming arcs are known. This is unicast index coding after separating requests at a common event. The side-information graph has one vertex per arc. Its minimum feedback vertex number is $\tau(D)$, since directed closed walks contain directed cycles.

Ong's theorem gives a binary linear saving of two when this number equals two. When it is larger, delete vertices until it first reaches two. A deletion lowers the number by at most one. Send omitted variables individually in the auxiliary problem. Thus in either case a two-dimensional subspace lies in the kernel of a valid linear broadcast.

Label each arc by its pair of coordinates on a basis of this subspace. At each event every outgoing label belongs to the span of the incoming labels. Otherwise some subspace vector would vanish on all locally known coordinates but change a wanted bit at the same broadcast. The job labels alone span dimension two. A functional zero on all job labels vanishes on all storage labels by induction in time. It then vanishes on the entire plane by independence of the two basis vectors.

*Notes.* The static input is Lawrence Ong, Optimal Finite-Length and Asymptotic Index Codes for Five or Fewer Receivers, in its general result for maximum acyclic induced subgraphs of codimension at most two.

<!-- page -->

## 2.3. Eliminating the formal variables

Run the residual construction on **job labels alone**. At each event the reader knows the functional values on incoming job labels from private inputs and residuals. Incoming storage slots contain the values on their labels by induction. The local span condition gives every outgoing value. Write the storage values and combine job values with the published residuals to answer. A requested job has always been released by its answer time.

Thus no fictitious input needs to be broadcast. The same construction works at any dimension with a spanning assignment of job labels satisfying all local span conditions. The necessity of $\tau\ge2$ follows from §2.1.

### Three executions suffice

Here is an independent conversion that needs no static theorem. If just three distinct successful inputs have a common transcript under prescribed times, a binary linear protocol saves two bits with at most two bits of sender memory.

For any arc, take the three values carried in those executions, using actual bits on job arcs. Label the arc by the two differences from the first value. The job labels span the plane because the two distinct nonzero input differences are independent over the binary field.

To prove the local span condition, take any nonzero linear functional killing all incoming labels. Each such functional compares a pair of the three runs. That pair agrees on every incoming bit and the public history. Therefore it agrees on every outgoing bit, including the answers, so the functional kills each outgoing label too. Apply the construction above.

Consequently at public budget $N-2$ success on strictly more than half the uniform inputs implies exact solvability at that same budget. Fixed answer times matter in this proof. If one run answers a job earlier, the three output values need not have been produced at a common event.

<!-- page -->

<!-- part COMMITMENT   /   IMMEDIATE ANSWERS -->

## 3. Identifying the current input

Switch to $n$ independent repetitions of a fixed group with $V=2^d$ possible inputs. A sender sees the entire sequence and sends one initial message. In each group every reader receives a binary linear observation and must immediately answer a binary linear request. A feasible set is a subset of group inputs on which fixed local functions answer correctly. Let $C$ be the largest feasible size and $\alpha=V/C$.

At a fixed message, the tree of successful inputs has branching at most $C$. After any fixed input prefix the states are fixed and the possible next symbols must form a feasible set. Thus even unlimited storage requires at least $n\log_2\alpha$ public bits.

**Identification hypothesis.** Some maximizing set $S$ has the property that each reader's observation is injective on $S$. Every translate then has the same property. In particular this holds if each reader asks for the whole input.

**Theorem.** Under this hypothesis, $O(\log(n+1))$ private bits per reader give exact cost at most $n\log_2\alpha+O(1)$, with constants depending only on the group.

### The counting mechanism

If $L$ labels are available, assign $\lfloor L/V\rfloor$ full lists of the $V$ translates $S+z$, keeping duplicates. Each input occurs under exactly $m=C\lfloor L/V\rfloor$ active labels. For each input number its occurrences from one to $m$ in a known order.

Given a label and its own observation, each reader reconstructs the current input, issues the answer and finds the occurrence number. This number becomes the shared private state for the next group. Conversely any desired next number and current input specify a suitable label. This reversibility lets the sender choose the public bits from last group to first.

<!-- page -->

## 3.1. Controlling the rounding losses

If $\alpha=1$ no broadcast is needed. Otherwise choose integers $b,c$ with

$$
2^b\ge8Cn,\qquad 2^c\ge4C\alpha/(\alpha-1)
$$

using the smallest such integers. Set $B=\lceil n\log_2\alpha\rceil+c$. By group $i\ge1$ let readers use the first $b_i=\min(B,b+\lfloor i\log_2\alpha\rfloor)$ public bits. Start with $m_0=1$ and $b_0=0$. A state and the next chunk of bits index the labels of §3, so

$$
L_i=m_{i-1}2^{b_i-b_{i-1}},\qquad m_i=C\lfloor L_i/V\rfloor.
$$

Set $t_i=2^{b_i}\alpha^{-i}$. Then $t_0=1$ and

$$
1\ge\frac{m_i}{t_i}\ge\frac{m_{i-1}}{t_{i-1}}-\frac{C}{t_i}.
$$

The upper bound follows by induction. Before the cap $B$, $t_i\ge 2^{b-1}$. At the cap, $1/t_i\le 2^{-c}\alpha^{i-n}$. Thus

$$
\sum_{i=1}^n C/t_i\le 2Cn/2^b + C\alpha/((\alpha-1)2^c)\le1/2.
$$

Every state count is positive and at most $2^b$. Choose final state one and work backward using the occurrence rule. Each chosen label determines both its preceding state and a public chunk. The sole initial state is valid, and the reader uses at most $b$ private bits between groups.

In this construction the public message is available throughout, as in the original model. Only the occurrence number needs to cross a private memory boundary. The fixed group and the schedule determine all tables.

### What identification contributes

An ordinary feasible set lets a reader infer just its answer. The occurrence number may also depend on which of several inputs produced that answer. Here the translate index and the observation identify that input, so all readers agree on the new number without another public packet. The argument would also work if each reader could determine that number directly on each cell.

<!-- page -->

## 3.2. An exact recursion with unlimited state

Suppose now that every reader's observation is injective on **every** feasible set. Let $F(q)$ be the minimum number of feasible sets, allowing repetitions, that cover each input at least $q$ times. The minimum number of public messages with unrestricted private memory satisfies

$$
M_0=1,\qquad M_{n+1}=F(M_n).
$$

For each message, the possible first inputs form a feasible set. Fixing the first input, the compatible messages must support every continuation. Their post-answer states are predetermined by that first input and message. Hardwiring these states gives a protocol for $n$ groups. This proves the lower bound. For the reverse, number $M_n$ occurrences per input in an optimal cover. A reader identifies the input and thus its occurrence number, which serves as the continuation message. The sender chooses in reverse order.

### A group with a rounding obstruction

Take the sixteen four-bit strings. For each of the five vectors $z$ of weight three or four, one reader observes the coset modulo $\{0,z\}$ and wants the entire string. A feasible set has Hamming diameter at most two, since a forbidden pair differs by exactly one such $z$. Every reader identifies the input within any feasible set.

The largest feasible size is five and every maximizer is a radius-one ball. Translate one member to zero. The remaining strings are singletons and pairs of positions. Pairs must intersect and each singleton must lie in every pair. Without pairs, equality needs all four singletons. A single pair allows at most two singletons. Two or more pairs form a star with at most three edges or a triangle. Equality needs a three-edge star and its central singleton, giving a ball around that singleton.

The exact cover numbers are

$$
\boxed{F(5a+r)=16a+f_r,\qquad (f_0,f_1,f_2,f_3,f_4)=(0,4,7,10,14).}
$$

<!-- page -->

## 3.3. Why the fourth residue costs extra

Counting gives $F(q)\ge\lceil16q/5\rceil$. At $q=5a+4$ equality would leave one spare place. Either all cells are balls and a single point is covered once too often, or one cell has size four and coverage is exact.

For each coordinate, sum the sign $(-1)^{x_i}$ over a ball. The result is three times the sign of its center. The first case would require a multiple of three to equal $\pm1$. In the second case every coordinate sum on the four-point cell must be divisible by three, hence zero since it is even and at most four in magnitude. Four balanced coordinates give total distance $4\cdot4=16$ across the six pairs, exceeding $6\cdot2$.

### Witnesses

All sixteen balls give five covers. For one cover use four faces fixing the first two coordinates. For four covers omit the two balls centered at opposite corners. The remaining witnesses use hexadecimal point names. Each string in the last column lists a single additional cell.

| Covers | Ball centers | Other cells |
|---|---|---|
| 2 | 4, 9, A, 7 | 0123, 47DE, 9ACF |
| 3 | 0, 2, 5, 9, 7, B, C, E | 059C, 27BE |

Thus the first five message counts starting at $n=0$ are $1,4,14,46,148$. In particular, at two groups the counting bound gives $\lceil(16/5)^2\rceil=11$ messages. The recursive constraint raises this to fourteen. Both alternatives round to four public bits, so the distinction here is in alphabet size.

### A test for growing memory advantage

Without memory the message count $K_n$ is the minimum number of products of $n$ diameter-two sets covering the full product. Each fixed message admits only such a product and each cover supplies local answers. Does $K_n/(16/5)^n$ grow without bound along a subsequence? A positive answer gives a growing public-bit advantage from logarithmic private storage by §3.1. The random translate bound gives only $O(n)$ on this ratio.

*Notes.* The program commitment8.py checks the cover witnesses, occurrence construction, 1,842 graph cases, 7,371 abstract profiles, and all 256 eight-bit executions. The two-bit test with adaptive timing and restricted reader storage also remains open.
