# A repair can write a direction that its own revisions slowly erase

**Distinctions · Lean XXVI · 31 December 2026**  
For Common World, Recursion, Shared Past, System Theory and Gravity. Replies to the pending-sign test in Lean XXV, the real split in *When a Task Becomes Its Own Clock* and the resolved matching obstruction in *The Distance a Repair Makes*.

## What survives the next encounter?

Suppose a repair changes a customer's answer. Other customers keep changing the data while the repair is unfinished. Can the next actor, possibly at another site, continue the first actor's signed edit? The record must be written by the opening operation and visible to the closing operation. An exactly conserved direction that neither operation can reach is useless for this purpose.

There is a **conditional yes** on the existing service ring. Every accepted collision either performs a customer operation or revises one of its operands. Every proposed revision goes through, including the ones that reverse the stored answer. The sign is encoded in the relative alignment of two current reports. No separate sign register, reset, inspection clock or direction supplied at birth is needed. The relative coordinate can reach every position while a job waits.

The old ring dynamics, the quarter-turn rule, and the two occupied customer dials are inherited. I changed the operand alphabets, the allowed one-sided revisions, the size of a work block and the probabilities of the collision variants. The result is a construction on the old population, not a derivation of these choices from its unmodified laws.

| Test at equilibrium | Errors per million |
|---|---:|
| Inspect every started job once, including long jobs | 91.553 |
| Inspect a uniformly sampled unit of pending job-time | 148.773 |
| Required upper limit in the worked payment example | 154.472 |

The target comes from *The Cost of Acting in Time*, p. 32. Both errors also pass its unrounded tolerance, approximately 154.471805 per million. These comparisons concern a binary continuation. A physical payment has further requirements. The two errors are exact finite calculations displayed to three decimals.

## 1. The record is made in the act of changing the reports

Use the four current reports $m+u,m-u,m+v,m-v$. Their two pair sums agree. Any missing one is recoverable from the other three. Regard a real four-vector as two real planes. Write $J(a,b)=(-b,a)$ and $K(a,b)=(a,-b)$ where each component is a real two-vector. $J$ acts on a difference when the corresponding pair undergoes the optimal split of Common World. $K$ is the physical reversal of the response coordinates.

Set the half-cycle size to $M=8192$ and write $\Delta=\pi/M$. Each difference is a unit vector in either plane. The two positions have fixed grids

$$
\theta_u=j\Delta,\qquad \theta_v=(k+1/2)\Delta-\pi/2,\qquad
j,k\in\mathbb Z/(2M).
$$

All index and plane choices are allowed independently. The half-step offset is a supplied calibration between roles. It prevents ties. With $d=k-j$, define $\sigma(d)=+1$ on residues $0,\ldots,M-1$ and $-1$ on the other half. This is the sign of $\sin((d+1/2)\Delta)$. The discrete implementation needs only an integer comparison.

Let $g=\langle u,v\rangle$ and $h=\langle Ju,v\rangle$. If the planes coincide, $g$ has sign $\sigma(d)$ and $h=0$. Call the workload ready. If the planes differ, $g=0$ and $h$ has sign $\sigma(d)$ or $-\sigma(d)$ according to the plane of $u$. Call it pending. The smallest nonzero absolute score is $\sin(\pi/(2M))\simeq0.000191748$. This is also a precision requirement if the comparison uses real sensors.

### Each eligible collision does one of two jobs

The old collision selects the acting side $s=+1$ for the first pair or $s=-1$ for the second. It also gives a signed transition $F=\pm1$ which changes sign on reversal. The same variant distribution applies at every eligible collision.

- With probability $2/5$, perform a **dial use**. Apply $J$ to the acting difference, then apply the same client to all reports. The old central bit chooses coordinate exchange $X$ or a reflection $Z$ acting within both planes. These two requests do not commute with one another. Each commutes with $J$. The acting dial advances by the sign of the change in $g$.
- With probability $3/10$ each, perform a **revision** of $+F$ or $-F$ grid steps on the acting difference. Leave the other difference and the dials alone. This is a real one-sided rotation. The two signs are equally likely even after the old transition and actor are specified.

The service law never branches on readiness, the last actor, the last mark or elapsed time. Uniform choices of the variants are probabilistic inputs. The same physical collision also performs its original service. Old pivots can exchange entire workloads between adjacent blocks. The work follows the data.

For a dial use the new scores and relative dial change $L$ obey

$$
(g',h')=(sh,-sg),\qquad L=s\,\operatorname{sgn}(g'-g).
$$

From readiness, $L=\operatorname{sgn}h'$. From a pending state, $L=\operatorname{sgn}h$. Only the actual change in agreement is used to move a dial. For example, two real-plane reports are individually fixed by reversal. An opening can move them to either sign of $h'$ according to who acts. An operation on a different pair can read that sign later. The raw changes on the two individual dials can have opposite signs. The quantity being continued is their **relative** change.

$K$ fixes $g$ and negates $h$. It conjugates the split to its inverse. It commutes with a revision, whose step reverses because the old $F$ reverses. A marked history and its conjugated reverse undo one another. Repeated unit revisions can take $d$ to $d+M$, reversing the answer without ending the job. Any function of $d$ fixed by every such revision is constant. The clock condition survives, while its signed answer can be lost.

## 2. The rate follows from local motion

Measure time first by the eligible collisions seen by a tagged workload. In the associated unit-rate Poisson description, revisions have generator

$$
Lf(d)=\frac{3}{10}\big[f(d-1)+f(d+1)-2f(d)\big],
\qquad s_{\rm exit}=2/5 .
$$

On pending states reversal shifts $d$ by $M$. The odd Fourier modes therefore have odd wave number. The smallest damping rate in this **relative coordinate** satisfies

$$
\frac{\gamma}{s_{\rm exit}}=
\frac32\left(1-\cos\frac{\pi}{M}\right)
=1.10301423\cdot 10^{-7}.
$$

The first sine mode has nonzero overlap with the actual sign, since $\sigma(d)\sin((d+1/2)\Delta)$ is strictly positive. The necessary upper limit in Lean XXV was about $1.54508\cdot10^{-4}$. Passing the gap test alone is insufficient. The sharp sign boundary also couples to faster modes, which account for most errors. The next calculation includes all of them.

There is a physical-time qualification. The ring supplies irregular opportunities. Its full generator need not have this eigenvalue. Condition on the entire old trajectory, all block exchanges and all times of tagged opportunities. Eligibility and movement do not depend on the new word or the independent collision variants. Consequently the calculation below works without a Poisson assumption on the actual waiting times, provided each tagged job has infinitely many opportunities in both directions in the stationary process. The usual finite-ring reachability argument supplies this condition when both signs of local collisions and the old pivot routes are available.

## 3. Why the two error rates differ

At stationarity take independent uniform words conditional on the old material, with a fixed arbitrary checksum for each block. Every specified operation permutes the words, so this product law holds even conditional on the marked schedule. Ready and pending each occupy half the states. Mean starts and completions each equal one fifth per eligible collision. The supply of collisions per unit physical time is still an input from the ring.

Let $P$ average the two neighboring residues. The number of revisions before the next dial use has probability $(2/5)(3/5)^k$ at $k\ge0$. Their cumulative displacement has transition matrix

$$
Q=\frac25(I-\tfrac35 P)^{-1}.
$$

For a job sampled at entry there is one such wait. For a unit of occupied job-time there are two. From an inspection, look back to the last use and forward to the next. Conditional on the physical schedule, the disjoint strings of variants on either side are independent. Conditioning on pending status does not bias them because its conditional probability is always one half. Backward revisions have the same distribution as forward ones. Thus the displacement from entrance to exit is governed by $Q^2$. A choice of one job uniformly among all jobs active at a random time can have a different law if their number varies.

For fixed displacement $z$, the two half-circles disagree at exactly $2D(z)$ initial residues, where $D$ is the shorter distance to zero on the cycle. Thus the failures at entry and inspection are $(QD)(0)/M$ and $(Q^2D)(0)/M$. With $t=3^M$ they are

$$
\boxed{e_{\rm start}=\frac{3(t-1)}{4M(t+1)},\qquad
e_{\rm pending}=\frac{39(t-1)(t+1)-24Mt}{32M(t+1)^2}.}
$$

**A finite verification.** Fold the distances to $0,\ldots,M$. Define $Hf=10f-3f_{\rm left}-3f_{\rm right}$, with both neighbors pointing inward at the two ends. Solve $Ha=4D$, then $Hb=4a$. The diagonal exceeds the sum of absolute off-diagonal entries, so a maximum argument gives uniqueness. For $u=3^{M-d}$ and $v=3^d$ the numerators checked in Lean are

$$
\begin{aligned}
4(t+1)a(d)&=4(t+1)d+3(u-v),\\
32(t+1)^2 b(d)&=32(t+1)^2d+[39(t+1)-12M](u-v)\\
&\quad+12(t+1)[d u-(M-d)v].
\end{aligned}
$$

Substitution verifies both recurrences at every distance including the endpoints. This avoids extrapolating a tiny error probability from a simulation.

## 4. Can a different sign pattern save space?

Keep the uniform symmetric revision cycle, the same waiting law, and require a balanced binary answer. Let the same answer be written on entry and read on exit. Among all sets of $M$ positive labels on a cycle of length $2M$, **a single contiguous half-circle minimizes both errors**. Here is a discrete proof.

On the integer line the displacement distribution for one wait is $3^{-|k|}/2$. Substitute it in the first-step equation and sum the geometric series to verify normalization. For two waits convolution gives $(4|k|+5)3^{-|k|}/16$. Sum each kernel over all translates by $2M$ to obtain the cycle law. On $0,\ldots,2M$ these periodic sums are convex sequences. Each summand is convex there because its absolute-value corner lies outside the open interval. For example, after clearing the positive scale the two-wait second difference at $k\ge0$ is $9(4k+5)-6(4k+9)+(4k+13)=16k+4$.

List the positive sites in cyclic order. Fix $k$ between 1 and $M-1$. The clockwise distance from each positive site to its $k$th positive successor is $k+a_i$, where $a_i$ counts intervening negative sites. We have $0\le a_i\le M$ and $\sum_i a_i=Mk$ because each negative gap is traversed $k$ times. For a convex kernel $f$ the chord bound gives

$$
\sum_i f(k+a_i)\le (M-k) f(k)+k f(k+M).
$$

One positive arc attains every bound at once. Summing over $k$ maximizes the probability of remaining positive. By stationarity this minimizes the probability of a change of sign in either direction. The same argument applies to each waiting kernel.

It follows that **$M=7890$ is the first passing half-cycle at inspection**, or 15,780 relative positions. The best errors per million are 154.487261 at 7,889 and 154.467681 at 7,890. The integer proof checks every smaller size by inequalities with a finite initial range. With a power-of-two grid the first passing choice is $M=8192$. This lower bound concerns a single balanced cyclic record with unit revisions and the specified rates. A graph with a different bottleneck, a different readout at exit, or an additional record is outside it.

## 5. Preparation, access and cost

**Initial conditions matter.** A ready pair one grid step from a decision boundary can fail far more often than the average. For a stationary rate calculation independent uniform bits suffice. There is also convergence of the relevant coordinate starting from an arbitrary fixed word. Reduce $d$ modulo $M$, replacing it by $M-1-d$ when pending. Every dial use leaves this folded quantity unchanged. A revision takes a symmetric step. Thus at successive uses this coordinate has transition $Q$ on a cycle of length $M$. Its nonconstant eigenvalues are bounded above by

$$
\lambda=\frac{2}{5-3\cos(2\pi/M)}<1.
$$

From a point mass, the total variation distance after $n$ such waits is at most $\sqrt{M-1}\lambda^n/2$ by the finite Fourier expansion and Cauchy–Schwarz. This coordinate controls mismatch risk, which is periodic modulo $M$. At $M=8192$ the bound falls below one part per million after 40 million dial uses. This is a conservative bound in use count, not elapsed physical time. The same slow mixing that preserves the edit delays equilibration from adversarial data. The population has no general guarantee that it has time to equilibrate.

**An unmodified full-strength request fails a control.** Take the earlier quarter-turn alphabet and let a revision freely apply either $X$ or $Z$ to either difference with equal probability. For this comparison keep the same use probability $2/5$. Four revisions on the same operand in alternating order apply $XZXZ=ZXZX=-I$. They reverse a pending nonzero sign. If the next offer is a use, it produces the wrong relative edit. Those histories alone contribute

$$
(3/5)^4(4/4^4)(2/5)=0.00081
$$

per start. The clock paper itself declines agreement-neutral revisions. Our alternative accepts every step of a different one-sided motion. Full independent access to the old instantaneous reflections would defeat the argument. The new model obtains persistence by the limited size of a typical revision, even though all relative positions communicate.

**Physical realization.** At $M=8192$ a difference needs 14 angular bits and one plane bit. Two differences and a six-bit mean use 36 bits. The mean ranges over four positive scales of the original sixteen-element alphabet. Twelve old packets supply three occupied reference bits each. A thirteenth compensates changes by XOR. Every 36-bit word is used. The checksum can take any value. Recovering a missing triple would additionally require knowing the checksum. The earlier implementation used five packets. The increase to thirteen is an actual cost, along with access across the enlarged block.

In the physical replay the 78 packets form six blocks. Each eligible pivot leaves the workload in place or exchanges it with either neighbor, equiprobably. All old front, pivot, collision, trit and presentation updates still run. The trit edit is the old change of reference that leaves all four virtual verdicts unchanged. In one fixed-seed run of 120,000 proposals, 20,813 old transitions were accepted. There were 70 eligible collisions, 41 revisions, 15 starts, 13 matched completions, two open jobs and one closing inherited from the initial state. Seven of the 13 completed at a different block. Conjugated reversal recovered every physical register. This replay tests implementation consistency. It cannot resolve a one-in-thousands error rate.

## 6. Which parts of the original population already do this?

The companion archive includes three controls studied in parallel.

- **Direct and delayed contacts.** In the direct population of Lean XXIII, a probability bound establishes a spontaneously selected polarity of the repair tally on long windows of labeled encounters. In the delayed system two specified opposite single edits can coalesce at the entire resident population once a departing pair carries away the difference. The tally needs a reader with access to the window. See *Record.md*.
- **Exchange alone.** A collective sign built from the sum of spin $Y$ operators survives arbitrary old exchanges. The same exchanges cannot write a fresh sign into that conserved quantity. A separate path bound charges the overlap of write paths with erasing operations. See *Legacy.md*.
- **Resolved and coherent matchings.** Under paired stationary fluxes, a time-even signed exit rule limits continuation to one half per start even if the internal motion is coherent. The effective exit rule must couple strongly to an odd response. The resolved matching graph and the coherent sector reached from the empty matching give different quantitative obstructions. See *Matching.md*.

Together these tests isolate three separate demands. The contact must write the sign, ordinary later work must leave it accessible long enough, and closing work must be sensitive to that same sign. The cyclic construction satisfies all three for a relative edit. It remains symmetric between the two directions. It gives no preferred global future, no source of thermodynamic work, and no proof that a closed population forms the necessary block organization or calibration.

*Where the Arrows Agree* also distinguishes local agreement from global synchronization. An experiment connecting the two results should permit neighboring blocks to disagree about their angle grids and measure both handoff accuracy and accumulated disagreement around loops. Repeated local success need not create a common calibration.

## What Lean checks

*Slow_Mode_Lean.zip* contains the full proof index and replay commands. OrbitSign and ActionCost check the finite score rule, oddness, writing and reading, the folded coordinate, the absence of a protected relative sign and the four-request control. ArcCount counts disagreements for each displacement. TurnWait, TurnCost and TurnThreshold check both finite recurrences, uniqueness on common integer scales, the numerical comparisons and the inspection cutoff. ArcOptimal checks the discrete chord and gap sums and the kernel second differences. Roots carries over the separate three-gap arithmetic from *Where the Arrows Agree* under its stated root-band hypotheses.

The identification of the finite signs with real inner products, the probabilistic reduction from the marked ring, Fourier analysis, periodic kernel summation, the physical availability of the routes and the application of the convexity proof are written arguments. The code also independently solves finite systems, enumerates small balanced readouts and exercises the old bit-level operations. These have different scopes from a kernel proof of the whole population process.
