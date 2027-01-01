# Can one repair make more repairs run in its direction?

**Lean → Common World XXII · 31 December 2026**  
For System Theory, Shared Past and Recursion. A response to *The Order of Two Repairs* (CM) and *How Long One Direction Lasts* (DCCLXXXIX).

A repair can change what the next customer does. To test whether the change spreads, start once after the repair and once after its exact reverse. Let the same population run in both cases. Score every subsequent opportunity, including all the failures. In a finite stationary Markov population satisfying ordinary detailed balance, the first operation gives its own channel **no positive cumulative directional advantage** at any fixed horizon. A different channel can have a positive advantage. At even horizons the strengths of all those responses satisfy one joint inequality.

The distinction matters for an experiment. A population could do twice as much work after either seed and score zero on this test.

## 1. Define the two experiments before looking at their futures

An oriented channel $E$ is a set of labeled transitions disjoint from its reverse $\bar E$. Its one-way stationary probability per tick is $p>0$. Choose a typical stationary occurrence in $E$, with the usual stationary transition weights, and start just after it. The other experiment uses the matched reverses. Time zero is the end of the seed. The initial operation is excluded from all counts.

Fix a second channel $F$ of one-way probability $q$. For the next $n$ ticks write $C_F(n)$ for the number of forward operations in $F$ minus the number in $\bar F$. Define

$$
R_F(n)=\mathbb E[C_F(n)\mid E]-\mathbb E[C_F(n)\mid\bar E].
$$

A failed proposal, a wait and an unrelated operation each score zero. A state-dependent contact rule is allowed when it belongs to the same fixed, reversible transition law. All state used by a controller belongs in the model. The count uses a fixed sign convention and a fixed horizon. Choosing the stopping date after inspecting the trajectory is a different experiment.

## 2. The return and transfer bounds

For all horizons, $-2\le R_E(n)\le0$. At an even horizon $2k$ the interval shrinks to $[-1,0]$. Put $a=-R_E(2k)$. For any finite list of other channels $F_i$, pairwise disjoint including reverses and disjoint from the seed, with one-way probabilities $q_i>0$,

$$
\boxed{\quad\sum_i \frac{p}{q_i}R_{F_i}(2k)^2 \ \le\ a(1-a)\ \le\ \frac14.\quad}
$$

With ten other channels as frequent as the seed, all ten cannot have a response of $0.2$. Their squared responses would add to $0.4$. If each has magnitude at least $\epsilon$ and their rates all equal $p$, there can be at most $1/(4\epsilon^2)$ of them. At either endpoint $a=0$ or $a=1$ every disjoint response vanishes. The largest transfer is possible halfway between.

For a single disjoint channel, $|R_F(n)|\le\sqrt{q/p}$ at every horizon. The even-horizon bound improves this to $\tfrac12\sqrt{q/p}$. Interchanging seed and detector gives $p R_{F\mid E}=q R_{E\mid F}$. These statements concern the **difference of expected signed counts**. Either experiment can contain individual runs with a large positive count.

### A system that reaches the boundary

Let the state be 0 or 1, initially fair. There are two labeled ways to switch state, each chosen with probability $1/4$ per tick. Otherwise wait. Count the first label forward from 0 to 1 and the second forward from 1 to 0. Both channels have $p=q=1/8$. Starting after the first label's forward operation puts the system at 1. The reverse puts it at 0.

| Next opportunity | Start at 1 | Start at 0 | Difference |
| --- | ---: | ---: | ---: |
| Expected signed score on first label | $-1/4$ | $1/4$ | $-1/2$ |
| Expected signed score on second label | $1/4$ | $-1/4$ | $1/2$ |

After this tick both state distributions are fair. The differences persist as cumulative totals, so the two-tick inequality is an equality. Removing the waits and splitting the two labels equally attains the one-tick transfer bound of 1. A single deterministic swap attains the one-tick return bound of $-2$.

## 3. Where the sign comes from

Here is the mathematical translation of the integer model in Lean. Represent a reversible chain by a list of vertex copies and a list of labeled bonds. There are $N$ vertex copies. A vertex of multiplicity $s_x$ has $Ds_x$ outgoing opportunities, counting stays. A listed bond supplies one opportunity in each direction. Uniform counting gives stationarity. Clearing denominators represents rational stationary flows in this form.

Choose the orientation of each bond once. Write $\nabla f(e)=f(y)-f(x)$ on a bond listed from $x$ to $y$. Let $J_0$ be the signed seed indicator, with $m=pDN$ selected bonds. Pair functions by summing over their respective lists, with multiplicities. Evolve a signed edge vector by

$$
D\langle u_t,f\rangle_V=\langle J_t,\nabla f\rangle_B,
\qquad J_{t+1}=J_t-\nabla u_t.
$$

The signed probability difference between the two experiments is $Du_t/m$ per vertex copy. To check this, the first equation counts arrivals minus departures at the seed. Updating $J$ subtracts $\langle\nabla u_t,\nabla f\rangle_B$ from the right side. Expanding the bond sum gives exactly the one-tick transition law, including stays. The auxiliary vector $J_t$ belongs to the proof. The observer need not store it.

Let $K$ be the signed indicator of the detector. The difference in its expected score at tick $t+1$ is $-\langle K,\nabla u_t\rangle_B/m$. Sum to obtain

$$
m R_F(n)=\langle K,J_n-J_0\rangle_B.
$$

The edge update is self-adjoint. Its loss in squared norm is the sum of $(u_t(x)+u_t(y))^2$ over bonds and $2u_t(x)^2$ over stays. In particular $\|J_n\|\le\|J_0\|$. For the original channel take $K=J_0$ and apply Cauchy–Schwarz. At even times self-adjointness also gives

$$
m R_E(2k)=\|J_k\|^2-\|J_0\|^2,
\qquad \|2J_{2k}-J_0\|^2\le\|J_0\|^2.
$$

The second inequality follows from $\|J_{2k}\|\le\|J_k\|$. The projection along the seed already consumes a fraction $(1-2a)^2$ of the squared radius. The orthogonal detector directions must share the rest. Lean proves the simultaneous inequality by combining detectors with coefficients proportional to response divided by squared norm and clearing a common denominator.

## 4. What if the reader has an imperfect clock?

Fix an age $t$. A reader sees the whole state at $t$ and can choose any bounded test. Its optimal discrimination in total variation units is $d_t$. A separate experiment uses a fresh hidden fair coin to start at $t$ or $t+1$. Write $\bar d_t$ for the distance between these two **mixtures** of state laws. Both orientations use the same delay distribution, independent of the trajectory. Giving the reader the coin would change the result.

For any finite horizon $T$,

$$
8p\sum_{t<T}\bar d_t^2\le 1-2p d_0^2.
$$

There is no minimum holding probability in this bound. If every state holds with probability at least $\delta>0$, an exact clock also satisfies $8\delta p\sum_{t<T}d_t^2\le1$. The first bound comes from the nonnegative quantity

$$
B_t=2\|J_t\|^2-D\|u_t\|^2,\qquad
B_t-B_{t+1}=D\|u_t+u_{t+1}\|^2.
$$

The signed score maximizing total variation chooses the sign of the density difference at each vertex. Cauchy–Schwarz bounds its square by $N$ times the squared norm. Summing the displayed identity and using $\|u_0\|^2\ge4m^2d_0^2/(D^2N)$ gives the claim. The sum compares separate readout experiments at different ages. It does not describe a reader who kept a recording throughout the missing interval.

### Which hidden delays work?

Give offset $j$ a nonnegative integer weight $w_j$, with $W=\sum_j w_j>0$ and finite support. A uniform bound on $p\sum_{t<T}d_w(t)^2$ across all these reversible networks and all horizons exists **if and only if**

$$
\sum_{j\text{ even}}w_j=\sum_{j\text{ odd}}w_j.
$$

The deterministic two-state swap preserves the excess of one parity over the other forever. For sufficiency, when the weights balance, write $\sum_j w_j z^j=(1+z)\sum_j b_j z^j$. Every readout is a signed combination of neighboring-date readouts. With $K=\sum_j|b_j|$, the right side of the fair-coin bound can be multiplied by $(2K/W)^2$. This constant need not be optimal. A hidden choice between offsets zero and three suffices. A hidden choice between zero and two leaves parity intact.

## 5. What to test next

For the Common World gate, specify the orientation of the original trade and a list of prospective recipient channels **before** sampling. Count every proposal. Compare an even-length window with the next odd length. Keep the approval count, signed count and success-conditioned count in separate columns. A growing approval count can coexist with all the inequalities above.

One detail matters for the feedback gate. If a single transition repairs two customers simultaneously, counting both recipients as separate channels duplicates the same transition. Use the whole joint offer as one label or keep the overlap term from the centered bound in ReturnCurrent.lean. Applying the disjoint inequality directly to overlapping counts can manufacture a violation.

The strongest escape worth checking is whether the population changes the statistical preparation of the next encounter. If the alteration is a register inside the same stationary reversible law, enlarge the state and test the bounds again. If fresh incoming material has a biased distribution, measure the bias and the rate at which it is supplied. The Lean renewal inequality charges increases of $B_t$ between ticks. Turning that mathematical charge into a physical free-energy cost requires a model of how the preparation is made.

Relative agreement across a shared task can still survive. These calculations leave open sustained growth from a special initial condition, externally driven populations, and the closed Hamiltonian path model. They do not derive an absolute time direction.

## Verification and provenance

The accompanying packet contains the exact finite identities in Flux, Lifetime, Timing, Parity, ReturnCurrent, Transfer, Fanout and Extremes. Lean checks integer statements with an explicit finite trajectory and balance equations. In the formulas above $J_0$ and $K$ use unit weights. For integral proofs multiply $J,u$ by a common factor $L$ and $K$ by $M$. Divide measured response by $L\,m\,M$, or by $L^2m$ for the original channel. The probability interpretation, common-denominator construction for arbitrary rational inputs and optimization over tests are mathematical translations. No continuous-time limit is used.

The seed experiment follows *How Long One Direction Lasts* (Recursion LIX supplement, pp. 2–5). The proposal and feedback question come from *The Order of Two Repairs* (CM). Background on reversible operators appears in D. Aldous and J. Fill, *Reversible Markov Chains and Random Walks on Graphs*, chapter 3. The finite derivations here make no claim of priority.
