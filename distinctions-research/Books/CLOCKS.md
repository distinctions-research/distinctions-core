# The clock nobody asked for

[Experiment](Clock.html) · [Proof dependencies](../maps/lean/README.md#reading-the-arrows) · [What the next reader can demand](SUCCESSORS.md)

On the twelfth day you stop the machine and ask for the same output you would have asked for on the first. You chose one of four instructions at launch. You have never changed it. The machine can stop on any of 24 days, and on every one of them the same final operation has to produce the right pure state. Nobody has asked it to keep the date.

**Under the assumptions below, those 24 days cost at least 25 dimensions.** For at least one instruction, a single measurement on the whole machine can read a date. If you stop on day 12, every possible reading lies between 12 and 24. On day 24 it must be right.

The chance of getting the exact date is at least 1.8237% on *each* day. A uniform guess among 24 days would do better on that number alone, at 4.17%. Now demand 1,000 days of service. The uniform guess drops to 0.1%. The guarantee stays at 1.8237%, still with no guesses earlier than the actual date. The measurement may depend on the instruction and on the service period.

## The experiment that makes time visible

Let $p>3$ count the possible instructions, called labels. Label $i$ selects a fixed linear isometry $A_i$ on the apparatus. Its state at age $n$ is $A_i^n x$ for a common unit launch $x$. The final operation for the chosen label is fixed across all ages. The target is a pure equal superposition of the old position and position $i$. Any accompanying state is allowed. Different target rays have inner product $1/2$ in these coordinates.

There is one crucial restriction on how much the final call can tell the decoder. Imagine applying it immediately, before the first step. Write $z_i$ for its unit output. We require

$$
\left\|\sum_i z_i\right\|^2\ge p(p-1).
$$

This means the possible outputs have a large common part. For example, take a vector of squared length $(p-1)/p$, add a different increment for each label, and let the increments sum to zero. A common linear isometry preserves the required sum. The [balanced input calculation](../distinctions-lean/Distinctions/Observer/ForcedClock.lean) checks this sufficient condition. An extra label tag can violate it.

Let $g_i$ be the projection of $z_i$ onto the good output space. For the endpoint targets it has the form $d_i\otimes r_i$, with $d_i$ the desired ray. Keep $r_i$ unnormalized. The proof needs only $\operatorname{Re}\langle g_i,z_i\rangle=\|g_i\|^2$ and $4\operatorname{Re}\langle g_i,g_j\rangle\le\|g_i\|^2+\|g_j\|^2$ for distinct labels. The [virtual test](../distinctions-lean/Distinctions/Observer/VirtualTest.lean) gives

$$
E=\frac1p\sum_i\|z_i-g_i\|^2\ge
e_p=\frac{(p-1-\sqrt{p+1})^2}{2p^2}.
$$

The machine owes no service at age zero. Since $e_p>0$, at least one instruction fails this hypothetical test. Its launch state lies outside the subspace of successful inputs. An isometric final operation that takes good inputs into the target space can only make the output distance smaller. This is the direction needed in `pullback`.

## One proof, three stopping rules

| What the experimenter demands | What follows | Lean statement |
|---|---|---|
| Correct on every age from 1 through $N$ | At least $N+1$ apparatus dimensions, plus a single age measurement for some fixed label | [width](../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L102) · [forced_clock](../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L90) |
| A monitored first hit with one possible delayed arrival | Under the spectral assumptions below, some label incurs positive weighted squared distance in the first $D$ ages of a $D$-dimensional apparatus | [first_hit_obstruction](../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L134) |
| Unread geometric stopping with at most $d$ phases in each failure amplitude | An explicit lower bound on the mean error, even allowing imperfect service | [unread_loss](../distinctions-lean/Distinctions/Observer/ForcedClock.lean#L152) |

### Exact ages

Fix a label with virtual error at least $e_p$. All positive ages through $N$ lie in its good input subspace. The launch lies outside it. From the state at age $n$, subtract its projection onto the span of ages $n+1$ through $N$. The leftover has squared length at least $e_p$. Indeed, every proposed approximation by later states can be shifted back $n$ steps on the image of the isometry. This preserves the error and turns the approximation into one of the launch by good states.

The nonzero leftovers, from age $N$ back to zero, are mutually orthogonal. This counts $N+1$ dimensions. Normalize the leftovers from ages 1 through $N$ and use them as measurement directions. They span the tested states. The direction for age $n$ is orthogonal to every later state. That is why a reading of 11 is impossible on day 12. The full calculation appears in [age_readout](../distinctions-lean/Distinctions/Observer/AgeRecord.lean#L251).

### A stopping law supplied by the machine

After each miss, $C$ keeps the surviving amplitude. $B$ collects the hit, with $\|Cy\|^2+\|By\|^2=\|y\|^2$. An orthogonal expansion of the waiting input into eigenvectors $v_j$ of $C$ with eigenvalues $z_j$ gives a probability of first hitting at age $n+1$ equal to

$$
\sum_j \|v_j\|^2 (1-|z_j|^2)|z_j|^{2n}.
$$

A positive real part of $\langle y,Cy\rangle$ for every nonzero $y$ excludes a zero eigenvalue on an occupied direction. Then one possible delayed hit gives [positive weight at every positive age](../distinctions-lean/Distinctions/Observer/FirstHit.lean#L89). A component of modulus one may still never arrive. The proof assumes the stated expansion and a separate waiting process. In particular, the prefix result makes no promise about how large its positive error must be.

### A hidden random age

Suppose age $n\ge1$ occurs with probability $(1-q)q^{n-1}$ and the failure amplitude for each label is a sum of at most $d$ rotating terms $a_j^n c_j$ with $|a_j|=1$. At age zero its norm must be at least $\|z_i-g_i\|$ for that label $i$. The age outcomes are stored separately somewhere, even if nobody reads them. Their probabilities add. For $0\le q<1$ and $d\ge1$ the average error over labels and ages is at least

$$
e_p\,\frac{(1-q)q^{d-1}}{1-q^d}.
$$

For four labels, four phases and $q=3/4$, the bound is about **0.2814%**. To understand the fraction, take four equally spaced phases with equal coefficients. Their sum vanishes except on multiples of four. Ages 4, 8, 12 and so on still carry $27/175$ of the stopping probability. [The cycle construction](../distinctions-lean/Distinctions/Observer/Retirement.lean#L403) attains the factor in the model of exponential sums. Realizing that construction together with all the hardware constraints would require a separate argument.

[Run the experiment](Clock.html) from a checkout. Try one phase, then four. At $q=0$ only age one occurs. The bound then vanishes for $d>1$, while a single phase still gives $e_p$. With three labels the virtual floor itself vanishes.

## What the gap above the minimum buys

Write $V(y)=p^{-1}\sum_i\|y_i-\bar y\|^2$, $u=\sqrt{p+1}$ and $\Delta=p-1-u$. When the good outputs factor as above, [record_cost](../distinctions-lean/Distinctions/Observer/VirtualTest.lean#L173) shows

$$
E\ge e_p+\frac{p\Delta}{(p-1)u(u+1)}V(r)
+\frac{(u+1)\Delta}{2p}\left(\frac1p-V(z)\right).
$$

For four labels at $V(z)=1/4$, an excess of $0.0001$ permits residual variance at most $0.000711$. At the minimum $E=e_p$ the projected residuals must be identical. This concerns a record left on the **virtual good output**. The age measurement concerns the **actual apparatus at positive ages**. Both conclusions can hold together.

## Which clock did we find?

The readout counts steps. How could a periodic signal give those steps a pace? A separate [pace result](../distinctions-lean/Distinctions/Observer/Pace.lean#L103) starts from two identities for nonnegative Fourier weights on a cycle. They force positive modes onto multiples of the perturbing harmonic, with a common slope there. If no smaller period fits every active mode, the harmonic is one. Explicit repeated-period examples explain why that hypothesis matters. Deriving the pairing identities from an instrument and fixing the physical time scale remain separate questions.

The age readout assumes access to the whole apparatus and may change with the instruction. Can a single physically available measurement achieve the same guarantee without knowing the label? [The next experiment](SUCCESSORS.md) shows how even the right of another reader to perform a test changes what the present apparatus can do.
