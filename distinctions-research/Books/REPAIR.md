# What a reliable handoff costs

A reader sends a job to the right address half the time. The route to that address carries only a third of the input probability. Where did the reader find the rest?

It can use the signal left on the other two routes. But those routes have suppliers of their own, and the next reader may ask whether each supplier is ready again. Demand a low rate of wrong moves and protect those readiness checks. Under the assumptions below, **at least one supplier has a positive chance of staying unready for a long time**.

A growing mean wait could come entirely from ever rarer, ever longer delays. The theorem rules out that explanation. Here the chance of a long wait stays above a fixed positive floor as long as the advantage in service stays fixed. The guaranteed number of attempts grows in inverse proportion to the error budget.

[Two protected tests](../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L208) · [Three protected tests](../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L110) · [Earlier exact ceiling](SUCCESSORS.md)

## Two ways to check the handoff

Let the orthogonal projection $P$ test whether a supplier is ready. One free step is an isometry $S$ with an inverse and $S+S^{-1}=2cI$. Asking about readiness after $j$ steps amounts to testing $S^{-j}PS^j$ now. The parameter $c$ is common to the missed routes. Their spaces can be represented in one larger input space.

Fix one destination. Write $K$ for the contraction collecting all outputs sent there. The normal job for that destination has successful amplitude at least $g$. Its selected input has norm at most $h<g$. The rest is a sum of $r$ missed contributions $S_i x_i$, each with $P_i x_i=0$ in its own ready test. Each $x_i$ includes its actual route amplitude and has norm at most one. Below we drop the route index and write $P_j=S^{-j}PS^j$ to index tests by time.

For every miss we need another job $v$ for which this destination is wrong. Require $\|v\|\leq1$ and wrong probability $\|Kv\|^2\leq e$. The key comparison is $Pv=PSx$. The two inputs share the same ready component. For each protected test choose a sharp test on the output. On *every* unit input with a definite answer, the joint probability of arriving at this destination and flipping the answer must be at most $\varepsilon$. Checking only the demonstration jobs would be weaker.

| What the next reader can ask | Extra comparison | Choose any fixed $d>0$ satisfying | Effective error $t$ |
|---|---|---|---|
| Ready now and one step ahead | A late version $w$ of $v$ with $w-v=(S^2-S)x$ and wrong probability at most $e$ | $2rd\leq \lvert 4c^2-2c-1\rvert(g-h)$ and $4\lvert c\rvert\sqrt e\leq d$ | $e+\varepsilon$ |
| Ready now, one and two steps ahead | Ordinary jobs suffice | $rd\leq g-h$ | $e+(1+\tfrac45\lvert 4c^2-1\rvert)^2\varepsilon$ |

The second row still applies when $4c^2-2c-1=0$, where the first row cannot supply any positive $d$. It requires an additional protected question. Neither row assumes a lower bound on the probability of becoming ready in a single step.

## What Lean proves

Imagine letting the supplier take one free step and asking whether it is ready. On a no, repeat. After $j$ consecutive no answers the surviving vector is $x_j=[(I-P)S]^j x$. Its squared norm is the joint weight of this route and continued failure. The checks need never occur during the handoff.

For either row, when $0<104t\leq d^4$, there is a missed route and an even integer $N$ for which

$$
N\geq \frac{d^4}{104t},\qquad
\|x_N\|^2\geq\frac{d^2}{4},\qquad
\sum_{j=0}^{N-1}\|x_j\|^2\geq\frac{d^6}{416t}.
$$

The last sum is the expected number of attempts up to the cutoff, weighted by this route. Divide by the nonzero initial route weight for its conditional value. At zero error use the [finite inequality](../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L80) at every horizon. A contributing supplier whose survival tends to zero cannot sustain that exact advantage.

**Try the three-route numbers.** Take $g=1/\sqrt2$, $h=1/\sqrt3$, $r=2$ and $c^2=2/3$. The third test lets us take $d=(g-h)/2$ and $t=e+49\varepsilon/9$. This gives a survival floor a little above $0.001$ of the whole input, or above $0.003$ conditional on that equal-weight route. At $t=10^{-10}$ the guarantee lasts for at least 1,704 attempts. Reducing both errors tenfold multiplies the lower bound on the horizon by ten. This tail estimate leaves the median open.

## Why the error grows only like a square root

Take a second projection $J$ and a vector $y$ of norm at most one with $Jy=0$. Alternate the two tests, keeping the no outcome each time without renormalizing. Let $y_0=y$ and $y_{j+1}=(I-J)(I-P)y_j$. The decisive step is to **collect what the first question removed** before charging for errors.

$$
b=\sum_{j<n} P y_j,\qquad y=y_n+(I-J)b,\qquad
\sum_{j<n}\|P y_j\|^2\leq 1.
$$

Every subtraction reduces squared norm by the weight removed. Cauchy–Schwarz gives $\|b\|\leq\sqrt n$. This argument needs no orthogonality between removals at different times.

Apply $K$ to the decomposition and take the inner product with $Ky$. The remaining term contains $K(I-J)b$. Move $J$ across the inner product, using $Jy=0$. Do the same with $P$ using $Pb=b$. For each test, moving it across the pairing costs at most twice the error in tracking that test times $\|b\|$. The comparison job bounds $\|KPy\|$ by $\sqrt e+\sqrt\varepsilon$. The [pairing estimate](../distinctions-lean/Distinctions/Observer/Alternating.lean#L130) charges the errors once on the collected vector.

~~~mermaid
flowchart TD
  A["Two tests and a late job"] --> B["Reverse input has a large move"]
  C["Three tests and ordinary jobs"] --> D["Recover the previous test"]
  D --> E["Forward input has a large move"]
  B --> F["Alternate negative answers"]
  E --> F
  G["Collect the removed vectors"] --> H["Error grows as the square root of rounds"]
  F --> H
  F --> I["One round equals two attempts in norm"]
  H --> J["Positive survival at a finite horizon"]
  I --> J
  J --> K["Truncated mean bound"]
~~~

- **Two tests.** Set $y=S^{-1}x$ and $J=P_1$. The [timing identity](../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L68) transfers the service gap to $\|Ky\|$. For the contributing route the error term is at most $(\sqrt e+5\sqrt\varepsilon)\sqrt n$.
- **Three tests.** Set $y=Sx$ and $J=P_{-1}$. Use $P_{-1}=(4c^2-1)(P_0-P_1)+P_2$. The corresponding linear combination of output tests can have norm greater than one. [Symmetry alone suffices](../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L44) to move it across the pairing. This costs an extra $4\lvert4c^2-1\rvert\sqrt{n\varepsilon}$.
- **Both.** On unready inputs, the forward and reverse steps compressed to the unready sector sum to $2cI$. They commute and have equal norms on each vector. Consequently [the alternating path has norm](../distinctions-lean/Distinctions/Observer/LocalRepair.lean#L99) $\|x_{2n}\|$ in the first case. [Time reversal](../distinctions-lean/Distinctions/Observer/ThreeRepair.lean#L58) gives the second case. This is a finite inner product calculation, independent of dimension.

Why does a square root give the stated horizon? Write $k=\|Ky\|\geq d$. In either case the total error is at most $\sqrt{26nt}$ by Cauchy–Schwarz. At $n=\lfloor d^4/(104t)\rfloor$, the inequality becomes $k^2\leq k\|x_{2n}\|+d^2/2$, so $\|x_{2n}\|\geq k-d^2/(2k)\geq d/2$. [Monotonicity and rounding](../distinctions-lean/Distinctions/Observer/RepairLaw.lean#L151) give the two remaining bounds.

## Two independent checks on the scale

**Rotations.** When a finite decomposition into angles is available, differencing the active input before commuting the weighted rotation sum gives a [defect bound](../distinctions-lean/Distinctions/Observer/Reflections.lean#L137) of $4M\sqrt\varepsilon\|x\|$. A separate [tail estimate](../distinctions-lean/Distinctions/Observer/RepairTail.lean#L166) starts with residual weights $0\leq r_i\leq1$, hit rates $b_i$ and $4(M+1)^2 b_i r_i\leq1$. If the mean residual is at least $\kappa^2$, survival at $\lfloor\kappa^2(M+1)^2\rfloor$ is at least $3\kappa^2/4$. Multiply Bernoulli’s inequality by $r_i$ before averaging. The [rotation corollary](../distinctions-lean/Distinctions/Observer/RepairTail.lean#L330) still takes its amplitude comparison as input. The direct proofs above bypass it.

**A candidate implementation.** For three routes and positive $c$ with $c^2=2/3$, a filter can equalize the two timings by dropping the direction of their difference. The [filter and decoder calculations](../distinctions-lean/Distinctions/Observer/RepairFilter.lean#L189) give a retained signal sufficient for better than half service. At constant hit rate $b=\max(9e/11,\varepsilon/4)$ the geometric wait is at most $47/[9(e+\varepsilon)]$ for $0<e+\varepsilon\leq1/8$. [Choosing a complete reader](../distinctions-lean/Distinctions/Observer/RepairFilter.lean#L333) still requires the [two error certificates](../distinctions-lean/Distinctions/Observer/RepairFilter.lean#L275). A full construction must prove those promises for every required input. The third test adds a further obligation.

**What remains open.** Determine the best constants, prove the full implementation guarantees, and identify an operational lower bound on the time per attempt. The present result alone gives no elapsed time, heat cost or gravitational response.

[Next · What changes when a connection can be reversed?](CONNECTIONS.md) · [Problem ledger](../maps/PROBLEMS.md) · [Proof map](../maps/lean/README.md)
