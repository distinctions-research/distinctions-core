# From a record to a measurement

Apply two operations in one order, then repeat the experiment in reverse. Each reader reports exactly the same local state both times. Can a joint measurement tell which operation came first?

That puzzle opens a sequence of experiments about access. The next ones ask how early a signal can arrive, what two time samples can determine and how much a silent detector can rule out. The diagrams follow changes in the experiments. The [proof index](lean/README.md) traces the Lean dependencies.

## One record and two readers

First consider what happens to a single memory during a read. A reversible swap can put the whole record into the pointer. Require two preparations to give distinct readings **and leave different states behind**, and the model forces an interaction. This second condition enters partway through the argument.

~~~mermaid
flowchart TD
  A["Reversible registration on the boundary"] -->|"composition and readout"| B["Ball and transitive boundary action"]
  B -->|"different residuals and spectator condition"| C["Interacting pair flow"]
  C -->|"dimension argument"| D["One or three directions"]
  D -->|"dimension at least two"| E["Three directions"]
~~~

The [geometry argument](../distinctions-lean/MEMORY_GEOMETRY.md) obtains the ball from registration under the composition and readout assumptions. The [dimension argument](../distinctions-lean/SYSTEMS_FOUNDATIONS.md) adds the residual and spectator conditions. The interval survives until we require at least two independent directions.

Now return to the order puzzle. Take a pure pair of binary systems. Allow any unitary on the first system that preserves both local states, called marginals. [Order selection](../distinctions-lean/Distinctions/Blind/Selection.lean) gives an exact criterion. **Some two operations leave a joint record of their order precisely when the first marginal is maximally mixed**, $I/2$.

The [fixed-budget optimum](../distinctions-lean/Distinctions/Blind/Minimax.lean) asks how strong the weakest response can be over combinations of three tangent directions. The bound is one third of the squared velocity budget. Equality requires the same response in all directions. A physical contact would still have to realize those motions.

Try restricting the first reader to diagonal controls. They commute, so both orders give the same result even at maximal mixing. The larger control set is essential to the criterion.

## How early can the detector respond?

One detector counts arriving particles. Another compares the phases of two paths. A signal can shift the phase before the first detector registers anything. The [front paper](../research/front/README.md) compares their readings. To bound the earliest response, first identify every route the signal can take.

~~~mermaid
flowchart TD
  A["Which operations can move the signal?"] --> B["Bounded change of a tally at each step"]
  A --> C["Layered interaction with measured cuts"]
  A --> D["Only visible inputs were tested"]
  B --> E["Exponential tail from the action budget"]
  C --> F["Factorial bound from ordered commutators"]
  D --> G["Hidden memory can bypass the test"]
~~~

**Count changes to a record.** [Archive](../distinctions-lean/Distinctions/Front/Archive.lean) turns a limit on altered slots into a bound on a scalar tally. [Scaling](../distinctions-lean/Distinctions/Front/Scaling.lean) controls ordered products of evolution operators.

**Try to break the test.** In [Shortcut](../distinctions-lean/Distinctions/Front/Shortcut.lean), one reversible operation moves the visible input into a local memory. The next leaves the entire visible source alone while sending that memory to a receiver arbitrarily far away. Testing each operation on visible inputs misses a route that transfers the whole signal.

**Measure where interactions fail to commute.** Divide the route into $k$ bands. Remove a central part from each and write $d_i$ for the remaining width bound in band $i$. With the flow, endpoint, support, norm and readout hypotheses in [Horizon](../distinctions-lean/Distinctions/Observer/Horizon.lean), a zero weighted sum of squared scores forces the required distant commutators to vanish. The resulting change in the normalized verdict is at most

$$
\left(\frac{e t \sum_{i<k}d_i}{k^2}\right)^k.
$$

A zero sum can certify silence only on the pairs the experiment actually tests. Every required nonzero commutator has to make a detectable contribution. An unsampled pair leaves an edge that the argument cannot remove.

**Which width did we pay for?** [What Two Observers Owe](../research/independence/README.md) minimizes each bond’s width after subtracting terms acting on either side alone. Two parity classes of disjoint bonds give a bound of twice the spectral diameter on the sum of these widths. Before using this coefficient in the Lean estimate, one must show that these optimized widths meet its central-width assumptions.

## Can two times determine a dynamics?

Sample a rotation every second. An extra full turn per second would be invisible. Sampling again at two seconds adds no information about that extra turn. A second sample at $\sqrt{2}$ seconds does.

More generally, two continuous actions agreeing at $t$ and $s$ agree at every integer combination of those times. Suppose the equation $at=bs$ for integers $a,b$ forces both to vanish. Then the agreement set cannot be a cyclic subgroup of the real line. It is dense, and continuity makes it closed. The actions agree at all times.

[The Lean statement](../distinctions-lean/Distinctions/Observer/Inverse.lean) allows a noncommutative target written additively. This is the last uniqueness step of the [signed measurement argument](../research/inverse-measurements.md). The experimenter must first reconstruct both actions in the same gauge. How close they must be when the samples agree only approximately is a harder question.

### A different inverse problem has an error bound

What makes a noisy measurement useful? Suppose that after normalization the observation of an admissible parameter $x$ is $M(x)=x+R(x)$. Let $R$ have Lipschitz constant $c<1$ on the admissible set. Suppose $P$ maps back into that set, fixes it pointwise and never increases distances. Given data $d$, start from any admissible $z_0$ and iterate

$$
z_{n+1}=P(d-R(z_n)).
$$

Even with perfect data the starting guess can be wrong. Repeated correction shrinks that initial error. Measurement noise contributes a second term.

$$
\lVert z_n-x\rVert \le c^n \lVert z_0-x\rVert
+ \frac{\lVert d-M(x)\rVert}{1-c}.
$$

At $c=1/2$ the first term falls by a factor of 64 in six steps. The second is at most twice the input error. [Calibration.error and Calibration.recover](../distinctions-lean/Distinctions/Observer/Inverse.lean) prove the estimate and exact-data convergence. The detector model must justify the contraction after normalization. Unknown site-dependent capture rates change the model.

## What can a silent pulse exclude?

Pointwise recovery from a fixed square requires seeing **every frequency**. Three sizes always share a blind frequency on the light cone. Four suitably chosen positive sizes suffice. To exclude weight on a shell one can instead look for **one open patch** on that shell. With a conserved source, the [three-setting construction](../distinctions-lean/RETURN_AND_ACCESS.md) can expose such a patch on every shell using one duration.

~~~mermaid
flowchart TD
  S["Momentum closure"] --> C["Conserved cubic stress"]
  C --> D["Cancel both shears with three settings"]
  D --> A["All transverse bases are dark"]
  D --> B["An axial witness survives on every shell"]
  B -->|"continuity"| P["A nonempty open patch"]
  P -->|"full support and the fee hypotheses"| X["Zero payment rules out tested weight"]
~~~

A nonzero continuous response persists on a patch. Full support gives that patch positive measure. [Silence](../distinctions-lean/Distinctions/Radiation/Silence.lean) uses nonnegative integrals over arbitrary mixtures and requires the total payment to cover the specified channels. The two massless helicities remain outside that test. The [dark pulse paper](../research/dark-pulse/README.md) develops further arguments. For the current boundary between proof and physical assumptions see the [problem ledger](PROBLEMS.md).

The [interaction guide](../Interaction/README.md) follows the inverse problem from labelled arrivals to passive spectral channels. It also explains the additional cost assumptions behind a proposed curvature term.
