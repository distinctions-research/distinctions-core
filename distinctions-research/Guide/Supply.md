# What has to be ready?

A perfectly ordinary stream of arrivals can feed a highly organized machine. Could a cheaper machine do the same work by starting with some of the order hidden in correlations with the arrivals?

One way to ask the question is to compare the joint state to an unstructured stream beside the same hardware. In the reference state the arrivals are maximally mixed and independent of the hardware. Let $x$ be the relative entropy to that reference. Let $g$ be the amount by which this relative entropy falls through the private channel of the proposed device. Use natural logarithms.

## What a small drop tells us

The mathematical problem is to bound $x$ from above when $g$ is small. The [one-visit calculation](../distinctions-lean/Distinctions/Observer/FormationRecovery.lean) gives, with $0\le b<1$,

$$
z=\frac{2g}{(1-\sqrt b)^2},\qquad
x\le z\left[2+\log\left(1+\frac{1+d^2}{z}\right)\right].
$$

At $z=0$ the bound is zero. The coefficient $b$ bounds how much of the original state survives in a particular recovered mixture. A coefficient below zero needs care. Mix the recovered state back toward the input until the coefficient reaches $b$. Now the proof can use concavity on a genuine line segment.

There are three distinct steps.

1. **Recovery.** Supply a state of the prescribed mixture form, a lower bound on its fidelity to the input, and the fidelity laws in the theorem. They imply a bound proportional to $g$ on the fidelity loss to the reference.
2. **Change of basis.** The [spectral calculation](../distinctions-lean/Distinctions/Observer/FormationSpectrum.lean) takes two probability laws and an overlap matrix for their bases. A domination inequality bounds a second moment by $d^2$. A comparison between fidelity and affinity controls the squared Hellinger distance.
3. **Averaging.** The [finite probability proof](../distinctions-lean/Distinctions/Observer/Formation.lean) first uses a family of linear inequalities indexed by a common slope. Average those inequalities across visits, then choose the slope. This allows the alphabets to change with the visit. If the average loss budget vanishes, the controlled relative entropy per visit vanishes too.

Applying the bound to a particular quantum cloner still requires its recovery certificate, the spectral comparisons and the entropy accounting across the chain. The formal calculation starts where those inputs are available.

Why keep the logarithm? In a [two-eigenvalue example](../distinctions-lean/Distinctions/Observer/FormationException.lean), mixing two distinct positive entries by a small fraction $t$ raises entropy by an amount proportional to $t$. The binary entropy of the mixing choice contains $-t\log t$. The ratio becomes arbitrarily large. A fixed multiplier would lose the distinction between the two costs.

## Which parts of a proposed machine fit?

Two finite calculations separate the mathematical limits from the engineering assumptions.

| Task | What Lean proves | What the application must supply |
|---|---|---|
| [Fit the intermediate states](../distinctions-lean/Distinctions/Observer/MixedSource.lean) | With starting entropy rate $g<\log d$ and processed rate $e\le\log d$, a finite grid through any fixed fraction below one leaves room for all the stated ranks in $d^n$ dimensions for large $n$. At full starting rate, the supplied entropy inequalities force both margins to saturate on every block. | Typical subspaces with those ranks, the entropy comparison and a common gate that continues the retained branches. Here $g$ denotes the starting rate, distinct from the drop above. |
| [Read symmetric flags](../distinctions-lean/Distinctions/Observer/FlagReadout.lean) | A coordinate measurement is optimal in mean and worst case for the specified real ensemble. With three flags, parameter $2/3$ and removal fraction $1-(2/3)^2$ per success, the least remaining mean weight is $(20-4\sqrt3)/27$. | A reduction from the two directions of a physical interaction to that ensemble and a realization of the measurement by the interaction. |

## A clock in a stationary state

Along a chain, let one route carry a vector unchanged and the other apply $W_i$. At the next site the two routes meet. For both to agree without loss, the arriving vector has to match its neighbor and survive $W_i$ unchanged. The [energy identity](../distinctions-lean/Distinctions/Observer/ColdSupply.lean) makes this precise. After factoring out the sine profile, equality holds exactly when the residual vector is constant and every contact fixes it. A separate scalar calculation locates the crossover in the proposed rate function.

Even a stationary ensemble can have a time-dependent correlation. Write $X$ for an energy change under a probe, with a finite probability law. Look at the first time the loss $\mathbb E[1-\cos(tX)]$ reaches a small positive threshold. The [first crossing theorem](../distinctions-lean/Distinctions/Observer/ColdTime.lean) assumes

$$
R^2\mathbb E[X]\ge a>0,\qquad R^4\mathbb E[X^2]\le b.
$$

Choose $c>0$ with $cb\le a$. A threshold $0<\eta\le(ac)^2/8$ is first reached between $R^2\sqrt{2\eta/b}$ and $cR^2$. Thus the time scale is $R^2$ for fixed constants. The loss is even in time. Such a crossing alone cannot tell you which way time runs.

The chain calculation does not yet supply those spectral moments for the Gibbs ensemble. The missing link includes controlling the excited states and their multiplicities.

[Hidden pairings](Pairings.md) · [Noise and repair](Repair.md) · [Formalization guide](Formalization.md)
