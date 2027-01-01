# What a Record Weighs

[Read the paper](../../Systems/What_a_Record_Weighs.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

If an archive returns all the energy it borrowed, the net bill reads zero. How much did it need at the busiest point in its cycle?

The paper calls the quantity measured during operation the **live charge**. Two tests on the same archive calibrate it in §§4–8. They account for the full transfer, compare with idle operation and specify an exchange on one half of each entangled pair. Assume that the charge is nonnegative on the active symmetric sector. For $L$ repeated Bell pairs, scale $a$ and a maximally mixed pilot, Theorem 1 gives sharp lower bounds.

| Sign of exchange | Lower bound on live charge |
|---|---:|
| Negative | $L/a$ |
| Positive | $(L+2)/a$ |

A measurement that records just the net work across the full cycle could miss both bounds.

## Why shuffle the challenge?

A small coherent error can change the comparison by an amount proportional to its amplitude. The chance of a miss on equal inputs changes only as the square of that amplitude. A fixed challenge location leaves this discrepancy available. Random placement cancels the interference term.

To quantify the difference, let $\lambda$ be the exponential accuracy rate of the probability tolerances in §14. Define the increasing function $I$ on $[0,1]$, with $0\log0=0$, and its truncated inverse $r$ by

$$
I(x)=\tfrac12[(1+x)\log(1+x)+(1-x)\log(1-x)],\qquad
r(t)=I^{-1}(\min(t,\log 2)).
$$

With the polynomial charge bounds and normalization of Theorem 2, the sharp limiting lower charge per letter rises from $r(\lambda/2)$ for a fixed placement to $r(\lambda)$ for a shuffled one. Exact acceptance of equal inputs gives $r(\lambda)$ in both cases. Certifying exponentially small errors from counts can itself require exponentially many trials.

## Which physical assumptions enter later?

The spatial estimates in §§26–31 assume a gravitational constraint, a metric identification and a distribution of the load. Those inputs determine how the operating charge enters the [horizon model](../horizon/README.md).

For finite checks, [rotation](rotation.py) tests the fixed-position effect, [price](price.py) compares charge calculations and [listener](listener.py) evolves a model with paired slots.
