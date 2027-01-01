# Where a History Can Go

[Read the paper](../../Systems/Where_a_History_Can_Go.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

Rotate one half of a maximally entangled pair. Either half seen alone still looks maximally mixed. Bring the halves together and the rotation can change a measurement. This is how the paper stores an address, a label that the receiver can compare with its own reference.

The first experiment uses many copies of that pair and a shared two-state controller, the pilot. The later experiments ask how well a receiver can distinguish nearby addresses after the record moves.

## How many reference copies?

Call the sender’s size $L$, the reference size $M$, the smallest tested angle $\Delta$ and the drive strength $g$. For product sources and the passive pulse of §16F, Theorem 8 characterizes when the chance of a false flip tends to zero uniformly at separations of at least $\Delta$. As $\Delta\to0$ both conditions must hold,

$$
\min(L,M)\sin^2\Delta \longrightarrow \infty,\qquad
g/\sin^2\Delta \longrightarrow 0.
$$

The smaller register sets the resolution. For example, take $\Delta=1/\sqrt L$. Even an arbitrarily large reference leaves the first expression at most one. If instead $\Delta=L^{-1/4}$ and $M=L$, the first expression grows like $\sqrt L$. The second still requires the drive to decay faster than $1/\sqrt L$.

## What moves during the exchange?

**Section 9.** At fixed exposure $0<t<\pi/2$, the state of any fixed number of pairs tends to a mixture of repeated addresses as $L$ grows. The number of pairs inspected stays fixed. Convergence of the entire growing register in trace norm would be a stronger result.

**Sections 14–16.** The proof weights sectors by the angle inferred from the fraction of matches. At any fixed margin beyond the available exposure, transfer in operator norm is exponentially small in $L$, uniformly in the number of scatterings. The intervening controls must preserve the match observable.

## Check particular steps

[Equal marginals](../../distinctions-lean/Distinctions/Blind/Fiber.lean) and [overlaps of repeated states](../../distinctions-lean/Distinctions/Blind/Quaternion.lean) are the kinematic starting points in Lean. The collective limit is a manuscript argument.

[Pulse evolution](pulse.py) compares the radial law with sparse symmetric evolution. [Receiver tests](receiver.py) compare spin multiplicities with direct evolution. [Readout](readout.py) restricts which halves the detector sees. For a detector that can also observe phase, continue to [The Price of a Front](../front/README.md).
