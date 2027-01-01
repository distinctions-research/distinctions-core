# The Price of a Front

[Read the paper](../../Systems/The_Price_of_a_Front.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

Consider two ways of reading a receiver. One detector counts excitations. The other compares the phases on two coherent paths. A virtual transition can shift a phase while barely changing the excitation count. The detectors can therefore disagree about when a message first became readable.

## What a replacement experiment measures

Run the device with its whole history. Repeat on a randomly retained half and average the infinitesimal action. In §§2–14 a discrepancy that decays faster than the reciprocal of the history length bounds the angular speed of a joint record. At the reciprocal scale, shortcuts become possible.

Theorem 3 adds an accounting rule. With a maximally mixed exposed half of each pair and a two-state pilot, require a nonnegative incremental price for each replacement on every product preparation. With baseline $E>0$, pilot bias $d$, letter bias $b$ and coupling matrix $C$, the price for Bloch vectors $s,x$ is

$$
W(s,x)=E+d\cdot s+b\cdot x+s^\top Cx.
$$

Nonnegativity of the total generator alone leaves this test unsettled. Under the incremental test the fluctuation statistic satisfies

$$
\chi=\|b\|^2+\|C\|_{\rm F}^2\le 3E^2-\|d\|^2\le 3E^2.
$$

At the ceiling both biases vanish and all three singular values of $C$ equal $E$. This gives equal principal speeds while leaving the sign of the orientation free.

## What the detector must rule out

To exclude an early message, §§16–19B compare the **entire receiver state** under different inputs. Assume the paper’s positive gap, variation and input conditions. With sublinear initial energy, vanishing word error and coupling from the ready state of size $o(\sqrt N)$, early distinguishability vanishes. The phase detector reaches the square-root coupling scale. A bound on [passive arrivals](../history-receiver/README.md) alone would miss this route.

[Channel tests](channel.py) exercise passage and repeated controls. [Work](work.py) checks the bounds for the phase detector. [Calibration](calibration.py) tests the initial level factor and spin bounds. Sections 20–31B introduce stronger calibration and strain assumptions.

Two related costs enter later papers. [Building the listener](../listener/README.md) takes time. [Operating the archive](../record-weight/README.md) requires a charge even when the energy is later returned.
