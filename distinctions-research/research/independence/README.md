# What Two Observers Owe

[Read the paper](../../Systems/What_Two_Observers_Owe.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

Let two people control one sign each. The machine’s energy is $g$ times the product of the signs. Start at $++$ and take turns flipping one sign.

| After a flip by | Signs | Energy | A’s cumulative change | B’s cumulative change |
|---|---|---:|---:|---:|
| A | $-+$ | $-g$ | $-2g$ | $0$ |
| B | $--$ | $g$ | $-2g$ | $2g$ |
| A | $+-$ | $-g$ | $-4g$ | $2g$ |
| B | $++$ | $g$ | $-4g$ | $4g$ |

The machine is back where it started. Repeat the cycle and the two accounts drift further apart. Reverse the order and the transfer runs the other way.

## A test for communication

The paper replaces the chosen sequence of flips with random local controls. Sections 2–4 use a finite-dimensional Hamiltonian $H$ and two compact groups of controls that commute with each other. Each observer acts at independent Poisson times of positive rate, drawing a control from the uniform Haar distribution. Write $W_A(T)$ for A’s energy changes summed in the common initial frame. The normalized Hilbert–Schmidt norm gives a fluctuation rate

$$
D_A=\lim_{T\to\infty}\frac{\mathbb E\|W_A(T)\|_{\mathrm{HS}}^2}{T}.
$$

Under these assumptions Theorem 2 makes the following three statements equivalent.

1. $D_A=0$.
2. $H=K+J$ with $[K,J]=0$. Here $K$ commutes with all of B’s observables and $J$ with all of A’s.
3. No choice of preparation, time or allowed encoding lets A signal to B.

Subtracting a bounded endpoint correction leaves a sum of squared increments. If its rate vanishes, each term vanishes, yielding the commuting split. The result concerns potential communication even when the actual program never uses the channel. The rate has units of energy squared per time. It measures fluctuations in the account, with no interpretation as dissipated heat.

## Why the width bound improves by a factor of three

In the layered model of §§13–18, let $c_j$ be the least spectral width of bond $j$ after subtracting terms acting on each side separately. Theorem 8 in §27 replaces the earlier factor six by two. Across $k$ intervening bonds, the signal difference $\Delta(t)$ obeys

$$
\sum_{j<k}c_j\le 2\,\mathrm{diam}(H),\qquad
\Delta(t)\le\frac{t^k}{k!}\prod_{j<k}c_j.
$$

Optimize over pairs of states with matching single-layer marginals. The even bonds can all attain their widths together while the odd bonds see identical states. Reverse the parity and add. The factor two in the **width sum** is sharp.

## Reconstructing the generator

With signed phase controls, localized launches and exact integrated energy readings, §§29–33 recover a finite scalar-site Hamiltonian from two generic positive flight times with irrational ratio. Site phases and one additive energy constant per connected component remain free. The [inverse guide](../inverse-measurements.md) explains why noisy time samples also require spectral control.

[Accounts](accounts.py) compares two linear solves. [Interference](interference.py) changes the flux in a ring while preserving every hopping magnitude, eliminating the signal on the opposite site. [Two times](two_times.py) reconstructs the two propagators in a common gauge.
