# The Observer Builds a Listener

[Read the paper](../../Systems/The_Observer_Builds_a_Listener.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

An entangled initial state can hide a large preparation cost. Here the machine begins in a product state across all elementary cells. It constructs the histories, compares them and stores a decision under a time-independent Hamiltonian. Some preparation has already taken place. The clocks are synchronized, the machine has a direction input and the comparison interaction is installed.

Sections 1–14 keep the alphabet and controller fixed as the device grows. Copying a decision into additional blank cells preserves the error estimate but uses those blanks. The pilot still retains the original sign, so the device has a record even after the ideal return.

## How long before a blank changes?

Suppose $N$ slots include $k$ designated starting slots, with $1\le k\le\sqrt N$. All others are blank. Theorem 3 assumes a positive, permutation-averaged generator of fixed interaction order, bounded microscopic terms and initial mean energy $O(k)$. Let $P$ project onto the sector where all original blanks remain unchanged. Then

$$
\|(I-P)e^{-itH_N}\Psi\|
\le C\left(\sqrt{k/N}+|t|k/\sqrt N\right).
$$

For a single starting slot, holding time fixed drives the right-hand side to zero. To change a blank with probability bounded away from zero takes at least order $\sqrt N$ time. With $k$ starting slots the scale becomes $\sqrt N/k$. A delocalized excitation, extensive drive or time-varying external control requires a new estimate.

## From a changed blank to a readable answer

The first change in a register need not yet distinguish two messages. Sections 21–25C ask how many stages of local motion must occur before the comparison acts on a freely evolving blank. When the first $m$ grades vanish in the two-laboratory model, the small-time probability gap is at most $C_mNt^{2m+2}$. The [horizon calculation](../horizon/README.md) compares that time with the available lifetime.

[Cycle](cycle.py) checks the reduced sensing dynamics. [Onset](onset.py) evaluates finite track blocks. [Higher orders](orders.py) tests the scaling. The full many-body error estimate is in the paper. [Independent energy accounts](../independence/README.md) introduce a different way to test whether early communication is possible.
