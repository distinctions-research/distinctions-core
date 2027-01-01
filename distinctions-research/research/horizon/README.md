# The Cost of Listening Across a Horizon

[Read the paper](../../Systems/The_Cost_of_Listening_Across_a_Horizon.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

An expanding model gives a receiver a limited amount of conformal time. A blank register has to begin responding to the sender before that time runs out. In this calculation a comparison interaction between the two histories is **already installed**. The experiment asks what the energy and metric assumptions alone allow. It offers no construction of a signal across a horizon from strictly local relativistic interactions.

## Two clocks to compare

For a receiver of size $N$, let $m$ be the first order at which the centered contact can act on the freely evolving blank. The lower orders must vanish under the allowed time ordering. With size-independent budgets, the contact assumptions of §§30–31 and the projected estimate in §41, the difference in yes probabilities is bounded at small times by

$$
\Delta(t)\le C_m N t^{2m+2}.
$$

Sections 42–43 construct examples attaining the exponent. To see the effect of a deadline, substitute $t=N^{-1/4}$.

| First active order | Earliest scale for a fixed gap | Consequence at the deadline |
|---|---|---|
| $m=0$ | $N^{-1/2}$ | A signal can arrive earlier. |
| $m=1$ | $N^{-1/4}$ | The constants decide. |
| $m=2$ | $N^{-1/6}$ | The gap is at most $C_2/\sqrt N$. |

For the expanding family in §5 the remaining time is at most of order $E^{-1/4}$ for load $E$. Substitute that lifetime into the gap bound. A fixed gap requires $E=O(N^{2/(m+1)})$. If the load grows proportionally to $N$, a contact beginning at order two or later misses the deadline.

[Weak contacts](weak.py) checks orders zero through five at high precision. [World evolution](world.py) evaluates the specified expansion history. [Work](work.py) compares differential charges when preparations have equal total energy. For the two premises behind the table, see [preparing a blank](../listener/README.md) and [charging a live register](../record-weight/README.md).
