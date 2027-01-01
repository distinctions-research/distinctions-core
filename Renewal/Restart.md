# The price of restarting a two-layer dial

*A Ruler Made of Mistakes*, CMXCII–CMXCIV. Each layer has a difference vector $(x,y)$ modulo eight with coordinates of equal parity. A call turns one vector by a quarter turn. In a ready state the first call sets a relative trit edit. Either layer can take the next call and deliver that same edit. The intervening state is **pending**. Both kinds of state are active. A silent pair makes no edit.

[RestartDial.lean](RestartDial.lean) proves the two-call identity for integer lifts. The finite check covers all $32^2$ residue pairs. Exactly 128 are ready, 128 pending and 768 silent. The two vectors must both be odd for activity. Their labels $(x-y)\bmod 4$ disagree precisely on the pending part of this active set.

## Which silent pairs can a revision restart?

A revision permutes states and preserves the pending set. Give each state 48 neighbors by taking an elementary root step in either layer. A broken edge joins two neighbors that cease to be neighbors under revision. Let $B_i$ count broken unordered edges with $i$ pending ends and $R_j$ count revived silent pairs with $j$ odd vectors before revision.

[RestartPrice.lean](RestartPrice.lean) proves a stronger bound than the aggregate price in the text.

$$
8R_0+R_1 \le B_1+B_2,\qquad
B_2=0\ \Longrightarrow\ 8R_0+4R_1\le B_1.
$$

In particular, preserving all ambiguity edges rules out revival. Here is why the coefficient eight survives even when pending edges can break. Count the edges from a nonpending center to pending neighbors as spokes. At a revived one-odd center eight spokes lead to neighbors joined by eight edges. In the image no such links remain. Each lost spoke accounts for at most two links. Each broken pending edge can appear at most eight times across centers. If $L$ counts spokes lost at revived one-odd centers, then $8R_1\le 2L+8B_2$.

Each of those centers gains as many spokes as it loses. Each revived even-even center gains eight. Total gains equal total losses under a permutation, so $8R_0+L\le B_1$. Combining these two inequalities gives both prices. Optimality of the prices remains open.

Lean proves the counting argument for a finite graph satisfying the explicit hypotheses in `Local`. [restart_check.py](restart_check.py) verifies the local counts by enumerating all difference pairs and keeping distinct root steps separate. It compares actual steps in four coordinates, since different roots can give the same difference change. All local displacements tested have coordinates strictly smaller than eight in absolute value, so a nonzero discrepancy cannot disappear under the period lattice.

## How many offers suffice?

[RestartRoute.lean](RestartRoute.lean) proves the exact shortest distance to activity using the twelve signed offers. It suffices to track two parity bits and whether the labels agree.

| Starting pair | Minimum offers |
| --- | ---: |
| Both odd | 0 |
| One odd | 1 |
| Both even, labels equal | 2 |
| Both even, labels unequal | 3 |

The pair $(0,0),(2,0)$ attains the worst case. The script also checks each offer's cost. An even-only offer revives nobody and breaks $1/4$ of edges. A conditional root offer revives $1/8$ of all pairs and breaks $5/12$ of edges. Those fractions use uniform counting. Neither the distance nor the fractions specify a waiting time under random traffic. The packet implementation and trajectory data in CMXCV remain separate from these proofs.
