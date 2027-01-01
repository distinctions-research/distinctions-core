# How many spare seats buy a change of destination?

*Room for Each Other*, Recursion LXIII, Part I and the period argument in the addendum.

Suppose a job can end at either of two receivers. Even though it uses only one seat, each receiver must have room for it when all the other jobs make their choices. This observation prices a change of destination and puts a limit on the shapes that can serve every request.

## Independent choices at one receipt time

Write $A_i$ for the set of distinct destinations of job $i$ and $c_v$ for the capacity of receiver $v$. No waiting, bypass or redistribution is available at this cut. [RoomCut](RoomCut.lean) proves that every profile fits exactly when

$$
\#\{i:v\in A_i\}\le c_v\quad\text{for every }v.
$$

For each receiver separately, send every eligible job there. A different profile may maximize the load elsewhere. Summing these inequalities gives

$$
\sum_i(|A_i|-1)\le B,\qquad B=\sum_v c_v-J,
$$

where $J$ is the job count. At saturation every job has a unique recipient. Any number of histories may still reach it. The proof of `dimension_test` translates the inequalities between powers of $q\ge2$ to seat counts. The physical argument that an exact delivery channel must obey those dimension inequalities is an input.

## How far must the routes go?

[RoomShape](RoomShape.lean) assumes the connected cubic face count $F=N/2+\chi$, $\chi\le2$, with one job per dart. Each job has forward and reverse routes of lengths $a,b$ around a face of length $m$. A shared destination requires $a+b\ge m$. This last condition uses individual receiving slots and can fail for pooled body addresses.

If both legs are at most $H$, every dart on a face longer than $2H$ spends at least one spare seat. Write $D$ for the number of darts outside hexagons. Summing over faces gives two bounds that allow spare seats.

| Range | Consequence |
| --- | --- |
| $H=2$ | $N\le8+B$ |
| $H=3$ | $D\le60+6B$ |

At full load the mean $W=\sum_i(a_i+b_i)/(6N)$ satisfies $W\ge3-10/N$. Equality forces $\chi=2$, exactly twelve pentagons and otherwise hexagons. The construction attaining this bound is outside the proof.

The stability estimate improves on the draft by keeping the linear term in the pointwise inequality

$$
m\,\mathbf{1}_{m\ne6}\le 6(m-6)^2+(m-6).
$$

Equality holds at 5, 6 and 7. Euler counting gives $\sum(m-6)=-6\chi$. Since $\sum m^2\le 6NW$, the checked integer inequality yields, for $N>0$,

$$
W\le3+\delta\quad\Longrightarrow\quad
\frac{D}{3N}\le12\delta+\frac{70\chi}{N}\le12\delta+\frac{140}{N}.
$$

## How many removed bonds can change a rectangular period?

[RoomPeriods](RoomPeriods.lean) treats the translation action on one sublattice of an $a\times b$ rectangular quotient. A removed bond can spoil at most one horizontal circuit and one vertical circuit. In honeycomb coordinates each unit translation uses its own link type followed by a return on the common type. Each link of that common type appears once in each family of circuits.

For $k<\min(a,b)$ removed bonds, an intact row and an intact column meet at a site $z$. Follow the new translations $X,Y$ in the aligned frame. Then

$$
X^uY^v z=z\iff X^u z=Y^{-v}z\iff a\mid u\ \text{and}\ b\mid v.
$$

The two intact circuits meet only at $z$, which rules out any extra period. The same orbit agrees with the old placement wherever either circuit is intact. Disagreement is confined to the product of the spoiled rows and columns, at most $k^2$ coordinate pairs. A one-column shift after a vertical circuit therefore costs at least the shorter side when $a>1$.

The checked model assumes a commuting translation action and agreement of its unit steps on untouched lines in a common frame. It does not derive that frame from arbitrary port pairings, construct a seam move, or cover oblique period lattices. The equilibrium selection and lifetime estimates in the draft remain separate.
