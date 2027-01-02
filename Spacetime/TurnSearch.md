# Can the turn rules repair a graph or build one?

An edge search recovered the **exact original bonds in 16 of 16 damaged tori**. Starting from random six-regular graphs, it found **zero solutions in 16 attempts** with the same budget. The search uses only the graph and the two D28 rules. The original bonds are kept separately for comparison.

These are finite experiments. An external optimizer supplies degree six, connectivity, proposals, a temperature schedule and a global score. The runs test recovery near a known solution and give no evidence of spontaneous formation from the random starts. Failure under this search leaves other dynamics open.

## Small graphs

Each row averages eight runs. A ball counts all vertices within the stated graph distance, including the center. The small graphs use all centers. The two torus references have radius-three ball sizes 57 and 63 respectively, including the effect of wrapping.

| Sites | Start | Energy before → best | Failed A3 rows at best | Failed Delivered pairs at best | Radius-three ball before → best |
|---:|---|---:|---:|---:|---:|
| 125 | Random | 2762.50 → 1219.25 | 685.50 of 750 | 38.38 | 100.55 → 84.27 |
| 125 | Four changed bonds | 279.00 → 0 | 0 | 0 | 59.50 → 57 |
| 343 | Random | 7683.25 → 3691.75 | 1931.25 of 2058 | 28.5 | 147.63 → 104.30 |
| 343 | Ten changed bonds | 433.63 → 0 | 0 | 0 | 66.16 → 63 |

On 343 random sites the mean number of failed Delivered pairs rose from 12.5 to 28.5 even as the energy fell. Increasing the number of square turns can expose new bypass conflicts. The random runs still had much larger balls than the corresponding tori. These sizes give too little room to infer a growth exponent.

## Distance sensitivity

A separate test starts with the periodic $40^3$ grid. A switch replaces **two** of 192,000 undirected bonds. No endpoint is used twice. The switch count and bond count give different percentages.

| Switches | Bonds replaced | Mean distance | Mean ball at radius 3 | Mean ball at radius 16 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 30 exactly | 63 | 6,017 |
| 96 | 192 (0.1%) | 20.774 ± 0.046 | 63.37 | 10,731 |
| 192 | 384 (0.2%) | 18.629 ± 0.027 | 63.75 | 16,148 |

For each dose, eight independently seeded graphs each use 128 distinct uniform source vertices and all 64,000 destinations. The ± values give the sample standard deviation of the eight graph means divided by $\sqrt{8}$. This includes source sampling variability. On the clean torus one source is exact by translation symmetry. At 0.1% the small ball changed by less than one vertex on average while mean distance fell by about 31%. The large runs measure distances only.

## What the optimizer sees

Write $q(x,z)$ for the number of common neighbors. Each ordered edge $(b,x)$ supplies an A3 row. Among the other five neighbors $z$ of $b$, let $k$ count those with $q(x,z)=2$. The row costs

$$
\max(0,4-k)+2\sum_z\max(0,q(x,z)-2).
$$

On a six-regular simple graph this vanishes exactly when the signed A3 margin is positive. A multiplicity of three or more always fails. Otherwise four or five doubles pass.

For each unordered pair $x,z$ with exactly two common neighbors, count ordered bypass pairs $(c,d)$ from their respective exclusive neighbor sets with at least one common witness. The witness must already differ from $x,z$ by exclusivity. Multiple witnesses for one pair count once. If $q>2$, count only the $q-2$ required diagonal replies. Charge twice the excess of the count over two, using zero below capacity. This is the exact feasibility test for [Delivered](Spacetime/D28Turns.lean). The weights grade violations for search. The code independently checks both failure counts at every reported small graph using the original coefficients and witness conditions.

Random starts use three edge-disjoint random Hamilton cycles followed by $20N$ valid switches. This produces connected graphs without a uniformity claim. Damaged starts use disjoint switches as in the large test. Every accepted state remains simple, connected and six-regular. The search attempts up to 48,000 valid switches per graph, stopping at zero. Half the proposals before validity filtering target a most deficient A3 row when one exists. One quarter use a three-step walk to find a second endpoint. With current energy $E$ at iteration $i$ starting from zero, uphill moves have probability $\exp(-\Delta E/T)$ for $T=\min(6,E/N)(1-i/48000)^2$. This heuristic reports the lowest energy encountered. The temperature depends on the residual, so a lightly damaged torus starts cooler.

## Reproduce

From the directory containing this note, run the [C++17 program](turns_search.cpp) and compare the [recorded rows](turns_search.csv). The run used GCC 14.2 on Linux with assertions enabled. A zero budget runs only the distance test.

~~~sh
g++ -O3 -std=c++17 turns_search.cpp -o /tmp/d28_search
/tmp/d28_search > /tmp/d28_search.csv
cmp turns_search.csv /tmp/d28_search.csv
~~~
