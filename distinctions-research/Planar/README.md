# When does it pay to repeat a direction?

Put five unit vectors in the plane. Two point east and three point north. Give every pair a cost equal to the absolute value of its inner product raised to a positive power $p$. Pairs at right angles contribute zero. The two eastward vectors give one parallel pair and the northward vectors give three. The total is **four**, whatever power you choose.

Try five evenly spaced lines instead. Every distinct pair now contributes a positive number smaller than one. As $p$ increases, the sum drops. At $p=2$ the five pairs at each of the two angles give $5\cos^2(36^\circ)+5\cos^2(72^\circ)=15/4$, enough to beat four. Finding **how long the repeated arrangement stays optimal** requires checking it against *every* configuration.

[Short paper](Distinctions_Mathematics.pdf) · [Proof with derivations](Notes/planar-details.md) · [First transition paper](../Foundations/14-CampaignReadings/research/sources/first-transition.pdf)

## What the proof settles

For $N=2q+1$ vectors put $q$ on one axis and $q+1$ on the other. Write $p_N$ for the endpoint of the initial interval of positive exponents on which this arrangement minimizes the cost. The Lean files index the same threshold by $q$.

For $q\geq1$ the threshold **increases strictly** with $q$ and **tends to two**. Together these are the two clauses of Conjecture 3.3 of Ben Av and coauthors, proved in [Conjecture.lean](Lean/Conjecture.lean#L26). [Rate.lean](Lean/Rate.lean) gives the leading correction,

$$
\lim_{N\to\infty,\ N\ \mathrm{odd}} N(2-p_N)=\frac{1}{\ln 2}.
$$

The proof of strict increase compares sizes differing by two. A putative tie at the larger size forces the lines into two groups with one exceptional line. Deleting one line from each group would sometimes leave a smaller configuration that beats the known minimum. The [proof companion](Notes/planar-details.md) develops the entropy estimate that supplies those groups.

## Check the normalization

[Basic.lean](Lean/Basic.lean) sums over **ordered** pairs and includes the diagonal. If your sum over unordered distinct pairs is $J$, the code computes $N+2J$. In the five-vector example the two scores become 13 and $25/2$ at exponent two. This change preserves all minimizers.

The argument concerns real planar vectors and their first transition. It leaves room for other ties and later transitions. For the extensions, see [quantitative bounds](Notes/QuantUpper.md), [higher-order rates](Notes/higherRate.md), [cut estimates](Notes/cuts.md) and [geometric rates](Notes/geometryRates.md). [Build the planar Lean project](../Guide/Formalization.md) separately from the shared library.

[Problem ledger](../maps/PROBLEMS.md) · [Earlier arguments](../Foundations/README.md)
