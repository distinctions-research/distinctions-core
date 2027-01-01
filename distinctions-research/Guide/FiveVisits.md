# Why one sixteenth stays ready

A sensor clicks at every visit. Has it found a permanent feature of the machine, or did the act of checking change what it saw? In one exact five-visit experiment there is no ambiguity. The sequence of five successful tests has exactly the same effect as a single projection onto the directions that were ready throughout.

[The sixteen-label example](SecondEncounter.md) · [Exact count](../distinctions-lean/Distinctions/Observer/EncounterRank.lean) · [Conditional estimate](../distinctions-lean/Distinctions/Observer/EncounterFloor.lean)

## Two turns give a distance

Work in a finite-dimensional complex inner product space. Pull the ready spaces back into the same frame, removing motions independent of the work. Write $P$ for an orthogonal projection and $U_P=I+(i-1)P$. The visit leaves the orthogonal complement alone and multiplies the ready part by $i$.

Expand two visits, taking the inner product linear in its second argument. The identity $(i-1)^2=-2i$ gives

$$
\operatorname{Im}\langle x,U_Q U_P x\rangle
=\|Px\|^2+\|Qx\|^2-2\operatorname{Re}\langle Qx,Px\rangle
=\|Qx-Px\|^2.
$$

Suppose four visits return $x$. Move the last two to the other side of the inner product. The first pair now gives the complex conjugate of the second pair. Both imaginary parts must be nonnegative. The only possibility is zero.

So each pair agrees on $x$. Two such turns reflect $x$ to $x-2Px$. The reflections have to agree as well. [All four projections therefore agree on $x$.](../distinctions-lean/Distinctions/Observer/EncounterFour.lean)

## Five turns force the geometry

Assume $U_5 U_4 U_3 U_2 U_1=iI$ on the **entire space**. For $x$ ready on visit one, the remaining four visits return $x$. By the previous argument, $P_2x$ through $P_5x$ are the same vector $y$. It belongs to all four spaces.

Cycle the first unitary to the end. This preserves the product because $iI$ commutes with everything. On $y$ the four known turns cancel. Hence the remaining turn must multiply $y$ by $i$, so $y$ belongs to the first space too.

Let $H$ project onto the intersection of all five. We just showed that $P_2x=Hx$ on the first ready space, since $x-P_2x$ is perpendicular to the intersection. Cycling the argument gives $P_kP_j=H$ for every pair of distinct visits. [This proves the assertion about the five tests.](../distinctions-lean/Distinctions/Observer/EncounterFive.lean)

On each ready space the sum of the five projections is $I+4H$. Together those spaces span everything, since a vector perpendicular to all five would stay fixed and also acquire phase $i$. Consequently

$$
\sum_j\operatorname{rank}P_j=D+4\operatorname{rank}H.
$$

When each rank is $D/4$, [the rank of $H$ is $D/16$](../distinctions-lean/Distinctions/Observer/EncounterRank.lean). A completely mixed input passes all five tests with probability $1/16$.

## Small errors require a different test

A tiny tilt may destroy an exact intersection. We can still ask for the probability $a$ of passing five successive tests in a monitored run. In a separate, unmonitored run let $e$ be the wrong-order probability on two independent identical arms.

**Conditional result.** Given the branch estimates below, [Lean proves](../distinctions-lean/Distinctions/Observer/EncounterFloor.lean)

$$
a\ge 1/16-2\sqrt e.
$$

In particular, if the monitored experiment never passes all five tests, then $e\ge 1/1024$. This is a lower bound. Whether it can be attained is open.

### The part that works for any number of visits

Track the coherent vector $x$ and the unnormalized passing vector $y$, initially equal. At one visit they become $x'=U_P x$ and $y'=U_P Py$. Set $u=(I-P)x$ and $v=(I-P)y$. The same calculation works with any common phase of modulus one in place of $i$.

$$
\|y\|^2-\|y'\|^2+2\bigl(\|x'-y'\|^2-\|x-y\|^2\bigr)
=4\|u\|^2-\|2u-v\|^2.
$$

Add the steps. The intermediate distances cancel. Dropping the nonnegative final distance and the squares on the right bounds the total lost weight by four times the sum of the coherent deficits $\|u\|^2$. [The proof](../distinctions-lean/Distinctions/Observer/EncounterLoss.lean) requires no spectral assumptions.

### What a spectral argument must supply

Vary the common phase continuously from zero angle to a quarter turn. Measure the terminal lifted angles $\ell$ in quarter turns. Round each to the nearer of one and five. Let $b$ be one for the branches rounded to five and zero otherwise. Write $q=1+4b-\ell$, $h=\mathbb E b$ and $d=\mathbb E(bq)$. Use normalized nonnegative weights. The inputs to the formal estimate are

1. **Rounding.** For the normalized trace $z$ of the final product, $\mathbb E q=4h-1/4$ and $\mathbb E q^2\le E=2(1-\operatorname{Im}z)$. The mean corresponds to $\mathbb E\ell=5/4$. The imaginary part must be at least $-5/8$.
2. **A sample at one angle.** Supply vectors whose squared norms sum to $h$, whose weight after the passing projections is at most $a$, and whose summed coherent deficits are at most $d$. The previous calculation then gives $h-a\le4d$.
3. **Readout.** The two-arm test uses $e=(1+\operatorname{Re}(z^2))/2$.

The sign of $q$ matters. Cauchy–Schwarz with coefficients $b$ and $16b-1$ gives the [two inequalities](../distinctions-lean/Distinctions/Observer/EncounterMoment.lean)

$$
d^2\le hE,\qquad (16d-4h+1/4)^2\le(224h+1)E.
$$

When $h\le1/16$, the second estimate bounds $1/4-4a$ by $4\sqrt E$. For larger $h$, the first gives $a\ge h-4\sqrt{hE}$, which suffices whenever $\sqrt E<1/16$. Larger errors make $a\ge1/16-\sqrt E$ automatic. For nonnegative imaginary part $E\le4e$. The stated negative range already forces a large order error.

The open step in Lean is to construct the branch data from the five projections. One route is to lift the eigenphases through degeneracies, prove the integrated slope identities, then select an angle where the combined deficit on the high branches is no greater than its mean. The [exact proof](#five-turns-force-the-geometry) avoids that step.
