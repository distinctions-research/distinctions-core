# How a vacancy records the winding of a matching

*How One Vacancy Builds a Surface*, Recursion LXVI, pages 7–12.

Take an alternating ring of $n\geq3$ cells. Each sender $B_i$ retains the two permanent ports to $W_i$ and $W_{i+1}$. Initially each sender except $B_0$ also has a mobile claim on its local receiver. One legal step transfers the claim immediately before or after the vacancy into the vacancy. The claimant keeps its identity. This is the complete allowed set of edits to the matching.

## The physical component is a cycle of length $n(n-1)$

Write $k=(n-1)s+r$ with $0\leq r<n-1$. The variable $k$ is signed displacement along the cycle. It need not be stored at a junction. On the physical table $f$ use slot zero for the empty receiver.

$$
f(0)=s-r\pmod n,\qquad
f(i)=i+s+\mathbf 1_{i\geq n-r}\pmod n
\quad(1\leq i<n).
$$

[VacancyBoard](VacancyBoard.lean) proves that these slots cover the receivers exactly once. The proof lifts them into the interval $[1,n]$ with the vacancy at height $n-r$. [VacancyOrbit](VacancyOrbit.lean) proves both directions of the step law. Going forward, precisely the claim $n-r-1$ moves to the old vacancy. Its old receiver becomes vacant. At a carry the new suffix is empty. From the starting table, every reached state has this form and every state of this form can be reached. Two coordinates give the same table exactly when they agree modulo $n(n-1)$.

There is a shorter decoder than counting the suffix. Slot one never lies in it. Its position reveals $s\bmod n$, then the vacancy reveals $r$. Taking least nonnegative residues,

$$
k\bmod n(n-1)=(n-1)\big((f(1)-1)\bmod n\big)
+\big((f(1)-1-f(0))\bmod n\big).
$$

This is `decode_exact`. The inverse on reachable tables is `encode_decode`. The read requires access to two positions in one ring convention. The step rule uses neither this decoder nor an outside count. A backtrack can consume time while restoring the displacement.

### A test for complete turnover

The formulas also give a short test at two observations with the same empty receiver. Suppose the suffix lengths differ, say $r<q$, and the base shifts are $s,t$. Then $t-s\equiv q-r\pmod n$. Every mobile claim advances by $q-r$ or $q-r+1$ places modulo $n$. Both lie between one and $n-1$. If the suffix lengths agree instead, both tables coincide. Thus a returned vacancy and **one** changed mobile partner certify that all mobile partners changed. The vacancy alone admits an immediate out-and-back. This deduction from the formulas requires identifying a continuing partner. A local mechanism retaining and comparing that information is a further requirement.

## A finite patch with the exact three ports in both directions

Let $b=s$ before the suffix and $b=s+1$ inside it. Around a chosen cell $i$ use the same map on each color,

$$
(u,v)\longmapsto i+u+bv\pmod n.
$$

[VacancySheet](VacancySheet.lean) uses a square of chart coordinates of half-width $R$ and a one-step margin. Require $|s|\geq2R+4$, let $D=(R+1)(|s|+2)$, and choose $i$ more than $D$ from $0,n,n-r$ on the interval. These are sufficient conditions for the stated local test.

The entire enlarged square projects into the interval without crossing either seam. Distinct points have distinct images since $|b|>2(R+1)$, so any nonzero vertical difference would exceed the possible horizontal correction. For every point in the inner square, `Chart.outbound` gives precisely the three receiver increments $(0,0),(1,0),(0,1)$. The converse `Chart.inbound` checks every possible sender at a receiver, ruling out additional edges from elsewhere on the ring. Every walk of length at most $R$ from the center uses only this square, by the unit coordinate increments.

These files prove finite statements about actual links in a fixed order sector. The dynamics must give each reassigned contact the status of a direct channel. Quantum propagation probabilities, the distribution of favorable roots and the time to reach such a chart are separate problems.
