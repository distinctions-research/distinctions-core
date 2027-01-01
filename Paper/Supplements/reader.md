# How large must the receiver be?

Recursion LXV · Postscript for Common World MXXXII–MXL and System Theory · 31 December 2026

Does the ballistic distinction live on a tagged piece of matter? In the paired model there is a setting in which even a population of small observers that intercepts the *whole* disturbance cannot recover it by exchanging all its classical answers. A single joint test can. Here is the precise separation and an exact finite answer.

## 1. Scope

Use pp. 48–55 of *While the Road Is Changing*. Write one of the two local signs at o with equal priors. All other sites are at normalized trace and independent of the sign. This is an additional experiment. Page 55 instead starts the other sites entirely straight, and includes two ring inspections. Here propagation is undisturbed. Observation takes place at one final date. The receiver may use a deterministic exterior E as on p. 22, or even the entire population. It knows the coarse geometry, input location, elapsed time and interaction. No labels identify a later carrier of the old sign.

Let the two real launch columns be u and v. Their components give linear Majorana operators X(u) and Y(v). The half-difference of the two full probability densities relative to normalized trace is

$$
 L=-iX(u)Y(v).
$$

Indeed, before evolution the two densities are $1\pm Z_o$. Evolving the preparation gives the two columns in the formula. With the receiver restricted to E, trace projection onto its algebra removes every term with even one Majorana outside E. Since the two species are orthogonal, even a pair at the same outside site has vanishing trace. Thus the half-difference is $-i X(u_E)Y(v_E)$. For this tracial experiment,

$$
 D_{\mathrm{joint}}=\lVert u_E\rVert\lVert v_E\rVert.
$$

Here D is half trace distance, so optimum equal-prior success is $(1+D)/2$.

## 2. An exact partition law

Partition E in advance into disjoint, arbitrary sets $E_j$. A block can perform all even fermionic tests in its own set. Blocks may adapt to all classical results of other blocks, with independent local ancillas that do not supply parity coherence. There is no fermionic exchange or shared quantum reference between blocks. More generally permit every POVM commuting with the parity of *each* block. This larger class gives a convenient upper bound, and the optimum below is already attainable using local even tests and classical processing.

Define $p_j=\sum_{i\in E_j}u_i^2,\ q_j=\sum_{i\in E_j}v_i^2$. Then exactly

$$
 \boxed{D_{\mathrm{blocks}}=\mathbb E_{\epsilon}\left|\sum_j\epsilon_j\sqrt{p_jq_j}\right|},
 \qquad D_{\mathrm{blocks}}^2\leq\sum_j p_j q_j.
$$

The auxiliary signs are independent and fair. They describe normalized trace, not an external source supplied to the apparatus.

**Proof.** Average conjugation by every block parity. This does not change the statistics of any permitted effect. Cross-block terms disappear because they are odd in two blocks. The remaining half-difference is a sum of terms $\sqrt{p_jq_j} B_j$, omitting zero coefficients, where

$$
 B_j=-iX(u_{E_j}/\sqrt{p_j})Y(v_{E_j}/\sqrt{q_j}).
$$

These are commuting even Hermitian involutions. Each has zero trace and every nonempty product has zero trace because the factors live on disjoint blocks. Their joint eigenvalues under normalized trace are independent fair signs. The trace norm gives the formula, and Cauchy gives the upper bound. Measuring each B locally and taking the sign of the resulting weighted sum realizes the optimum, even in the smaller operational class. Ties may be broken arbitrarily. □

## 3. The required size of a receiver

Since $\sum_j q_j\leq 1$, the bound is at most $\max_j p_j$ after squaring. The thin-set lemma on pp. 12–13 gives the following statement uniformly over all partitions, including ones with nonlocal blocks chosen to match the wave.

* If each block has $o(t^2)$ junctions, then $D_{\mathrm{blocks}}\to0$, even if their union covers everything.
* If a fixed positive advantage is required along an entire growing sequence, some block must have $\Omega(t^2)$ sites. Otherwise take a subsequence with largest size divided by $t^2$ tending to zero. This proves necessity.
* For unequal positive amplitudes, an $O(t^2)$ block suffices at every speed strictly below the signal front. Intersect the comparison-norm exterior with a sufficiently large ball of radius Ct. Both projected columns keep positive mass by the band support argument. A single even joint measurement then has positive advantage.

The two inequalities together give the sharp area order in this experiment. The same proof works at any one fixed velocity below the exterior threshold, including an unrestricted receiver. For singletons $B_j$ is the current route sign up to convention. The bound therefore covers a complete classical photograph with arbitrary processing. This does not apply to a mobile receiver sampling earlier times, overlapping quantum gates between regions, a pre-shared carrier of relative parity, or a choice of which blocks can cohere made by inspecting the unknown state first. No lower bound on total circuit depth is claimed.

**Ring extension.** With the same tracial preparation and two ring inspections, ignore the readings. For each sign pulse history the preceding estimate applies to the corresponding two columns. Those columns differ from the uninspected ones by $o(1)$ in norm when both strengths are nonzero, uniformly in the pulses. The same small-block upper bound follows by convexity. The original joint test still works by p. 54. Revealing the actual quantum measurement outcomes is a different resource.

## 4. Finite check

Use the same 512 by 512 cell sheet, $J=7/8,\ h=1/8$, flight time 128 and coarse cutoff 128 as p. 55, here with the tracial background and no ring measurements. For square cell tiles group both sublattices inside each tile and discard every site outside the allowed receiver.

|Allowed coherence|Equal-prior success|
|---|---:|
|One joint exterior measurement|90.99065% approximately|
|Each junction separately|at most 50.119%|
|Tiles of at most 8 junctions in the tested partition|at most 50.319%|
|Tiles of at most 128 in the tested partition|at most 51.285%|
|Tiles of at most 2,048 in the tested partition|at most 55.221%|
|Tiles of at most 32,768 in the tested partition|at most 70.914%|

These rounded bounds use numerical Fourier calculations with ordinary floating point. The finite tile bounds depend on the specified tilings. The asymptotic statement permits every fixed partition at each date. The independent small test constructs the full 64-dimensional matrices, deletes transitions that change any block's parity in the occupation basis, diagonalizes and compares with the sign formula for all 203 set partitions at three couplings. See reader.py.

## 5. Connections to the companion papers

The comparison in *When Different Worlds Work Together*, pp. 35–43, is about the ordered transport of a conserved file. The paired junctions permit birth and disappearance in pairs. There is no canonical order matching of their failures. Neither a spatially constant file current nor the displacement of a tagged observer can be inferred from our speed. In the present experiment, a symmetry check is available. A uniform initial product has the same expectation for all equivalent sites. Each edge exchange current is odd under the edge-reflecting symmetry with the compensating phase rotation of p. 49, hence has zero mean. This is only a mean statement. It does not eliminate a random spatially uniform component in an ordered transport law.

*The Obligations That Survive Us* begins with the possibility of surviving comparison when neither individual answer remains available. In the present case, a tracial population can keep an input globally while every small party loses it. What is forced at readout is a resource for joint access. Nothing here constructs an observer capable of bringing those modes together before a deadline. That is a separate physical cost. A useful next experiment would allow the same Hamiltonian to collect these responses at a local destination, with no chart or reverse-time schedule handed to the receiver.

