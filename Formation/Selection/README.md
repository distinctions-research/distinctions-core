# The vacancy moves even when a surface cannot open

Three consequences of the estimates in [While the Surface Forms](../README.md). The first tightens the radius in the paper. The second gives a lower bound on motion in the very preparation that blocks formation. The third separates phase coherence from the work energy responsible for the obstruction.

The permanent contacts at $B_i$ lead to $W_i,W_{i+1}$. For $D=N-1$, write $k=sD+r$, $0\le r<D$. Each extra contact at $B_i$, $1\le i<N$, has offset $s+[i+r\ge N]$ modulo $N$. The generator and endpoint record operation are those of [the dense construction](../Dense.md). Time $t$ here is physical. In that construction $\kappa t=N^{26/25}$, $h/\kappa=N^{-24/25}$ and $ht=N^{2/25}$.

## 1. The obstruction is already visible two contacts away

A duplicate is a mobile bond with the same endpoints as a permanent bond. If a table contains even one duplicate, one of $s,s+1$ must equal zero or one modulo $N$. Choose the representative of $s$ in $\{-1,0,1\}$. Every black-to-white offset in **this one table** lies in a single three-integer interval, either $[-1,1]$ or $[0,2]$ modulo $N$.

Two hops in either direction subtract two offsets in that interval. From either color the closed two-hop neighborhood contains at most five distinct vertices of the starting color, including the root. A honeycomb neighborhood needs seven, since each of the three opposite-color neighbors leads to two further distinct sites. This is a local obstruction even when the duplicate is far from the test site.

Let $P_0$ project onto tables with no duplicates. The [energy proof](../barrier.md) bounds the weight of $P_0$ for the specified high-energy family, independently of which chart is sought. The same bound therefore applies at radius two. For all sufficiently large $N$ and a constant $\alpha>0$,

$$
 \sup_t\Pr_t\{\text{some radius-two honeycomb ball exists}\}\le e^{-\alpha N}.
$$

The probability of finding the signed orbit coordinate outside $[-D,2D)$ obeys the same bound. Either statement is about a measurement at a chosen date. It allows motion inside the interval. It gives a sufficient obstruction for the prepared energy band, with no assertion that every state below it forms a surface.

**Repeated yes/no tests.** Let $P$ be the projector for the patch event and $\psi_j$ the freely evolved state at predetermined date $j$, purified for this estimate if necessary. If $\phi_j$ is the unnormalized branch with all answers negative so far, then

$$
 \|\phi_j-\psi_j\|\le\|\phi_{j-1}-\psi_{j-1}\|+\|P\psi_j\|.
$$

Indeed apply the next free evolution to both and then apply $I-P$ only to the first. With $m$ binary projective tests that preserve coherence inside the negative subspace, the probability of ever obtaining yes is at most $2m e^{-\alpha N/2}$, by the reverse triangle inequality and $1-\|\phi_m\|^2\le 2(1-\|\phi_m\|)$. The probability vanishes for $\log m=o(N)$. Resolving the full table between tests need not preserve that coherence.

## 2. How far does the vacancy move?

In the undressed frame let the on-table work blocks in physical units be $W_k$. The table projection commutes with the dressing. Start at $k=0$ with any matter and record state, $N\ge 3$. A backward hop moves claimant 1 to white 0. The two work blocks differ by one removed and one added contact, so $\|W_{-1}-W_0\|\le 2h$, independently of the extensive total work.

Put $x=\kappa t$ at $t>0$. In the interaction picture of the on-table work the first-order block from 0 to $-1$ is

$$
 -i\kappa\int_0^t e^{iuW_{-1}} e^{-iuW_0}\,du .
$$

It differs from $-ixI$ by at most $\kappa h t^2$, by integrating the derivative of the integrand. Higher orders together cost at most $\sum_{j\ge2}(2x)^j/j!$ because the instantaneous hopping norm is at most $2\kappa$. For $t_*=[10\max(h,\kappa)]^{-1}$ this tail is at most $2x^2/(1-2x)\le x/4$ and $ht_*\le1/10$. Thus every normalized input at zero gives

$$
 \Pr_{t_*}\{k=-1\}\ge (\kappa t_*/2)^2 .
$$

In particular this is at least $1/400$ when $h\le\kappa$. At $-1$, black 1 has the three distinct neighbors white 0, 1 and 2. Its induced radius-one ball is a three-armed star. Thus local branching occurs with nonvanishing probability even in the obstructed preparation, whereas extending such a star to the next honeycomb shell is exponentially suppressed. The radius-one statement concerns induced adjacency, without extra marks on the outer vertices.

## 3. An equal superposition can form a surface

Fix the physical table at zero and all register bits in a common computational word. In the half-filled sector of dimension $d=\binom{2N}{N}$ prepare the **physical matter** in

$$
 |\psi\rangle=d^{-1/2}\sum_{|x|=N}e^{i\theta_x}|x\rangle
$$

with arbitrary phases. Its occupation probabilities are uniform. Among pure states in this sector it maximizes the entropy of those probabilities, a measure of coherence in this basis.

What information survives in the registers when we undo the dressing for the calculation? Two words with the same permanent disagreement records must have the same differences across each edge of the connected ring. Their bitwise difference is constant. Conversely global complementation preserves every edge comparison, including the mobile ones.

After tracing out the registers the reduced matter density splits into blocks of size at most two, with entries of magnitude at most $1/d$. Its operator norm is at most $2/d$. Relative to normalized trace on the sector and all $L=N(N-1)$ tables, the launched density thus costs at most $2L$. The Hölder estimate in [Dense.md](../Dense.md) pays $(2L)^{1/p}$ in place of $L^{1/p}$. The free comparison still depends only on the initial table. Every other step of the unobserved formation theorem is unchanged. In the [running audit](../During.md), the occupation reading at zero gives the usual uniform sector exactly.

The pure state can therefore form growing charts without an initial measurement. The work energy of the obstructed preparation depends on correlations within cells and on polarized records. The amount of coherence in the matter alone cannot determine the outcome.

## Verification

[SelectedContacts.lean](SelectedContacts.lean) proves the finite offset, two-hop, counting and record statements for the matching formula. The comparison in the check script identifies that formula with the one used by the cumulative project. The spectral estimates, short-time bound, and limiting transport argument are written proofs.

From the repository root run

~~~sh
python3 -B Formation/Selection/check.py
python3 -B Formation/Selection/check.py --lean
python3 -B Formation/Selection/check.py --matrix
~~~

The first command uses the standard library. The second requires Lean 4.19.0 and the repository's Renewal sources. The third adds small numerical checks with NumPy and SciPy. The proofs do not rely on extrapolation from the small tables.
