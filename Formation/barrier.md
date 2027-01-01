# An active initial state can exclude every wide patch

## Result

Take the exact unprimed, registered Hamiltonian of Recursion LXVII with $J=0$, $h>0$, $\kappa>0$ fixed, an initially localized assignment $k=0$, and one binary register per physical port pair. Use a Pauli $X$ for the register involution. There is a preparation by independent mixed states of cells and independent mixed states of registers with all the following properties.

1. Initially the total particle-hole charge is $N$ on $2N$ sites. The signs of every cell and a positive density of physical registers have nonzero initial currents. The material can carry out a local comparison with an input-dependent output on $\lfloor N/256\rfloor$ separately addressed cells in parallel.
2. Uniformly over the input words and all elapsed times $t$, a single measurement of the address table satisfies

$$
 \Pr_t\{\text{a honeycomb ball of radius four exists anywhere}\}
 \le e^{-\alpha N}
$$

for all sufficiently large $N$, with $\alpha>0$ depending only on the fixed strengths.

The same conclusion holds for size-dependent rates when $\kappa/(hN)\to0$, including the full-density example in Dense.md. For inputs placed away from the initial vacancy, the positive information-density witness also holds in that extension at a fixed elapsed time in work units $ht$. The currents measured in physical time scale with $h$.

The suppression is by energy conservation. Duplicated contacts at the start support a larger extensive work energy than a table without them can accommodate. The vacancy can contribute only bounded kinetic energy. One must also show that the prepared energy is concentrated, and that a high-energy superposition cannot have appreciable weight in the low-capacity region. Those are separate steps below.

This is a counterexample to unconditional formation from active product cells. It does not rule out formation at other energies, including for a different density or a less coherent initial state. The probability statement is for a measurement at any one date. It does not treat monitoring at an unbounded sequence of dates.

## Model and input

After exchanging particles and holes on the white sites, the bare work on an oriented edge $B_i W_j$ is

$$
 t_{ij}=ih(d_{B_i}^\dagger d_{W_j}-d_{W_j}^\dagger d_{B_i}).
$$

At assignment $k$, $B_i$ has permanent edges to $W_i,W_{i+1}$. For $i\ne 0$ it also has a continuing claim to $W_{f_k(i)}$. Write $k=s_0(N-1)+r$, $0\le r<N-1$, so $f_k(i)=i+s_0+{\bf1}_{i+r\ge N}$ modulo $N$. The vacancy walk is $\kappa(S+S^\dagger)$ on the cycle of $L=N(N-1)$ tables. The registered law is the conjugate of the sum of this walk and the table-controlled work by $D$, which flips each record with unequal physical endpoint signs. $D$ commutes with all table projections. The preparation below is directly in the **physical** basis. No initial application of $D$ is required.

Let $c=39/40$, $a=1/8$. In each cell use the one-charge span ordered $(B_i,W_i)$, and put

$$
 \rho_i=\tfrac12[I+\eta_i(a\sigma_x-c\sigma_y)],\qquad
 \rho_e=\tfrac12[I+cX_e+aY_e]
$$

on the cell and on each record, respectively. All these factors are independent conditional on the word. Both are mixed since $a^2+c^2<1$. Take $\eta_i=1$ except on a set of $\lfloor N/256\rfloor$ nonzero, mutually nonadjacent cells, where either sign is admitted. For instance take $i=\lceil N/4\rceil+64j$, $0\le j<\lfloor N/256\rfloor$. There is no addressing circuitry in the dynamics. These are only positions at which to vary the input. The all-positive preparation has the same obstruction and needs no such selection.

The two physical sites within a cell are correlated and coherent. Their individual signs have zero mean. All register polarizations and phase conventions are supplied resources. Products here are across cells, not across the two sites in the same cell. The local cell density commutes with fermion parity, so expectations factor across disjoint even local algebras.

## Energy and a signal from the first instant

Write $m_i=2-{\bf1}_{i=0}$ and $e_i=(B_i,W_{i+1})$. At $k=0$, the internal hopping in cell $i$ has multiplicity $m_i$. Its two endpoint signs change together. Exactly the records on $e_{i-1}$ and $e_i$ flip. Its full matrix on this span is

$$
 -m_i h\sigma_y X_{e_{i-1}}X_{e_i}.
$$

A hop between different cells has zero initial expectation because it changes each cell's definite charge. Register flips preserve this selection rule. The vacancy term is off-diagonal on the initial table. Therefore the mean total energy is

$$
 E=h c^3\sum_i m_i\eta_i
 \ge h c^3(2N-1-4\lfloor N/256\rfloor).
$$

The limiting lower coefficient $c^3(2-4/256)$ exceeds $1.839$. This leaves a fixed margin above $1.82$.

The same matrix gives the initial derivatives of the black occupation and the cross-bond register,

$$
 \frac{d}{dt}\langle n_{B_i}\rangle_0=m_i h\eta_i a c^2,\qquad
 \frac{d}{dt}\langle Z_{e_i}\rangle_0=
 2 h a c^2(m_i\eta_i+m_{i+1}\eta_{i+1}).
$$

Indeed $i[-\sigma_y,(I+\sigma_z)/2]=\sigma_x$ and $i[X,Z]=2Y$. The other hopping terms give zero by the same cell-charge rule. These signs and records are already moving before any large winding.

For either of these norm-one observables $O$, a uniform bound on the second derivative is

$$
 K=288h^2+48\kappa h.
$$

To see it, the registered vacancy term commutes with each of these observables. It changes a continuing claim's record only. At each fixed table at most six work terms have a nonzero first commutator with $O$. For each such term, the outer work commutator can use those same six or the at most six edges meeting its endpoints. Disjoint work terms commute after conjugation by the common $D$. Thus $6\cdot12\cdot4h^2$ suffices. The remaining outer commutator costs at most $2(2\kappa)(12h)$. The norm of the controlled work commutator is a maximum over tables.

At the fixed elapsed time $t_*=ha c^2/K$, the magnitude of every black occupation change is at least $ha c^2 t_*/2$. On an input cell the difference of the two derivatives of $\langle Z_{e_i}\rangle$ is $8ha c^2$, independent of all other inputs. Taylor's inequality thus gives a difference of means at least $4ha c^2t_*$ even after averaging over independent other inputs. The two-outcome test of $Z_{e_i}$ reads an equiprobable input with success at least $1/2+ha c^2 t_*$. Deleting the tested cell's internal exchanges removes its first-order effect. Removing the register flip on the cross bond leaves that register exactly inert.

All designated records commute. For independent uniform input bits and their simultaneous readings, the mutual information is bounded below by

$$
 \lfloor N/256\rfloor\,[1-H_2(1/2-ha c^2t_*)].
$$

This follows from subadditivity of conditional entropy and the binary error bound, without assuming independent output errors. The claim concerns short-time operation with a timed test. It does not establish indefinite service or a clock-free readout.

### A size-independent operation in work units

Suppose instead that $\kappa/(hN)\to0$, and put every input in the middle half of the ring, as in the displayed placement rule. The same comparison can be made at $t_{**}=ac^2/(288h)$. For the estimate only, cut the vacancy walk at $|k|\le\lfloor N/16\rfloor$. A branch from table zero differs in norm up to this date by at most
$$
 2\sum_{j\ge\lfloor N/16\rfloor}(2\kappa t_{**})^j/j!,
$$
using the interaction picture of the table-diagonal Hamiltonian. This vanishes faster than any inverse power, since $\kappa t_{**}=o(N)$. A mixed initial state has the same trace-distance estimate by purification or convexity.

Throughout the cut interval the only changed claims are within $N/16+O(1)$ cells of zero. For a tested middle cell, the edges and record factors entering its first work commutator are fixed and supported far from every reachable edit. Thus this first commutator is the same operator on every retained table and commutes with the cut registered vacancy term. The second derivative bound becomes $288h^2$. The preceding Taylor estimate gives success at least $1/2+(ac^2)^2/288-o(1)$ on each input, with the same extensive mutual-information conclusion. This operation uses the original narrow geometry. It is the very population able to do this work whose energy excludes a wide chart.

## Missing energy capacity of the surface

Let $d(k)$ count the mobile ports that duplicate a permanent edge. Write $A_k$ for the full black-to-white incidence, with multiplicity. There are $3N-1$ ports counted as edges. Each duplication replaces two unit squares in the squared Frobenius norm by a four. Hence

$$
 \|A_k\|_F^2=3N-1+2d(k),\qquad
 \|H_{\rm work}(k)\|=h\sum_{j=1}^N\sigma_j(A_k)
 \le h\sqrt{N(3N-1+2d(k))}.
$$

Indeed the one-particle eigenvalues are $\pm h\sigma_j$ and a Fock state can occupy all positive or all negative levels. The norm is unchanged by the registers. In particular the norm at any table with $d(k)\le N/10$ is at most $h\sqrt{3.2}\,N$. One vacancy hop changes $d$ by at most one.

Put $P_j={\bf1}_{d\le j}$, $E_* = 1.82hN$, and let $Q={\bf1}_{[E_*,\infty)}(H)$ be a spectral projection of the **full** registered Hamiltonian. For $j\le N/10$,

$$
 E_*\|P_j Q\|
 \le \|P_j H Q\|
 \le (h\sqrt{3.2}\,N+2\kappa)\|P_jQ\|+
 2\kappa\|P_{j+1}Q\|.
$$

The first inequality uses the inverse on the high spectral subspace. The last term uses the single-step property and the norm of the vacancy walk. Iteration gives, for large $N$,

$$
 \|P_0 Q\|\le
 \left[\frac{2\kappa}{(1.82-\sqrt{3.2})hN-2\kappa}\right]^{\lfloor N/10\rfloor}.
 \tag{1}
$$

This small tail holds for arbitrary vectors in the high subspace, including coherent superpositions of energies. It needs no assumption of spatial localization of an eigenbasis.

## Exponential energy concentration with a moving vacancy

For the physical initial density $\rho$, the following centered moment estimate is sufficient. For even $n$ with $2\le n\le N/16$,

$$
 \operatorname{Tr}\rho(H-E)^n \le (C\sqrt{nN})^n,
 \tag{2}
$$

where $C$ depends only on the strengths. Here is a direct argument to handle the shared vacancy coordinate.

**Restrict the matrix for this one moment.** A word of length $n$ starting at $k=0$ reaches only $|k|\le n$, using signed representatives. Compress to that interval before expanding the moment, without changing its expectation. For those tables every altered claim lies at a cell within cyclic distance $n+1$ of zero and moves to a neighboring white site. All these edits, including the vacancy-controlled flips, are confined to that arc with a fixed extra margin.

**Separate the local terms.** Use one label for the compressed vacancy hopping, of norm at most $2\kappa$, and one label for each table-controlled physical port term after subtracting its own initial mean, of norm at most $2h$. Their sum is the compressed centered Hamiltonian. Group the record factors with their permanent black holders. An edge term at these tables touches only a bounded number of consecutive cells. Conjugation by $D$ flips the registers on edges with exactly one changed endpoint, so this remains true in the physical basis. All terms beyond the arc enlarged by, say, six cells are independent of $k$ and act trivially on the compressed table. The vacancy label itself is supported on the table and the enlarged arc. This assertion about even fermionic support uses the local fermion algebra, without choosing nonlocal spin strings.

Declare as special the vacancy label, the edge labels with holders in the enlarged arc and all edge labels touching their possible support. There are at most $C_0 n$ special labels. Every nonspecial occurrence is centered and independent of the table. If it touches no other occurrence in a word, its expectation factors and vanishes. For edge labels draw an adjacency when their possible cell supports intersect, allowing repeated occurrences of the same label. Each edge label has at most a fixed number $D_0$ of adjacent edge labels since all offsets here have magnitude at most one. Any edge that can touch the vacancy label is already special.

**Count surviving words.** Make every special occurrence a root. In the graph on the remaining edge occurrences, any connected component touching a special edge occurrence can be spanned by a forest directed toward such a root. Each component without a special neighbor has at least two occurrences, or the word vanishes. Give it one free root. There are at most $n/2$ free roots. To upper bound the count, first choose the type of each occurrence (special root, free root, child), in at most $3^n$ ways. Each special root has at most $C_0 n$ labels, each free root at most $3N$. Each child specifies one of at most $n$ parent positions and one of at most $D_0$ edge labels adjacent to its parent. Children need never attach to the vacancy label. A genuine forest description decodes from its roots. Counting redundant descriptions only enlarges the bound. With $r\le n/2$ free roots the label count for each type pattern is at most

$$
 (C_1 n)^{n-r}(3N)^r\le (C_2\sqrt{nN})^n .
$$

The norm bound per factor now proves (2).

Choose an even $n$ within a constant of $\epsilon N$, with $\epsilon>0$ small enough that $C\sqrt{\epsilon}N/(E-E_*)<1/2$ for all large $N$. This is possible uniformly over all allowed input words. The spectral moment inequality gives

$$
 \operatorname{Tr}\rho(1-Q)\le \frac{(C\sqrt{nN})^n}{(E-E_*)^n}\le e^{-\alpha_0 N}.
 \tag{3}
$$

No large-region product hypothesis at later times enters the proof.

**Keeping track of the strengths.** The estimate can be made uniform in the ratio. For each special root sum the norms over its admissible labels, costing at most $2\kappa+C_3nh$, because only the single vacancy label has norm depending on $\kappa$. Free roots cost at most $6Nh$ each. A child costs at most $2D_0nh$. If there are $r$ free roots, at least $r$ children exist in the components that have no special roots. Group each free root with one such child, at cost $C_4 nNh^2$ per pair. The other occurrences each cost at most $2\kappa+C_5nh$. Consequently the uniform version of (2) is
$$
 \operatorname{Tr}\rho(H-E)^n\le [C_6(\kappa+h\sqrt{nN})]^n ,
$$
with an absolute constant $C_6$. The argument for (3) applies without changing the linear moment order when $\kappa/(hN)\to0$. The ratio inside the brackets of (1) also tends to zero. Thus the same family of generators can support either obstruction or transport according to how its active preparation uses the available energy.

## All dates and all roots

For $\rho(t)=e^{-itH}\rho e^{itH}$, decompose the evolved square root by $Q$ and use the ordinary Hilbert–Schmidt triangle inequality. Equations (1) and (3) give

$$
 \sqrt{\operatorname{Tr}P_0\rho(t)}\le
 \|P_0Q\|+\sqrt{\operatorname{Tr}\rho(1-Q)} .
$$

Whenever $d(k)>0$, at least one offset is zero or one. Since all offsets are $s_0$ or $s_0+1$ modulo $N$, all actual black-to-white offsets then lie in $\{-1,0,1,2\}$. Each step changes the ring index by at most two. From any root, at most 17 sites of its own color are accessible in four steps. In a honeycomb ball of radius four there are 19 of the root's color. Two-step moves on that color give the six triangular directions, yielding one center, six nearest and twelve next neighbors. Consequently even one such patch requires $d(k)=0$, proving the claimed exponential bound.

The distinction is between moving records and sufficient capacity in other tables for their work energy. No conclusion follows about a maximally mixed gas, a typical unrestricted input, or a low-density launch from this high-energy obstruction.


## Inversion for a trace gas

The extensive energy in this example is atypical at **every** charge-sector trace, including the same charge $N$. Start at table zero with matter equal to the uniform mixture of occupancy words of charge $q$, independently of the records. For every fixed $\xi>0$ there is a constant $\beta_\xi>0$, uniform in $q$, such that the initial spectral mass of $|H|\ge\xi hN$ is at most $e^{-\beta_\xi N}$ for large $N$.

To see it, undo $D$ in the energy measurement and trace out the records. The matter density is unchanged because it was diagonal, even if the independent records were entangled among themselves. For the bare Hamiltonian first give each of the $2N$ modes independent occupation probability $q/(2N)$. Every edge has expectation zero and the vacancy walk has zero mean at the localized table. The same argument as (2), now without the registers, bounds the centered moments uniformly in this occupation probability. The spectral moment estimate gives an exponentially small tail at $\xi hN$. Conditioning on total charge $q$ costs a factor of at most $2N+1$, since $q$ is a mode of this binomial distribution. The endpoint cases have probability one for their designated charge.

Thus the charge and the amount of active material are insufficient to predict this obstruction. The initial energy coherence matters. A trace gas puts exponentially little probability in the extreme bands responsible for the argument above. This is no proof of transport for the remainder of the spectrum.

## Finite audits

The companion Python program verifies the incidence and radius counts over 5,198 tables and propagates the fixed-charge mixed-input experiment at $N=3,4,5$. For those small checks one cell is varied even though $\lfloor N/256\rfloor=0$. This checks the signal formula independently of the asymptotic density choice. The program computes the conjugated register insertions exactly by contracting each two-by-two record factor before propagation, and tests the two initial derivatives separately. At $N=4,\kappa/h=0.12$, it also diagonalizes the full table and charge block, finding rank two above the chosen threshold. The operator norm of its projection onto duplication-free tables was about $0.00017915$, below the finite one-step upper bound $0.00297955$. Exponential control at large size rests on the moment and leakage arguments.

