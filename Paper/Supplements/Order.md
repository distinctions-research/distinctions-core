# An equilibrium population can share a direction of motion

Technical supplement • 31 December 2026

## 1. The result and its boundary

A single real Hamiltonian on a square lattice of four-state cells admits a cold, stationary Gibbs ensemble with all of the following properties.

* The sign of an actual local circulation is odd under time reversal. No term in the Hamiltonian rewards either sign individually. The sign at a cell is **not conserved**.
* In the full unbiased thermal ensemble, a growing population of disjoint local blocks can independently read a common sign with probability tending to one. There is no selection for readiness, for agreeing records or for proximity to a preferred date.
* The choice of sign is exactly fair. It can persist between two local observations separated by a time exponential in a positive power of the system size. A small symmetry-breaking probe also reveals a cusp of the infinite-volume pressure at zero field. The probe is unnecessary for the observation bounds.

This is an example of a shared, slowly changing distinction made out of motion. It also demonstrates the danger of identifying agreement on a time-odd quantity with a thermodynamic arrow. **The entropy of every fixed subsystem of the unmeasured ensemble is constant.** A circulation is a closed loop. It need not carry any heat between reservoirs. Even perfectly ordered circulations would leave this obstruction intact.

The calculation supplies a two-dimensional interaction graph, frustrated real hopping inside each rotor, a particular relative sense for simultaneous hops and a sufficiently cold equilibrium state. Ordered domains are sampled from that state. We do not prove relaxation from arbitrary disorder. The observer used here is a region capable of supporting a specified measurement, with no autonomous processor or memory bank supplied by the theorem.

## 2. Four positions and a physical current

Use a periodic square of odd side $L$ and $n=L^2$ sites. Take $\hbar=1$. In each cell put one particle at four possible positions $(\cos(k\pi/2),\sin(k\pi/2))$ for $k=0,1,2,3$. Let $S$ advance the position by one step with a minus sign only on the passage from 3 to 0. Thus $S$ is real, $S^4=-I$. The real sign product around the loop is part of the hardware. Define

$$
 X=(S+S^\dagger)/\sqrt2,\qquad R=i(S-S^\dagger)/\sqrt2.
$$

These are commuting Hermitian involutions. Their four joint eigenvalue pairs $(x,r)=(\pm1,\pm1)$ occur once each, since $S$ has the four fourth roots of $-1$ as eigenvalues. The reflection $F$ fixes position 0, negates the vector at 2, and interchanges positions 1 and 3 with a minus sign on each. Thus $F=F^\dagger$, $F^2=I$ and $FSF=S^\dagger$.

Take positive $J,\Gamma$, $h>8J$, and

$$
 H=-h\sum_i X_i
   -J\sum_{\langle i j\rangle}(S_i S_j^\dagger+S_i^\dagger S_j)
   -\Gamma\sum_i F_i .
$$

Neighboring rotors can take opposite steps together in either sense. There is no field conjugate to $R$. Complex conjugation reverses time and sends $R$ to $-R$. The coefficients are real and uniformly bounded with size. There is a built-in relative convention for how two rotors mesh. Reversing the local labeling at any subset of cells conjugates the corresponding $S$ to $S^\dagger$ and reverses how signs are compared on incident bonds. It leaves all relational predictions unchanged once those bonds are relabeled too.

Let $u_i,v_i$ be the diagonal coordinates in a cell. Define oriented area rate up to an overall factor by $C_i=u_i\dot v_i-v_i\dot u_i$, with $\dot A=i[H,A]$. The matrix element from $k$ to $l$ is $-i\sin((l-k)\pi/2)$ times the corresponding element of $H$. This gives a Hermitian observable. Position-preserving and diametrical hops make zero contribution. Therefore

$$
 C_i=h R_i+J\sum_{j\sim i}(R_i X_j-X_i R_j),
 \qquad \operatorname{sgn}(C_i)=R_i .
$$

The second identity follows because all the terms commute and the correction is at most $8J$ in norm. Measuring the sign of the full circulation needs only one cell. The perturbation $F_i$ reverses the current sign and $[H,R_i]=-2\Gamma F_iR_i$ is nonzero. A direct comparison $R_i R_j$ of two signs is time-reversal even.

## 3. The thermal law of the signs

Here is the useful algebra in the opposite-hop interaction.

$$
 S_i S_j^\dagger+S_i^\dagger S_j=X_iX_j+R_iR_j .
$$

In the joint eigenbasis, $F$ preserves $x$ and exchanges the two $r$ values. Choose phases so it is the usual Pauli flip on $r$. The Hamiltonian splits into a classical Ising system on $x$ in field $h$ and an independent transverse-field Ising system on $r$ with Hamiltonian

$$
 H_r=-J\sum_{\langle i j\rangle}Z_i Z_j-\Gamma\sum_i P_i,
$$

where $Z$ reads $r$ and $P$ flips it. At inverse temperature $\beta$ all simultaneous $R$ readings thus have the diagonal Gibbs law of $H_r$. At finite $L$, the symmetry $\prod_i P_i$ gives a fair global sign. At $\beta=0$ every sign is independent, even on the same hardware.

The next estimates are deliberately conservative. They use a direct random-cluster comparison, with no appeal to a critical exponent or numerical transition temperature.

### Independent occupied bonds underneath the sign correlations

Pick $0<\ell\le\beta$. Split the Gibbs operator of $H_r$ into $M$ time slices by the product formula. Insert $Z$ basis states and trace, identifying the final and first slice. A spatial edge on one slice has Ising coupling $\beta J/M$. In the time direction, the matrix elements of $\exp(aP)$ with $a=\beta\Gamma/M$ are $\cosh a$ if the signs agree and $\sinh a$ otherwise. Up to a scalar this is an edge with coupling $K=\tfrac12\ln\coth a$.

An edge of coupling $K$ has weight proportional to $(1-p)+p\mathbf1_{\rm equal}$, with $p=1-e^{-2K}$. Expanding and then summing the signs gives a factor two per connected component of occupied edges. Given those components the signs are independent fair choices, one per component. The conditional probability to occupy an edge is $p$ if it joins already connected vertices and $p/(2-p)=\tanh K$ otherwise. Consequently this graph contains an independent bond process with probabilities $\tanh K$ on the corresponding edges. One can expose the edges in order using uniform random variables, since conditional lower bounds persist under averaging over unrevealed edges.

Use only a slab of $\lfloor M\ell/\beta\rfloor$ steps starting at the observed slice. A vertical column is good if every temporal bond in that slab is open in the independent process. Its probability tends to $e^{-2\Gamma\ell}$, as $\tanh K=e^{-2a}$. Each spatial edge has at least one horizontal connection in the slab with limiting probability $1-e^{-J\ell}$. These column and edge events are mutually independent for the lower process.

For each column take four independent tokens, one per incident edge. An individual token fails with probability $d=(1-e^{-2\Gamma\ell})^{1/4}$. Couple the column to be good if at least one token succeeds. This has exactly the desired column law. Keep a spatial edge if its two assigned tokens succeed and its slab contains a horizontal connection. These retained edges are independent, each of probability

$$
 p_*=(1-e^{-J\ell})(1-d)^2 .
$$

Any pair connected by them has identical $R$ outcomes at the observed slice. This argument can be made at finite $M$ with the exact slab probabilities. Take $M\to\infty$ on the finite square. All probabilities used below pass to the limit. Imaginary-time slices are a calculation of static Gibbs weights. They introduce no real sequence of interventions.

## 4. Finite estimates and spontaneous order

Put $q=1-p_*$, $r=3q$. For $r<1$ define

$$
 W(m)=\sum_{a\ge m} a3^{a-1}q^a
     =\frac{r^m[m-(m-1)r]}{3(1-r)^2},
 \qquad B_L=\frac{2L^2 r^L}{3(1-r)}.
$$

If two sites are disconnected, the dual boundary of the occupied cluster of one contains a cycle separating them or a cycle of length at least $L$. Indeed each dual vertex has even degree on the boundary. Decompose into simple cycles and intersect a path joining the sites. At least one cycle has odd intersection number. A cycle shorter than $L$ lifts to the plane and encloses one of the two sites. A fixed site has at most $a3^{a-1}$ enclosing dual cycles of length $a<L$. Use a horizontal ray out of the site to choose an intersected edge at one of at most $a$ distances, fix its orientation upwards and count nonbacktracking continuations. There are at most $2L^2 3^{a-1}$ cycles of length $a$ anywhere on the torus. A specified simple dual cycle requires all its distinct crossed primal edges closed. Thus

$$
 \Pr(i\not\leftrightarrow j)\le 2W(4)+B_L,
 \qquad \Pr(R_i\ne R_j)\le W(4)+B_L/2.
$$

The extra factor $1/2$ uses independent fair component signs at zero field.

### A thermodynamic singularity

As a probe only, add $-b\sum_i R_i$ with $b>0$. Introduce a fixed positive vertex in the classical expansion, coupled to every space-time vertex by $\beta b/M$. The same lower bounds apply, including independent connections to this vertex with probability $\tanh(\beta b/M)$. The magnetization equals its connection probability. The expected fraction of sites outside the retained component of $i$ is at most $2W(4)+B_L$. By Markov's inequality that component contains at least half the square except with probability at most $4W(4)+2B_L$. All its columns are good when it has this size. Given this event, the independent field edges in the slab connect to it with probability at least $1-e^{-b\ell L^2/2}$ in the slice limit. Thus

$$
 \langle R_i\rangle_b\ge
 (1-4W(4)-2B_L)(1-e^{-b\ell L^2/2}) .
$$

The limit of the pressure $(\beta L^2)^{-1}\ln\operatorname{Tr}(e^{-\beta H_b})$ exists by tiling large squares with smaller squares. Dropping links at the seams changes the logarithm by at most $\beta$ times the sum of their operator norms, negligible per site as tile side grows. The pressure is even and convex in $b$ by symmetry and the finite entropy variational principle. Its finite-volume derivative is $\langle R_i\rangle_b$. Integrating the displayed estimate and taking the volume limit gives a right derivative at zero of at least $1-4W(4)$, with the opposite left derivative. When $W(4)<1/4$ this is spontaneous order. At the parameters below the two signs even have opposite mean physical currents in the limits from positive and negative probe, by $h(1-4W(4))>8J$. The remaining tests all use $b=0$ from the outset.

## 5. Many readers and a long-lived distinction

Assume $W(4)<1/4$. Let $K$ square readers of odd side $a\le (L+1)/2$ read the sign of the sum of their local $R$ values. Even if they read different subsets of a thermal configuration, their signs can agree with high probability.

For $4\le m<L$ let $D=2m+3$ and suppose $D\le a$. A site is marked if it is enclosed by a closed dual contour shorter than $m$. By the count above its marking probability is at most $W(4)$. Its mark depends only on independent retained bonds within distance $m+1$. In each block split the site coordinates by their two residues modulo $D$ relative to one corner. Sites of each class have independent marks, since the torus wrap distance is also at least $D$ within that class for distinct coordinates. Each class has at least $\lfloor a/D\rfloor^2$ members. The independent bounded-variable tail bound therefore implies that except with probability at most

$$
 \Delta_{\rm loc}=B_L+Ka^2 W(m)+
 KD^2\exp[-2\lfloor a/D\rfloor^2(1/4-W(4))^2],
$$

less than one quarter of every block is marked, no length-$m$ or longer contour surrounds a block site and no contour of length at least $L$ occurs anywhere. Thus all unmarked sites in the measured blocks are in one component. This implies unanimous majority verdicts.

Use a separate cutoff $m_0$ with $D_0=2m_0+3\le\lfloor L/2\rfloor$ and partition the full square into four rectangles of sides $\lfloor L/2\rfloor$ or $\lceil L/2\rceil$. The analogous bound is

$$
 \Delta_{\rm glob}=B_L+L^2 W(m_0)+
 4D_0^2\exp[-2\lfloor L/(2D_0)\rfloor^2(1/4-W(4))^2].
$$

Outside this exceptional event more than three quarters of all sites are in one component. In particular the probability of $|\sum_iR_i|=1$ is at most $\Delta_{\rm glob}$. On both good events all local majorities agree with the global one, regardless of using different cutoffs, because all sites not enclosed by any such contour belong to a common component. Write $\Delta=\Delta_{\rm loc}+\Delta_{\rm glob}$.

For example $m_0$ of order $L^{2/3}$ gives $\Delta_{\rm glob}\le e^{-cL^{2/3}}$ at sufficiently large $L$ for some $c>0$. With $m$ of order $a^{2/3}$, odd $a$ a sufficiently large constant times $(\ln L)^{3/2}$, one can fit order $L^2/(\ln L)^3$ disjoint readers and still have $\Delta\to0$.

### Persistence under the exact real-time unitary

Let $Q=\operatorname{sgn}\sum_i R_i$ and $\rho=e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$. Write $\|A\|_{\rho}=\|A\sqrt{\rho}\|_{\rm HS}$. A single $F_i$ changes the majority only on configurations with absolute sum one. All other terms commute with $Q$. Consequently

$$
 \|[H,Q]\|_\rho\le 2\Gamma L^2\sqrt{\Delta_{\rm glob}},\qquad
 \|Q(t)-Q\|_\rho\le 2\Gamma L^2|t|\sqrt{\Delta_{\rm glob}} .
$$

The latter follows by integration using stationarity. This is a bound on genuine unitary dynamics, with no stochastic update prescription. For two sequential coarse projective measurements of a dichotomic $A$ and then $B(t)$, the mismatch probability is $\|(A-B(t))\sqrt\rho\|_{\rm HS}^2/4$. It follows by expanding the two projectors, with the first measurement using the Lüders rule.

A stronger comparison uses a single local block verdict $A$ at zero followed by all $K$ local block verdicts at $t$. Let $E_s(t)$ project onto any later verdict differing from $s=\pm1$. For $P_s(A)=(1+sA)/2$ the failure probability is $\sum_s\|E_s(t)P_s(A)\|_\rho^2$. In the direct sum over $s$ insert $P_s(Q(t))$ and apply the triangle inequality. The first contribution to the square root is at most $\sqrt\Delta$ by stationarity since all final tests commute. The second is at most $\|A-Q(t)\|_\rho/\sqrt2$. Thus

$$
 \Pr(\text{any later reader disagrees with the first})\le
 [\sqrt\Delta+\sqrt2(\sqrt\Delta+\Gamma L^2|t|\sqrt{\Delta_{\rm glob}})]^2 .
$$

This comparison can span either sign of the elapsed time and lasts through $|t|=e^{c' L^{2/3}}/J$ for sufficiently small $c'>0$. The first test resolves only the majority, not the full underlying configuration. More disruptive measurements need separate analysis.

## 6. A conservative worked bound

Take $h=10J$, $\Gamma=10^{-7}J$, $\beta J\ge6$, $\ell J=6$. Then $q<0.06742$ and $W(4)<0.00298$. At $L=50001$ use 576 disjoint squares of side 2001, $m=32$ and $m_0=225$. The displayed estimates give

| Quantity | Upper bound |
|---|---:|
| Local exception probability | $2\times10^{-12}$ |
| Global exception probability | $2\times10^{-145}$ |
| Sequential failure for $J|t|\le10^{60}$ | $1.2\times10^{-11}$ |

These are evaluations of sufficient inequalities on a very large lattice with a very weak but fixed nonzero mixing term. They are not simulations of such a lattice or claims of an optimal lifetime. The probability bounds are conservative. The calculations impose no preferred circulation, external time trigger or selective survival.

The companion script order.py tests the four-state hardware and both spectra on a square, verifies the sign and continuity operators, checks nine finite sequential measurement laws and evaluates the explicit percolation and lifetime estimates. The proofs of phase order and persistence are analytical.

## 7. Relation to a thermodynamic arrow

The unperturbed Gibbs state is invariant under both the exact dynamics and time reversal. It has zero mean signed current, a large positive sign correlation and constant reduced entropy at every fixed set of cells. Even while the readings are almost perfectly ordered, the sign cannot tell whether entropy is about to rise or fall in some other process. A coupling or a boundary condition relating the circulation to that process would need a separate mechanism. No erasure, receipt creation, net reservoir transfer or monotone aging is implicit in this construction.

For background on the mathematical methods, see G. Grimmett, [The Random-Cluster Model](https://arxiv.org/abs/math/0205237), and J. E. Björnberg and G. R. Grimmett, [The phase transition of the quantum Ising model is sharp](https://arxiv.org/abs/0901.0328). The argument above derives its own sufficient bounds and does not claim a new Ising critical point.
