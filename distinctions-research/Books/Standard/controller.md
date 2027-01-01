# The cost of firing together

**A finite autonomous controller and a converse under continuous interaction**

What happens when two nominally simultaneous interventions have to be executed by physical clocks? Independent private clocks can approximate the desired experiment without adding a communication link. Their leading error has a particularly simple form. For a pair of simultaneous changes $U,V$ on separate sites it is proportional to the same operator as the four-stroke transfer in *What Two Observers Owe* §1,

\[
 R=(I-\operatorname{Ad}_U)(I-\operatorname{Ad}_V)H,\qquad
 \operatorname{Ad}_U H=U^\dagger H U.
\]

A pulse at only one site has no such first-order term in this construction. The error arises from the time during which one side has changed and the other has yet to change. It persists even when the desired joint pulse commutes with $H$. Sections 5 and 6 give a converse that applies to **all** private controllers subject to the stated conditions, with a weaker bound for initially entangled apparatus.

All Hilbert spaces used for physical operation are finite. All norms of operators are spectral unless otherwise indicated. We set $\hbar=1$. All times are parameters of a single time-independent Hamiltonian. No one operates a switch at an intermediate time.

## 1. What is given

Take a finite signal system with independently identified laboratory factors and a fixed Hamiltonian $H$, possibly containing many-body terms between laboratories. Its interactions stay on throughout the experiment. A command at site $i$ is a desired piecewise constant product $P_i(x)$ of private unitaries, $x=t/T\in[0,1]$, ordered with the latest on the left. It begins at identity. A final time $T$ sets the desired cycle length. The program can include local records and auxiliary cells as part of the signal system. The Hamiltonian during the comparison is

\[
 \mathcal H=H+\sum_i K_i ,
\]

where $K_i$ acts only on site $i$ and its own controller. Each $K_i$ will be specified explicitly. We use a finite table of internal couplings in each lab, a ready state for each clock and a common epoch for the ready states. The clock can be made a product blank in a local basis. Readiness is a resource. Nothing here turns a stationary state of the complete machine into the required trajectory. Simultaneous commissioning would have to happen in the common past or be paid for by a prior calibration protocol. The product construction supplies no control wire for launching all clocks upon receipt of an unknown distant bit.

A classical, locally stored program can index a finite collection of private matrices by a block diagonal sum, leaving the program unchanged. In particular, for a single phase applied to a local binary distinction $P$, the whole trigger below is just $K_0\otimes(I-P)+K_b\otimes P$ for a pair of scalar clock matrices. Here the gate is $\exp(-ibP)$. Preparing a superposition of different programs coherently implements a controlled experiment, provided the input program register is itself private and otherwise undisturbed. Selecting a program far away in response to a later input needs a real communication channel.

## 2. Exact private construction

For each site choose a clock of $D\ge5$ levels indexed by $j=0,\ldots,D-1$ and define

\[
 |\hat n\rangle=D^{-1/2}\sum_j e^{2\pi i n j/D}|j\rangle,\quad
 K=\sum_{n=0}^{D-1}(2\pi n/T)|\hat n\rangle\langle\hat n|,
 \qquad
 |\chi\rangle=(2|0\rangle-|1\rangle-|D-1\rangle)/\sqrt6 .
\]

An orthogonal change of basis on the three labels maps $\chi$ to one initial label if preferred. Conjugate all clock terms by that same fixed matrix. This costs internal wiring. For the construction in this section, suppress the site index. Set $U=P(1)$ and choose $B$ with eigenvalues in $[0,2\pi)$ and $U=e^{-iB}$. Define

\[
 G_j=P(j/D)e^{ijB/D},\qquad
 W=\sum_j |j\rangle\langle j|\otimes G_j,\qquad
 K_{\rm lab}=W(K\otimes I+I\otimes B/T)W^\dagger.                 \tag{1}
\]

This is a single positive static generator, of spectral range at most $2\pi D/T$. The discrete schedule is stored in its matrix entries. Extend $P(x+1)=P(x)U$ to all real $x$. Take all jumps at least $2/D$ from either endpoint. This ensures $P(1/D)=I$ and $P(1-1/D)=U$. On the three occupied labels, $G_j$ commutes with $U$. Therefore with $J_0\psi=\chi\otimes\psi$,

\[
 C(T)J_0=J_0U,\qquad C(t)=e^{-itK_{\rm lab}}.                    \tag{2}
\]

For $H=0$ both the action and return are exact. With $H$ present we will control the joint error. The logarithm $B$ is a specification of a static local coupling. A physically available alphabet restricted to a few microscopic interactions need not permit all matrices (1).

### The interpolation calculation

Let $q=Dt/T$, $f(z)=(2-2\cos z)/\sqrt6$ and
\[
 a(y)=\frac{1}{2\pi}\int_0^{2\pi} f(z)e^{iyz}\,dz
      =\frac{-2e^{i\pi y}\sin(\pi y)}{\sqrt6\,\pi y(y^2-1)} .
\]
Use the continuous values at $0,\pm1$. From $W^\dagger J_0$ the amplitude in mode $n$ is $D^{-1/2}f((2\pi n+B)/D)$. Fourier sampling gives the exact formula
\[
 \langle j| C(t)J_0
   =\sum_{\ell\in\mathbb Z} a(j+\ell D-q)\,P((j+\ell D)/D).       \tag{3}
\]
Indeed for an eigenvalue $b$ of $B$ one averages $f(z)e^{i(j-q)z}$ on $z=(2\pi n+b)/D$. Its Fourier coefficients of index $-\ell D$ are $a(j-q+\ell D)$, and the mesh offset contributes $e^{-i\ell b}$. Left multiplication by $P(j/D)$ gives (3), including for noncommuting pulse sequences. Absolute convergence follows from cubic decay.

For analysis alone, compare this folded sum to an isometry on distinct integer labels,
\[
 F_t\psi=\sum_{k\in\mathbb Z} a(k-q)|k\rangle P(k/D)\psi .
\]
There is no infinite clock in the device. Parseval for $f(z)e^{-iqz}$ and its first two derivatives, using $f=f'=0$ at both endpoints, gives
\[
 \sum_k |a(k-q)|^2=1,\quad
 \sum_k (k-q)^2|a(k-q)|^2=\tfrac13,\quad
 \sum_k (k-q)^4|a(k-q)|^2=\tfrac13.                              \tag{4}
\]
For the last two identities subtract the carrier frequency $-q$ by applying $d/dz+iq$ to $f(z)e^{-iqz}$.

For each residue select the representative $k$ with $-D/2\le k-q<D/2$. Embed the physical output on these $D$ labels, padding the rest with zeros. Other terms in that residue have $|k+\ell D-q|\ge D(|\ell|-1/2)$ for $\ell\ne0$. For $|y|\ge2$, $|a(y)|\le |y|^{-3}$. Since $\sum_{\ell\ne0}(|\ell|-1/2)^{-3}=14\zeta(3)<17$, the omitted amplitudes in each residue have sum of norms at most $17D^{-3}$. Taking the quadratic sum over residues twice bounds both the folding and the missing labels,
\[
 \|C(t)J_0-F_t\|\le34 D^{-5/2}.                                  \tag{5}
\]
The comparison embedding can depend on $t$. We never differentiate this embedding.

### Launch and scale

The bare evolution translates the ready packet exactly by one clock label at $T/D$, so a coarse calibration is available internally from separated labels. For $D$ divisible by three, the packets at every third label are mutually orthogonal. Reading a running clock destructively would generally disturb it. Calibration can instead use a private copy at the cost of a second supply. The energy spectrum is the actual hardware setting of the tick. Rescaling all Hamiltonians and inversely rescaling all durations leaves the protocol unchanged.

On a component with net phase $b$, the initial mean controller energy equals
\[
 \frac1T\sum_{n=0}^{D-1} z_n f(z_n)^2,\qquad z_n=(2\pi n+b)/D .
\]
It differs from $\pi D/T$ by at most $16/(TD^4)$. To verify, the average of $z f(z)^2$ on the circle is $\pi$ by reflection symmetry. Its Fourier coefficient for $|k|>2$ is $4i/[k(k^2-1)(k^2-4)]$, by integrating the three harmonics in $f^2=1-(4/3)\cos z+(1/3)\cos 2z$. Only nonzero multiples of $D$ survive the discrete average error. Summing their absolute values gives the estimate. In particular the high resolution has a substantial positive energy supply in this implementation.

## 3. Error with the actual interaction running

Let $\mathcal J$ insert all private ready clocks. Write $C_{\rm all}(t)=\prod_i C_i(t)$, $P_{\rm all}(t)=\prod_i P_i(t/T)$. For brevity take the same $D,T$ at each site. Define $h_i=\inf_L\|H-L\|$ where $L$ acts trivially on site $i$. If $M_i$ is the number of private jumps in one period, put
\[
 A_D=2T\sum_i h_i\left[68D^{-5/2}+\frac{8 M_i}{3^{1/4}D}\right].
\]
Let $V$ be the ideal evolution driven by $H$ with the prescribed instantaneous private changes. Then
\[
 \boxed{\|e^{-iT\mathcal H}\mathcal J-\mathcal J V\|\le A_D.}       \tag{6}
\]
The estimate includes arbitrary spectators. It yields $nA_D$ joint error after $n$ cycles by telescoping, without discarding clock back reaction. Repeating a measurement with a prefilled memory record still requires space to hold or uncompute that record.

To prove (6), compare the one-site $C_i(t)J_0$ with $(e^{-itK}\otimes P_i(t/T))J_0$. Equations (3)–(5) give two folding errors, followed by a comparison on distinct labels. If $P_i(k/D)$ differs from the intended product, the integer interval from $q$ to $k$ crosses some jump of the lifted schedule. For a jump at circular distance $r$ in label units, this has probability at most $\min(1,1/(3r^4))$ by (4). Sum the square roots for all jumps and allow a unitary difference of two. A full period integral of $\min(1,1/(\sqrt3 r^2))$ is at most $4T/(3^{1/4}D)$ per jump. This proves the bracketed bound times $T$ for the integral of the one-site isometry error.

Pass to the two interaction frames,
\[
 H_c(t)=C_{\rm all}(t)^\dagger H C_{\rm all}(t),\qquad
 H_p(t)=P_{\rm all}(t)^\dagger H P_{\rm all}(t).
\]
With $E(t)=H_c(t)-H_p(t)$ one has $\int_0^T\|E(t)\mathcal J\|dt\le A_D$. To see this, commute $H_p$ through the product of $P_i^\dagger C_i$. Each individual commutator vanishes for an operator trivial on site $i$. Replace that factor by its difference from the free clock, which also commutes with $H_p$. Its isometry error on its initial clock bounds each side of the commutator. Other sites unitarily preserve the bound. A single Duhamel expansion of the two frame evolutions on the ideal input subspace proves (6) using the exact endpoint (2).

### No additional propagation route

The whole controller can be included in its private laboratory. Conjugation by $C_{\rm all}(t)$ preserves the support and spectral width of every interlaboratory term. In particular every ordered propagation bound based on those supports and widths continues to hold, including the factorial bound in *What Two Observers Owe* §14. If one site in an existing one-particle model controls only the number projector at its address, (1) is diagonal in that address and leaves all hopping blocks unchanged. In the moving frame a hopping block may acquire conditional private unitary factors, without a new hop. The argument protects a bound valid under arbitrary such private operations. It does not claim that a controlled trajectory is bounded by the fastest trajectory of an uncontrolled dispersive wave.

There is a separate cost of cyclic coherent accuracy. If the endpoint target is $V$ and the controller returns in the same uncorrelated state with joint isometry error $\epsilon$, conservation implies
\[
 \|V^\dagger H V-H\|\le\epsilon\,\operatorname{diam}\mathcal H
  +2\inf_c\|\mathcal J^\dagger (\mathcal H-H)\mathcal J-cI\| .   \tag{7}
\]
Compare the expectations of the full Hamiltonian between the two final isometries and center it at the spectral midpoint. The exact propagator conserves it. For (1) the second term is at most $32$ times the number of clocks divided by $TD^4$. Thus $1/D$ joint error is the best order for a fixed nonzero change of energy under the target and a full width $O(D)$, provided the initial private mean is essentially independent of the signal. A controller carrying a compensating state-dependent initial energy violates that hypothesis.

## 4. The first systematic error is the mixed price

Take two independent controllers of the same odd size $D$, one desired pulse $U$ at A and $V$ at B, both at $t_* = T/2$. Let $\mathcal N_D$ be the channel after forgetting the clocks and undoing the *ideal* target in the mathematical comparison. Define $\delta=T/D$, $S_*=\exp(-it_* H)$ and
\[
 p(s)=\sum_{n=0}^\infty |a(n+1/2-s)|^2,\qquad
 c=\int_{\mathbb R}p(s)(1-p(s))\,ds .
\]
The coefficient $c$ is strictly positive and finite. Numerical quadrature gives $c\simeq0.283691886$.

**Simultaneous pulse theorem.** For fixed $T,H,U,V$ including arbitrary finite spectators,
\[
 \boxed{\mathcal N_D(\rho)=\rho+
     i c\delta [S_*^\dagger R S_*,\rho]+O(D^{-2}).}              \tag{8}
\]
The remainder is uniform in trace norm on states even with inert reference systems. Consequently the worst trace distance is
\[
 \sup_\rho \tfrac12\|\mathcal N_D(\rho)-\rho\|_1
   =\frac{cT}{2D}\operatorname{diam} R+O(D^{-2}).                \tag{9}
\]
For just one trigger, set the other gate to identity. Its reduced error is $O(D^{-2})$. Its joint error with the clock still need only be $O(D^{-1})$.

**Proof.** Let $S(t)$ be the propagator of $H_p(t)$. The first projected Duhamel term is
\[
 \Lambda=\int_0^T S(t)^\dagger \mathcal J^\dagger E(t)\mathcal J S(t)\,dt.
\]
The exact reduced channel differs from $\rho-i[\Lambda,\rho]$ by at most $2A_D^2$ in trace norm. Indeed write the exact final isometry after undoing the ideal target as $\mathcal J+Y$, $\|Y\|\le A_D$. Exact agreement of the free controls on the ready subspace at $T$ gives $\mathcal J^\dagger Y=-i\Lambda+E_2$. In the second Duhamel remainder the two outer factors are $\mathcal J^\dagger E(t)$ and $E(s)\mathcal J$ with unitary propagation between. Therefore $\|E_2\|\le A_D^2/2$. Taking the partial trace leaves the two projected linear terms and a quadratic term of trace norm at most $A_D^2$.

Put $h=\inf_b\|H-bI\|$. The unfolded comparison (5), on each of two sites, approximates $\mathcal J^\dagger H_c(t)\mathcal J$ by the average of the conjugated Hamiltonians at two independently sampled integer labels with weights $|a(k-q)|^2$. The operator error is at most $136h D^{-5/2}$. Replacing the periodic program by one step at $D/2$ only affects labels at distance at least $D/2$ from $q$ for $0\le q\le D$. This contributes at most $64h/(3D^4)$ by (4).

Write $s=(t-t_*)/\delta$ and $b(s)=\mathbf1_{s\ge0}$. The probability of having passed a step in the unfolded model is $p(s)$. Independent sampling gives the four weights $(1-p)^2,p(1-p),p(1-p),p^2$. Subtract the ideal Hamiltonian to obtain
\[
 \mathcal J^\dagger E(t)\mathcal J =
 [p(s)-b(s)] (\operatorname{Ad}_{UV}H-H)-p(s)(1-p(s))R
 +O(hD^{-5/2}).                                                  \tag{10}
\]
The amplitude weight is even, so $p(-s)=1-p(s)$. Both $|p(s)-b(s)|$ and $p(s)(1-p(s))$ are bounded by $\min(1,1/(3s^4))$ from (4). At $s=0$ one has $p=1/2$. The first function with its sign restored is odd away from zero. Replace $S(t)$ in the integral by $S_*$, centering $H$ first. The extra error is at most $24 h^2\delta^2/\sqrt3$, using $\int_{\mathbb R}|s|\min(1,1/(3s^4))\,ds=2/\sqrt3$. The signed term now integrates to zero. Extending the integral of $p(1-p)$ to the real line incurs $O(hTD^{-4})$ error. Thus $\Lambda=-c\delta S_*^\dagger R S_*+O(D^{-2})$. This gives (8). A commutator by a Hermitian matrix has maximum half trace norm on states equal to half its spectral diameter, attained by a balanced superposition of extremal eigenvectors. This proves (9). $\square$

For $H=JZ_AZ_B$ and $U=V=X$, one has $R=4J Z_AZ_B$. Although $UV$ commutes with $H$, the reduced error is $4c|J|T/D+O(D^{-2})$. At $J=.37,T=1$, the limiting value of $D$ times the error is $0.419864$. On the product input $|+\rangle_X|0\rangle_Z$, the script obtains $0.419777$ at $D=37$. In the one-trigger version the same input gives approximately $0.18252/D^2$.

**Extension.** For identical, simultaneous clocks serving many separate sites, a term of $H$ centered by the subset $S$ of pulse differences $\prod_{i\in S}(\operatorname{Ad}_{U_i}-I)$ has coefficient $p^{|S|}-b$. This follows by multiplying the independent one-site maps $I+p(\operatorname{Ad}_{U_i}-I)$, interpreting the empty term separately. Its integrated first-order correction is $-\delta \int (p-p^{|S|})\,ds$ for $S\ne\varnothing$. Hence every mixed price of order at least two can enter this timing error, even though the contribution from each isolated one-site change cancels.

## 5. A converse for all local controllers

The preceding example suggests a more general limit. Suppose two laboratories act on endpoint qubits with **arbitrary** private controller Hamiltonians $K_A,K_B$ of spectral width $\Omega_A,\Omega_B$, and an initial apparatus independent of the qubit input. At zero contact the resulting qubit channel at time $T$ is exactly $X_A X_B$. This includes controllers returning arbitrary final apparatus states. Keep the same private hardware when the interlaboratory Hamiltonian $J Z_AZ_B$ runs throughout. The comparison target is the ideal simultaneous double flip during that evolution, at any common time. Since it commutes with the contact, this is $(X_A X_B)e^{-iJT Z_AZ_B}$.

Let $\epsilon$ be the maximum output trace distance from the ideal target, allowing inert private references but tracing out the apparatus. For $0<|J|T<1/2$ and initially product private controllers,
\[
 \boxed{\epsilon\ \ge\
  |J|(1-2|J|T)\frac{\pi}{4}
  \left(\frac{1}{\Omega_A}+\frac{1}{\Omega_B}\right).}             \tag{11}
\]
For initially correlated controllers, including entangled controllers, one still has
\[
 \boxed{\epsilon\ \ge\
 |J|(1-2|J|T)\max_{i=A,B}\frac{2}{T\Omega_i^2}.}                 \tag{12}
\]
Shared classical mixtures of product controllers obey (11). The result is uniform over controller dimensions. The timing schedule, spectral design and implementation of the private flip are arbitrary. In particular (11) at fixed weak nonzero contact is order sharp in the common bandwidth by (9). We do not claim the same for (12).

### Derivation of the geometric deficit

Purify the initial apparatus, respecting product structure when present. Let $|\Xi\rangle$ consist of each qubit maximally entangled with its own private copy, tensored with the apparatus purification. Let $C_i(t)=e^{-itK_i}$ and define the Hermitian involutions
\[
 F_i(t)=C_i(t)^\dagger Z_i C_i(t),\qquad
 R_i(t)=F_i(t)Z_{i,\mathrm{copy}} .
\]
In this section $R_i$ denotes that involution, distinct from the mixed price $R$. Write $m_i(t)=\langle R_i(t)\rangle_\Xi$, $q(t)=\langle R_A(t)R_B(t)\rangle_\Xi$ and
\[
 \Delta=\int_0^T(1-q(t))\,dt .
\]
At the two ends $m_i(0)=1$, $m_i(T)=-1$. A unitary output for every input at $J=0$ implies the complementary state after the two local flips is independent of the input. This follows by purity on each input and linearity on all superpositions.

For product clocks $q=m_A m_B$. By the commutator variance inequality,
$|\dot m_i|\le\Omega_i\sqrt{1-m_i^2}$, since the standard deviation of $K_i$ is at most $\Omega_i/2$. Integrating along the passage from $+1$ to $-1$ gives
\[
 \int_0^T(1-m_i^2)dt\ge\frac1{\Omega_i}\int_{-1}^1\sqrt{1-x^2}\,dx
       =\frac{\pi}{2\Omega_i}.
\]
The pointwise inequality $1-m_A m_B\ge (2-m_A^2-m_B^2)/2$ proves the factor in (11). A separable mixture is handled by taking the average of these deficits. Exact unitarity of the zero-contact channel forces every branch of the mixture to give the same qubit channel.

For correlated clocks $\dot R_i$ anticommutes with $R_A R_B$, by differentiating $R_i^2=I$ and using privacy. Also $\|\dot R_i\|\le\Omega_i$. Resolving the state into the two eigenspaces of $R_A R_B$ yields $|\dot m_i|\le\Omega_i\sqrt{1-q^2}$. Thus $2\le\int|\dot m_i|dt\le\Omega_i\sqrt{2T\Delta}$. This proves the geometric part of (12).

## 6. The finite-contact estimate

The drift calculation by itself would only give a derivative at $J=0$. An additive error $O(J^2T^2)$ would obscure the large-bandwidth limit. The following estimate keeps the same deficit in the remainder.

Split $|\Xi\rangle=(|\Xi_+\rangle+|\Xi_-\rangle)/\sqrt2$ into normalized components of even and odd copy parity. These have corresponding definite input $ZZ$ signs. In the frame of the private generators the interaction is $J F_A(t)F_B(t)$. For $\sigma=\pm1$ remove the ideal phase on the corresponding branch. The residual generator there is $-\sigma J D_\sigma(t)$, with
\[
 D_\sigma(t)=I-\sigma F_A(t)F_B(t),\qquad
 D_\sigma\ge0,\quad D_\sigma^2=2D_\sigma .
\]
Set $d_\sigma=\int_0^T\langle\Xi_\sigma|D_\sigma(t)|\Xi_\sigma\rangle\,dt$. Since the interaction preserves copy labels, $\Delta=(d_++d_-)/2$.

At zero contact the laboratory-frame branch outputs are $|r_\sigma\rangle\otimes|\zeta\rangle$, where $r_\sigma$ includes both qubits and copies. For the actual outputs after phase removal, project the signal and copies onto $r_\sigma$ and call the resulting unnormalized apparatus vectors $v_\sigma$. Including any purifying system, the common apparatus vector at zero coupling is $\zeta$. Then
\[
 \|v_\sigma-\zeta\|\le |J|\sqrt{2T d_\sigma},\qquad
 \big|\langle\zeta|v_\sigma\rangle-1-i\sigma Jd_\sigma\big|
       \le J^2 T d_\sigma .                                     \tag{13}
\]
For the first inequality apply Duhamel with the identity as comparison, followed by Cauchy–Schwarz and $D_\sigma^2=2D_\sigma$. For the second expand once more, using exact unitary propagation between two insertions. The absolute double integral is at most half the square of $\int \|D_\sigma(t)|\Xi_\sigma\rangle\|\,dt$. This is at most $Td_\sigma$.

Because copy parities remain disjoint, the off-diagonal reduced matrix element between $r_+$ and $r_-$ after phase correction is precisely $\langle v_-|v_+\rangle/2$. Phase correction here is just a choice of the test observable on the copy systems. Using (13) and $2\sqrt{d_+d_-}\le d_++d_-$ gives
\[
 \big|\langle v_-|v_+\rangle-1-iJ(d_++d_-)\big|
 \le 2J^2T(d_++d_-).
\]
Testing a Hermitian off-diagonal observable of norm one shows
$\epsilon\ge|\langle v_-|v_+\rangle-1|/2\ge |J|(1-2|J|T)\Delta$. This proves the stated bounds at finite $J$. The same proof works for time-dependent private generators bounded in instantaneous width and with no cross term except the fixed contact.

The result uses a worst-case joint readout with private inert references. It does not assert that each endpoint alone can infer the error with no subsequent exchange of results. Private dynamics tailored to the operating coupling and allowed to fail the zero-coupling task are outside the hypothesis.

## 7. Read the price without access to the whole Hamiltonian

The controller leaves a record of energy exchange on the local equipment. With a single armed lab, conservation gives exactly
\[
 \langle H\rangle_t-\langle H\rangle_0=
 -\big(\langle K_{\rm lab}\rangle_t-\langle K_{\rm lab}\rangle_0\big).
                                                               \tag{14}
\]
The operator on the right includes only the clock and the private controlled degree of freedom. Its initial mean is $\pi D/T+O(1/(TD^4))$ independently of the system state. One must **not** first measure its initial energy projectively, as that would destroy the trigger. Use the calibrated initial expectation, or a separate calibration run.

For a single pulse $U$ halfway through the cycle, at $T$ the ideal system energy change equals
\[
 \operatorname{Tr}\rho\, e^{iHT/2}(U^\dagger HU-H)e^{-iHT/2}.
\]
The true change differs by $O(D^{-2})$ at fixed $T,H$, by (8) with the other gate set to identity. A clock arbitrarily close to its initial state can carry a finite mean shift because its spectral width is growing.

More generally let a finite collection of controllers implement an arbitrary pulse prefix, followed by just one final change $e^{\pm i\theta P}$ at a chosen site, followed by a free interval. Use the same $T,D$ for simplicity. Compare runs on the same input. Energy conservation uses the **sum** of local terms $K_i$. The prefix cancels in the ideal comparison. With $h=\inf_b\|H-bI\|$,
\[
 \left|-\sum_i\left(\langle K_{i,+}\rangle_T-\langle K_{i,-}\rangle_T\right)
       -(w_+-w_-)\right|
 \le 2h(A_{D,+}+A_{D,-})+\frac{32N}{TD^4},                      \tag{15}
\]
where $N$ is the number of controllers and $w_\pm$ are the ideal final work changes evaluated just before the pulse. The bound follows from (6), the initial means and (14) summed over sites. Summation of the recorded results requires a later ordinary communication process. An observer who has not yet received those other records cannot claim their sum as a local observation.

### A strictly clock-only version

Even replacing $K_{\rm lab}$ by $K\otimes I$ at the end of a centered single pulse gives a consistent measurement. Let $M=K_{\rm lab}-K\otimes I$. Differentiate (3) at zero after subtracting the same formula with the passive clock. All contributions with $|k|<D/2$ cancel. At every other integer $|a'(k)|\le2/|k|^3$. The sum of the absolute weights $|k|^{-3}$ over each residue of those other terms is at most $25D^{-3}$, using the bound in (5) and allowing one extra term at the half-period boundary. The derivative contributes $D/T$ and the gate difference at most two. Hence
\[
 \|M J_0\|\le \frac{100}{TD^{3/2}},\qquad \|M\|\le 4\pi D/T.
\]
Expanding the final expectation on the ideal output plus the error vector of (6) gives
\[
 |\langle M\rangle_T|\le
 \frac{100(1+2A_D)}{TD^{3/2}}+\frac{4\pi D}{T}A_D^2=O(D^{-1})
\]
at fixed parameters. The initial mean of $M$ is even smaller by §2. Thus a final reading of the bare clock suffices for one armed controller, with a weaker accuracy guarantee.

### The readout also has to be triggered

Place a fresh, degenerate pointer at each monitored site. Choose its dimension at least the number of eigenlabels of $K_i$. Let $\Pi_{i,n}$ be its distinct spectral projections and $X_i$ the cyclic pointer shift. Use a **second** autonomous controller at that site, with period $2T$, size $D'$ odd and sole intended pulse at $T$ given by
\[
 L_i=\sum_n\Pi_{i,n}\otimes X_i^n .
\]
The primaries and readers all start in independent private ready packets. The enlarged Hamiltonian is static from the start. The reader in (1) uses $U=L_i$ and a logarithm obtained by spectral calculus. It commutes exactly with $K_i$, since all the functions of $L_i$ do. Calibrating the private eigenlabels is an assumption about reproducible internal wiring. It does not require knowing the unknown signal Hamiltonian. In the explicit binary implementation, the spectrum consists of known shifts of the bare equally spaced ladder.

In the comparison where only the second controller is idealized, the actual first-stage machine evolves freely to $T$, the label is copied, and all first-stage dynamics then continues. Each pointer distribution is preserved after its copy. Apply (6) to the readers with the background $H'=H+\sum_i K_i$. In the proof the entire $\sum_i K_i$ commutes through the reader controls and can be deleted from the commutators. Thus at $2T$ the reader clocks return with joint error at most
\[
 A_{\rm read}=4T\sum_i h_i
 \left[68(D')^{-5/2}+8\,3^{-1/4}/D'\right].                      \tag{16}
\]
Here $h_i$ uses just the original signal $H$. The same error controls the total variation of the joint distribution of all the retained private pointers. The absolute mean error of the sum is at most $(2\pi N D/T)A_{\rm read}$. Choose $D'$ of order $D^2$ for $O(D^{-1})$ mean accuracy, or $D^3$ to retain the $O(D^{-2})$ single-trigger result. These are sufficient sizes, without a claim of optimality. For a final reading at any time from $3T/2$ to $2T$, the free reader system still approximates the post-pulse isometry by (4)–(5) with an additional $O(N/(D')^2)$ error because it is at least a quarter cycle from its jump. The frame estimate in (6) applies to that partial interval. Thus the pointer can be consulted over a broad holding interval without stroboscopic timing.

The readout happens in a verification experiment and can disturb the signal. This supplies orthogonal records with the desired distribution. It does not assert nondemolition of all other observables, exact joint reset of the first clocks *after* readout, or permanent storage using a finite device. A retained outcome consumes memory. A fresh label register, coherent uncomputation or actual entropy export must be budgeted for further uses. The range alone bounds the rms statistical error of the sum after $n$ independent repetitions by $\pi ND/(T\sqrt n)$. It may be costly to resolve a finite mean against the growing energy background.

## 8. What the hardware buys

The static realization uses a nonlocal matrix *within* each private clock. The exact propagation statement in §3 applies to laboratory boundaries. It makes no claim that every matrix in (1) can be synthesized by an arbitrary microscopic material at bounded rate. At fixed period the primary controller width grows linearly with the timing resolution. The second readers have their own larger width. At fixed bounded hardware widths the limit $D\to\infty$ at fixed $T$ is unavailable.

A private implementation with sparse clock hopping illustrates the difference. Use a clock with labels $0,\ldots,L$ for odd $L$ and real hopping
\[
 g_j=\frac{\pi}{2T}\sqrt{j(L+1-j)},\qquad 1\le j\le L,
\]
starting at $0$. Dress just the central hop by the local gate $U$ in one direction and $U^\dagger$ in the other. Conjugation by identity on the first half and $U$ on the second half removes that dressing. The free clock is the symmetric sector of $L$ spins with generator $(\pi/2T)\sum X_i$. Its label has binomial distribution with parameter $\sin^2(\pi t/(2T))$. The probability of being on the wrong side of the midpoint cut is bounded by $\exp(-2L(t/T-1/2)^2)$ by the Bernoulli tail inequality and $|\cos(\pi t/T)|\ge2|t/T-1/2|$. Comparing against an instantaneous central pulse as in §3 therefore costs at most $4\sqrt{\pi}\,h_i T/\sqrt L$ in joint norm per site. The clock reaches $L$ exactly at $T$ when undisturbed and a second traverse implements the reverse command. This implementation admits a single initially occupied ancillary rail with pair hopping and a three-body gate at the central link. It loses the $1/D$ accuracy and needs peak hopping of order $L/T$. Neither model supplies a cost-free instantaneous intervention.

### Checks

At primary size five and reader sizes 5, 9 and 15, the total variation errors of the stored energy label relative to the ideal interrogation of the actual primary are 0.01296, 0.00395 and 0.00144. The calculation includes both clocks, pointer and spin with one fixed Hamiltonian. It uses pointer momentum sectors to evaluate the joint propagation.

The script controller.py checks the unfolded formula, the initial energy, the error orders, local energy readout, and the weak-contact integral against finite-dimensional dynamics. A quadrature is used for the displayed value of $c$. The analytic proof requires only its finiteness and positivity. This construction draws on the broad finite autonomous quantum clock and perfect-transfer chain literature. No claim of historical priority is made.
