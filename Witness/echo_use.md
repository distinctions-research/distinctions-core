# When a return can operate a switch

## The question and the price

Take the two-layer collector in Part IV of Recursion LXVI. Its partner receives a bit for a short interval at a date \(T\) set by the current chart. Can an always-on local interaction put the returning sign to use and keep the result for a macroscopic interval? Here is an existence result with a matching leading information cost for a specified class of readers.

Let \(T_0\) be a coarse scale and \(T_0\le T\le 6T_0/5\). Give the apparatus \(k\) auxiliary copies of the collector. Initially, the source occupation of each copy equals a private reference bit held at the recipient. These bits are independent and fair. Each side alone is at trace. All other modes are at trace except for **one independent data sign** written at the source of another copy. The recipient's output mode is initially at trace too.

* There is a static recipient interaction for which the output mode has the written sign with probability \(1-o(1)\), uniformly throughout \([5T_0/4,3T_0/2]\), with \(k=(1+o(1))\log_2 T_0\). No switch is externally opened, no measurement is made at \(T\), and the apparatus receives no value of \(T\). The output mode's old occupation is carried away reversibly.
* Conversely, in the passive-reference class specified below, even a **global** test without the date, averaged uniformly over any interval of length \(T_0/4\), has advantage \(D\) only if the initial mutual information in the auxiliary record is at least \((D-o(1))\log_2T_0\) bits. This permits arbitrary static recipient interactions of polylogarithmic norm and polylogarithmically many copies. No early quietness hypothesis is needed.

The asymptotic high-accuracy construction pays a slowly increasing gate strength and increasing local arity. Fixed accuracy permits fixed strength. The result concerns the prepared, homogeneous, long-lived charts of the collector. It assumes a previous shared record and an engineered comparison. It does not explain the origin of either. Times use fixed microscopic units.

## What the chart supplies

Use one fixed hopping strength \(g=1/4\), the bounded ramp, and an intact retained patch as in Part IV. In the ideal chart the two field slopes and layer exchange satisfy

\[
 |F|=2\pi/T,\qquad G=F(1-1/b),\qquad \beta=|F|/4.
\]

Assume \(|b|\asymp T^3\), as in the size window of that construction. Let \(u_s\) be a unit source mode evolved for time \(s\), \(w\) the target mode in the other layer of the same cell, \(a_s=\langle w,u_s\rangle\), and \(r_s=\langle u_0,u_s\rangle\). Write \(z(H,s)=4g\sin(Hs/2)/H\). Then

\[
 |a_s|=|\sin(\beta s)J_0(z(F,s))J_0(z(G,s))|,
 \qquad
 |r_s|=|\cos(\beta s)J_0(z(F,s))J_0(z(G,s))|.
\]

Throughout, an exponentially small column error times a polynomial is harmless on a sufficiently large retained **static** patch. All estimates below use only the stated one-particle bounds and a uniform one-particle norm bound. In a finite realization the bounds must hold for the free columns at all relevant dates. The analysis conditions on the chart. No unconditional statement about a superposition of changing charts or about formation with this reader present is made.

Three consequences will be used. Constants may depend on the retained scale ratios.

1. For \(0\le s\le L=T_0/4\), \(|a_s|\le C/T_0\) and \(|r_s|\le C/(1+s)\).
2. For \(0\le s\le 3T/2\), \(|a_s|\le C/(1+|s-T|)\).
3. On every fixed bounded interval in \(x\),

\[
 |a_{T+x}|^2=f(x)+O(T^{-2}),\qquad
 f(x)=J_0(2gx)^4,\qquad
 m(x):=(1-f(x))/2=2g^2x^2+O(x^4).
\]

Indeed \(|J_0(y)|\le C(1+|y|)^{-1/2}\) by the cosine integral, splitting at distance \(|y|^{-1/2}\) from its stationary points and integrating the rest by parts. Up to \(T/2\) the sine factor of the exchange is \(O(s/T)\) and both arguments are comparable in magnitude to \(s\). Subsequently the two spatial zeros differ by \(O(T/|b|)\), which is \(O(T^{-2})\). Expanding about them gives the last estimate. For \(x\ne0\), the nonconstant phase in the cosine integral gives \(|J_0(2gx)|<1\). Hence \(m\) stays positive away from the central peak. Near zero \(m'(x)=4g^2x+O(x^3)\).

## An interaction present the entire time

Write \(S(v)=2c^\dagger(v)c(v)-1\) for a unit mode's sign. Let \(R_j=\pm1\) denote the stored reference signs, \(w_j\) the recipient modes of the auxiliary channels, \(w_0\) the data recipient, and \(d\) an additional local output mode. Define the commuting mismatch count and gate by

\[
 N_{\rm err}=\sum_{j=1}^k(1-R_jS(w_j))/2,\qquad
 P={\bf1}_{N_{\rm err}\le n},\qquad
 B=c^\dagger(w_0)c(d)+c^\dagger(d)c(w_0),\qquad V=\lambda P B .
\]

Here \(\|B\|=1\). The full Hamiltonian is \(H_0+V\), with \(H_0\) the independent collectors, stationary references and the output's free onsite term. There is one input preparation and no subsequent change of Hamiltonian. The gate preserves total fermionic number. The count uses the actual occupations, without reading out a classical measurement result.

Set \(\ell=\log_2T_0\), for sufficiently large \(T_0\), and take

\[
 \delta=\ell^{-1/8},\quad \lambda=\pi/(4\delta),\quad
 q=m(\delta),\quad k=\lceil(1+\ell^{-1/8})\ell\rceil,\quad n=\lfloor kq\rfloor.
\]

These settings depend on the approximate scale and the known microscopic hopping. They do not depend on the realized shift or its sign.

### A comparison experiment for the proof

Only for analysis, replace \(P\) in the Hamiltonian by the scalar \(\chi_s={\bf1}_{|s-T|\le\delta}\). This gives free auxiliary channels independent of the data and output. Conditioned on the references, the auxiliary density \(\rho_s\) is a product. The mismatch probability of each factor is \(m_s=(1-|a_s|^2)/2\). This follows from the normalized trace identity \(\tau[S(u)S(w)]=|\langle u,w\rangle|^2\). Thus the count is binomial at each date in this comparison. No independence over dates is assumed.

Let \(\sigma_s\) be the data and output density in the comparison. Duhamel's formula for the two density evolutions bounds the half trace distance up to any date by the integral of

\[
 \frac{\lambda}{2}\big\|[(P-\chi_s)B,\rho_s\otimes\sigma_s]\big\|_1
 \ \le\ \lambda\sqrt{\Pr_s(P\ne\chi_s)}.
\]

These are ordinary normalized density matrices. The inequality follows from trace Cauchy–Schwarz on the erroneous projection. It compares against the ideal state, so back action on the actual tags is already included. Treating the count as a sequence of independent classical checks would give no such control.

### Why the long waiting period costs one logarithm

The square root alone would waste a factor of two in the leading cost. When \(\chi_s=0\), let \(p_j(s)=\Pr\{\operatorname{Bin}(j,m_s)\le n\}\) with the **same** cutoff \(n\) for both sizes. A stronger integrand bound is

\[
 \lambda\big[p_k(s)+k |a_s|\sqrt{p_{k-1}(s)}\big].
\]

Dephase each ideal auxiliary density in its recipient occupation for this estimate alone. The dephased product commutes with \(P\), and its contribution is bounded by \(\lambda p_k\). The difference of one factor and its dephasing has trace norm \(|a_s|\sqrt{1-|a_s|^2}\). To see this, write the source mode in the recipient direction and one perpendicular direction. The deleted entries lie only between occupations \(10\) and \(01\) of those two modes and have moduli \(|a_s|\sqrt{1-|a_s|^2}/2\). The other modes are tracial.

Telescope the product before and after dephasing. In the summand differing at factor \(j\), enlarge \(P\) to the event that the remaining \(k-1\) factors have at most \(n\) mismatches. The trace norm after left multiplication by that enlarged projection is at most the one-factor difference norm times \(\sqrt{p_{k-1}}\) by Cauchy–Schwarz. The right multiplication has the same bound. This proves the claim. No dephasing bath is used.

For \(|s-T|\ge\ell\), \(m_s\in[1/2-C\ell^{-2},1/2]\). For \(j=k,k-1\) a binomial lower-tail estimate gives

\[
 p_j\le 2^{-j[1-H_2(n/j)-O(\ell^{-2})]}
       \le 2^{-\ell-c\ell^{7/8}},
\]

for some \(c>0\) and large enough \(\ell\). Indeed the number of admissible strings is at most \(2^{jH_2(n/j)}\), and the probability of each is at most \((1/2+C\ell^{-2})^j\). Here \(H_2\) is the binary entropy and \(H_2(n/j)=O(\ell^{-1/4}\log\ell)\). Since \(\int |a_s|\,ds=O(\log T)\) up to \(3T/2\), the entire contribution of these early and late dates tends to zero. This bounds accumulated false **action**, rather than the probability of a trajectory of outcomes under repeated invasive monitoring.

### The transition interval and the actual work

For \(|s-T|<\ell\) discard two bands of half-width \(\eta=\ell^{-1/4}\) around the two ideal switching dates from the concentration estimate. Their total error is at most \(4\lambda\eta\). Elsewhere in this near region the threshold is on the required side of \(m_s\) with gap at least \(c\delta\eta\), even with rounding by \(1/k\). This follows near zero by integrating \(m'\), on a fixed compact set away from zero by strict positivity, and further away by the tail bound for \(a_s\). The elementary binomial concentration bound is then at most \(2\exp(-c'k\delta^2\eta^2)\), where \(k\delta^2\eta^2\) grows as \(\ell^{1/4}\). The square-root integrand suffices here. The total discrepancy is \(O(\ell^{-1/8})\), uniformly up to \(3T/2\).

In the ideal comparison, use the interaction picture of \(H_0\) during the interval of length \(2\delta\). Replacing \(B(s)\) there by \(B(T)\) costs \(O(\lambda\delta^2)\) in operator norm. The uniform derivative bound follows from the bounded one-particle generator acting on either of the two modes in the hopping term. The resulting angle \(2\lambda\delta=\pi/2\) exchanges the two occupations, including an arbitrary old output. The recipient's free occupation at \(T\) differs from the launched occupation by \(O(T^{-1})\) in operator norm by the column estimate, removing an immaterial phase first. Hence the output sign is correct with probability \(1-O(\ell^{-1/8})\) at **every** date from \(T+\delta\) to \(3T/2\). Starting the input with either sign gives the same bound. The common interval in the opening statement follows.

For any fixed target error one may instead choose a sufficiently small **constant** \(\delta\), constant \(\lambda=\pi/(4\delta)\), and \(k=\lceil C\ell\rceil\) with \(C>1/(1-H_2(m(\delta)))\). The transition bands may shrink to zero. The ideal finite-width error is \(O(\delta)\). This variant preserves a bounded interaction norm at a fixed desired accuracy, with increasing local stock and arity.

### Controls

With the reference correlation removed, the auxiliary state is trace and the event has weight \(2^{-k}\sum_{i=0}^n {k\choose i}\) at all dates under free evolution. Comparing directly to the ungated free trajectory costs at most \(\lambda(3T/2)\) times this weight, which tends to zero. The output then remains tracial to vanishing error. Cutting the transfer between the layers gives \(a_s=0\) identically and the same conclusion even with the shared record. Neither control uses a timed intervention in the working model.

## Lower bound for arbitrary passive-reference readers

Use a finite free network satisfying the preflight estimates in item 1. It has \(k+1\) identical independent copies. Their target occupations and their source occupations refer to single modes. A stationary classical reference is held at the target. Its joint density with the \(k\) auxiliary source signs, relative to normalized trace \(\tau\), is an arbitrary nonnegative diagonal function \(R\), with \(\tau R=1\). Both marginals are trace. The data bit is independent. Other local stock is initially tracial, with any free dynamics separate from the channels and reference. The two inputs have relative densities \((1\pm S_0)R\), where \(S_0\) is the data source sign.

Let \(V\) be any time-independent recipient interaction, of norm \(v\), on the target modes, reference and extra stock, **commuting with the reference signs**. Use physical even fermionic operators. There is no assumption that \(V\) asks for a match or acts gently before the arrival. With \(\mathcal U_s^H(X)=e^{-isH}Xe^{isH}\), define the half trace distance for a uniform unknown date on a length-\(L\) interval,

\[
 D_L=\Big\|L^{-1}\int_0^L\mathcal U_s^{H_0+V}(S_0R)\,ds\Big\|_{1,\tau},
 \qquad \|A\|_{p,\tau}=(\tau|A|^p)^{1/p}.
\]

Shifting the entire interval conjugates the average by one unitary, leaving \(D_L\) unchanged. Any persistent output over the interval is bounded by this global test. For \(L=T_0/4\),

\[
 D_L\ \le\
 C\big[1+v\sqrt{(k+1)\log(2+T_0)}\big]\sqrt{\tau(R^2)/T_0}.
 \tag{1}
\]

### Why a strong reader cannot evade the bound just by acting early

Set \(X_s=\mathcal U_s^{H_0}(S_0R)\), \(W_u=\int_0^u X_s ds\). Expand \(R=\sum_A R_A\prod_{j\in A} S_j\) over subsets of auxiliary source signs, with \(R_A\) diagonal functions of the stationary reference. Orthogonality gives \(\sum_A\tau(R_A^2)=\tau(R^2)\). Each term in \(X_s\) includes the data factor and hence at least one evolving sign. The inner product of evolved signs in one copy is \(|r_{t-s}|^2\), so

\[
 \|W_u\|_{2,\tau}^2\le \tau(R^2)\int_0^u\int_0^u |r_{t-s}|^2\,ds\,dt
 \le C\tau(R^2)T_0,\qquad u\le L.
\]

Let \(E\) erase the target modes by the normalized trace *as an operator projection*, keeping the stationary reference. On a single evolved sign its action is

\[
 E S(u_s)=2c^\dagger(Q u_s)c(Q u_s)-\|Q u_s\|^2,\qquad
 Q=1-|w\rangle\langle w|.
\]

It is the Hilbert–Schmidt orthogonal projection onto the complementary mode algebra, evaluated here only on even operators. For arbitrary vectors \(u,v\) the normalized trace inner product of the centered quadratic expressions on the right is \(|\langle u,v\rangle|^2\), by the anticommutation relations at trace. Thus the projected single-copy inner product equals \(|r_{t-s}-\overline{a_s}a_t|^2\), using \(r_{t-s}=\langle u_s,u_t\rangle\). Distinct subsets remain orthogonal since each projected single sign is traceless. Both scalar inner products lie in \([0,1]\). In a term of degree \(j=1+|A|\) the difference of the two \(j\)-th powers is bounded in modulus by

\[
 j\left(2|r_{t-s}|C^2/T_0^2+C^4/T_0^4\right).
\]

Integrating and using orthogonal projection gives, uniformly for \(u\le L\),

\[
 \|(1-E)W_u\|_{2,\tau}^2
 \le C\tau(R^2)(k+1)\log(2+T_0)/T_0 .
\]

The essential point is that \(EW_u\) commutes with the entire recipient interaction. Its only nontrivial factors there are the stationary diagonal reference functions. Integrating the exact Duhamel identity **before** taking norms yields

\[
 \int_0^L \mathcal U_s^{H_0+V}(S_0R)\,ds
 = W_L-i\int_0^L\mathcal U_y^{H_0+V}\big([V,(1-E)W_{L-y}]\big)\,dy .
\]

The commutator costs at most \(2v\) in normalized Hilbert–Schmidt norm. Divide by \(L\), use \(\|\cdot\|_{1,\tau}\le\|\cdot\|_{2,\tau}\), and obtain (1). Dephasing or resetting any part of the actual dynamics is unnecessary.

### From collision weight to ordinary mutual information

For arbitrary diagonal \(R\), truncate at \(K=T_0/\ell^p\) with \(p\) large enough to dominate the fixed polylogarithmic bounds on \(k\) and \(v\). The light part \(R{\bf1}_{R\le K}\) has squared trace moment at most \(K\), so its contribution is \(o(1)\) by (1), whose proof does not require normalized marginals. The heavy part contributes at most its mass \(m_*=\tau(R{\bf1}_{R>K})\) by trace-norm contraction. Thus \(m_*\ge D_L-o(1)\). As both marginals are uniform, the mutual information in bits is

\[
 I=\tau(R\log_2R)\ge m_*\log_2 K-1/(e\ln 2)
   \ge (D_L-o(1))\log_2 T_0 .
\]

The last inequality uses \(x\log_2 x\ge -1/(e\ln 2)\) and \(0\le D_L\le1\). In the construction \(R=\prod_{j=1}^k(1+R_j S_j)\), so \(I=k\). The output gives \(D_L\to1\) on the common interval. This proves sharp leading cost within the stated class.

## What this leaves open

The receiver is spatially local at one destination but uses a many-body threshold interaction on a growing number of modes. It has no demonstrated constant-degree implementation. The references are passive even in the lower bound, and the sender uses a prepared classical correlation. A moving quantum reference, early access to a neighborhood instead of one target mode per channel, a correlated blank, or a redesigned propagation law falls outside that lower bound. The interval is a single hold interval before later recurrences. The protocol does not maintain a timestamp, count indefinitely many arrivals, store a fresh record at each recurrence, or derive a detector from featureless matter.

The standard errors and profile checks in the accompanying Python file are finite audits. A small interacting Hamiltonian there tests an actual always-on gate independently of the comparison proof. Its free two-mode path is a reduced test fixture, so the ring's asymptotic estimates follow from the derivation above.

