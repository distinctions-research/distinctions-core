# Even a perfectly ordered initial sheet loses the signal

Distinctions · Recursion LXV · Independent strengthening of heat.md

## A fixed-parameter obstruction

The hot contact experiment of LXIV has a stronger limitation than diffusion of its effective sign process. Its **actual microscopic quantum dynamics**, at fixed nonzero couplings and fixed positive noise strength, lose all information in the final state in time logarithmic in the number of qubits. This includes a completely ordered initial contact table, an entangled initial state on the full sheet or any other initial state. No choice of defect density is used.

There are F faces and $n=9F$ qubits on an ordinary honeycomb torus, comprising one contact bit per edge and six response qubits per face. Write $X_i,Z_i$ for their individual Pauli matrices. Use the exact hot interaction
$$
 H=-u\sum_y X_y(P_y+Q_y)-(\epsilon/6)\sum_y\sum_{e\in\partial f(y)}X_yX_e T_{ye},
 \qquad
 \dot\rho=-i[H,\rho]+\frac{\gamma}{2}\sum_j(Z_j\rho Z_j-\rho).
$$
Here $P_y,Q_y$ are the products of contact Z on the two opposite-corner routes and $T_{ye}$ is the product on the one avoiding e. We assume $\gamma>0$, $u\epsilon\ne0$ fixed in volume, with ordinary distinct face edges.

**Theorem.** There are $c,C>0$, depending only on these three coefficients and the local incidence bounds, such that for every density matrix on these qubits, all t ≥ 0 and $d=2^n$,
$$
 \boxed{D(\rho_t\Vert I/d)=\ln d-S(\rho_t)\le Cn\,e^{-ct}.}
$$
All logarithms are natural. In particular two arbitrary inputs have final trace distance at most $\min(1,\sqrt{2Cn}\,e^{-ct/2})$ by the trace distance bound from relative entropy. This rules out ballistic final access on sheets polynomial in the propagation time, even at global readout. More generally it applies when $\ln n=o(t)$. It does not bound a monitor which kept earlier outputs, the noise records themselves or a different generator. The estimate is uniform in volume, not in the three coefficients as they approach zero or infinity.

The proof below uses the free motion of the dephasing axes over a *short* interval. The interval and the observables in the proof do not appear in the dynamics. A logarithmic Sobolev estimate for the immediate dissipation alone would fail, since the noise fixes every classical table.

## 1. Two elementary entropy estimates

Use ordinary unnormalized matrix trace and Hilbert–Schmidt norm. Define
$$
 g_\rho(V)=\|[\sqrt\rho,V]\|_2^2,\quad
 Z(\rho)=\sum_j g_\rho(Z_j),\quad
 G(\rho)=Z(\rho)+\sum_jg_\rho(X_j),\quad D(\rho)=D(\rho\Vert I/d).
$$
For a Hermitian unitary V, $0\le g_\rho(V)=2-2\operatorname{Tr}\sqrt\rho V\sqrt\rho V\le2$, so $G\le4n$. For positive definite initial ρ,
$$
 -\frac{d}{dt}D(\rho_t)=\frac{\gamma}{2}\sum_j D(Z_j\rho_t Z_j\Vert\rho_t)\ge\frac{\gamma}{2} Z(\rho_t).
$$
The Hamiltonian derivative vanishes by cyclicity. To check the inequality diagonalize the two states separately. Their eigenvalues multiplied by the squared overlaps of the two bases give two classical joint distributions. Their relative entropy is the quantum relative entropy and their square-root overlap is $\operatorname{Tr}\sqrt\rho\sqrt\sigma$. Apply $-\ln x\ge 2(1-\sqrt{x})$. For arbitrary states all statements below follow by first adding a positive tracial admixture, which evolves linearly as the same admixture at every date, and taking it to zero.

We also need a volume-independent estimate
$$
 D(\rho)\le t_*G(\rho),\qquad t_*=\tfrac12\ln3.
$$
Here is a derivation. Use the normalized trace τ, let $f=\sqrt{d\rho}$, and let N give a Pauli word its total binary degree. Each site has a bit for X and one for Z, so a Y costs two. Paulis are an orthonormal basis in normalized trace and
$$
 \tau(f^2)=1,\quad \tau(f^2\ln f^2)=D(\rho),\quad 4\tau(f Nf)=G(\rho).
$$

For complex Pauli coefficients $a_w$, consider $f_z=e^{-zt_* N}f$ on the strip $0\le\operatorname{Re} z\le1$, with normalized Schatten norms. The left boundary has norm two equal to one. On the right boundary expand $\tau((f_z^*f_z)^2)$. A nonzero trace requires that the four binary words sum to zero. Taking absolute values bounds this by the fourth moment on independent fair signs of the ordinary real polynomial with coefficients $3^{-|w|/2}|a_w|$. That moment is at most $(\sum_w |a_w|^2)^2=1$. For the last inequality write the damped polynomial as $A+xB/\sqrt3$ in its last sign. Averaging its fourth power in x gives $A^4+2A^2B^2+B^4/9$. Cauchy and induction on the number of signs give the result.

Interpolation yields $\|f_\theta\|_{p(\theta)}\le1$ with $1/p(\theta)=1/2-\theta/4$. For detail, at a chosen θ take a norming dual matrix of normalized Schatten norm one at conjugate exponent q. In the scalar trace pairing keep its two singular vector bases fixed and replace each positive singular value a by $a^{q(1/2+z/4)}$, leaving zeros fixed. At θ it is unchanged. The dual norms on the left and right boundaries are respectively two and four thirds with value one. Hölder and the scalar three-lines inequality prove the claimed interpolation. Differentiation at zero uses $p'(0)=1$. It gives $0\ge D(\rho)/4-t_*\,\tau(fNf)$, as required.

One final fact is convexity of $g_\rho(V)$ in ρ for Hermitian unitary V. To see it, write $\operatorname{Tr}\sqrt\rho\sqrt\sigma$ as the quadratic form at the identity of $\sqrt{L_\rho R_\sigma}$, where L and R are commuting left and right multiplications on matrix space. For positive definite operators this square root equals
$$
 \frac1\pi\int_0^\infty t^{-1/2}(L_\rho^{-1}+tR_\sigma^{-1})^{-1}\,dt.
$$
This follows on joint eigenvectors by scalar integration. Each inverse in parentheses, viewed as a quadratic form at v, is the infimum over $v=a+b$ of $\langle a,L_\rho a\rangle+t^{-1}\langle b,R_\sigma b\rangle$. It is jointly concave. Take $\sigma=V\rho V$ and extend by continuity. This proves the convexity needed below without an assumption of a classical initial state.

## 2. A first derivative makes the hidden coordinates accessible

Put $K_i=-i[H,Z_i]$. There is a fixed constant $C_0$ such that
$$
 G(\rho)\le C_0\sum_i\big(g_\rho(Z_i)+g_\rho(K_i)\big).
 \tag{1}
$$
For any operator V write $a(V)=\sqrt{g_\rho(V)}$. It is a seminorm and satisfies
$a(AB)\le\|A\|_{\rm op}a(B)+\|B\|_{\rm op}a(A)$.
Products of bounded length and fixed linear combinations therefore preserve estimates by a constant times finitely many input seminorms. All operations here are algebraic witnesses, and are not calls made by the population.

To prove (1), each term of $H$ has a distinct mask of X positions, either y or the pair y,e. For a response y, $iK_y Z_y/2$ is the sum of precisely the terms containing $X_y$. Conjugate by all products of contact Z on its six boundary edges and take the character sums. The constant coefficient extracts $-u X_y(P_y+Q_y)$. The character for e extracts $-(\epsilon/6)X_yX_e T_{ye}$. With products of Z these give both
$$
 X_y(I+B_f),\qquad X_y X_e,\qquad B_f=\prod_{e\in\partial f} Z_e .
$$
Conjugating the first by the second gives $X_y(I-B_f)$. Adding and dividing by two recovers $X_y$, and multiplication gives $X_e$. Each step uses bounded operators on a single face and coefficients bounded at fixed nonzero u and ε. Squaring by Cauchy and summing incurs only a bounded multiplicity since each qubit appears in boundedly many faces. This proves (1).

## 3. Two short-range bounds for rotated dephasing axes

Define $V_i(v)=e^{-iHv}Z_i e^{iHv}$. For small $v\ge0$ there is a constant C independent of volume or ρ such that
$$
 \begin{split}
 \sum_i a(V_i(v)-Z_i-vK_i)^2&\le C v^4 G(\rho),\\
 \sum_i\left(\sum_j a(Z_jV_i(v)Z_j-V_i(v))\right)^2
       &\le C v^2 G(\rho).
 \end{split}
 \tag{2}
$$

For completeness expand H as individual Pauli monomials of size at most p, coefficient bounded by h and incidence at most L per qubit, all finite constants. The interaction graph joining qubits in a common term has bounded degree. An order-r nested commutator starting at i uses at most $\prod_{\ell=0}^{r-1} L(1+p\ell)\le(Lp)^r r!$ nonzero sequences, since a new term must meet the current support. Its Pauli coefficients before normalization are bounded by $(2h)^r$ per sequence. After division by $r!$, the total absolute coefficient is at most $(2hLp)^r$. Each word is supported in the interaction ball of radius r, on at most $1+pr$ sites.

The seminorm of a Pauli word is bounded by the sum over its support of $a(X_j)+a(Z_j)$, since Y is a product up to phase. For the second inequality the sum over all j adds a factor at most $2(1+pr)$, because conjugation only changes a sign on its support. The matrix taking site weights to their sums over radius r balls has both row and column sums bounded by $B^r$ for a fixed B and r ≥ 1. Its Euclidean operator norm is at most that bound. Summing the resulting convergent series in the Euclidean norm over i, starting at r = 2 and r = 1 respectively, proves (2). In particular no unbounded factor from the number of distant sites is hidden in these estimates.

## 4. Compare present gradients with the recent past

Write $G(t),Z(t),D(t)$ for values on the actual state. For $s\le t$ let
$$
 F(s,t)=\sum_i g_{\rho_t}(V_i(t-s)).
$$
The Hamiltonian derivative cancels exactly since the axes rotate with the state. A Lindblad increment with the present dephasing is a mixture of identity and conjugations by $Z_j$ to first order. By convexity the remaining derivative is at most
$$
 \frac{\gamma}{2}\sum_{i,j}
 \big(g_{\rho_t}(Z_j V_i Z_j)-g_{\rho_t}(V_i)\big).
$$
For the positive definite states under consideration the first-order calculation is valid at every time. Use the seminorm triangle inequality with $Z_jV_i Z_j-V_i$, then apply Cauchy and (2). At $v=t-s$ sufficiently small,
$$
 \partial_t F(s,t)\le C\left(v\sqrt{F(s,t)G(t)}+v^2G(t)\right)
 \le C_1 F(s,t)+C_2 v^2G(t).
$$
For a fixed small $\delta>0$, independent of population, integration from s to $t\le s+\delta$ yields
$$
 F(s,t)\le C Z(s)+C\delta^2\int_s^t G(w)\,dw .
 \tag{3}
$$
The constants may be chosen uniformly for δ sufficiently small.

On the other hand integrate F in s at fixed t. For arbitrary vectors A,B the integral of $\|A+vB\|^2$ from zero to δ is bounded below by $c(\delta\|A\|^2+\delta^3\|B\|^2)$. Rescale to the unit interval and use the positive Gram matrix of 1 and v. Apply this to the commutators of $\sqrt{\rho_t}$ with $Z_i,K_i$. The first bound in (2) makes the remainder cost at most $C\delta^5G(t)$ using $\|a+b\|^2\ge\|a\|^2/2-\|b\|^2$. By (1), after decreasing δ if necessary, for $t\ge\delta$ we obtain
$$
 c_0\delta^3 G(t)\le\int_{t-\delta}^t F(s,t)\,ds .
$$
Combining with (3) and the entropy dissipation of section 1 gives
$$
 G(t)\le A\big(D(t-\delta)-D(t)\big)
          +B\int_{t-\delta}^t G(w)\,dw.
 \tag{4}
$$
Here A may scale as $\delta^{-3}$, but B stays bounded as δ decreases. Choose δ small enough for $B\delta<1/3$.

## 5. The sliding estimate gives exponential decay

Let $D_j=D(j\delta)$ and $M_j=\delta^{-1}\int_{j\delta}^{(j+1)\delta}G(t)\,dt$. Integrate (4) over that interval for j ≥ 1, and use monotonicity of D. Absorbing $B\delta M_j$ gives
$$
 M_j\le a(D_{j-1}-D_{j+1})+qM_{j-1},
 \qquad a=A/(1-B\delta),\quad q=B\delta/(1-B\delta)<1/2 .
$$
Also $D_{j+1}\le t_* M_j$ by section 1. Summing from 1 to any finite index shows that $S_0=\sum_{j\ge0}M_j\le Cn$, since $D_0\le n\ln2$ and $M_0\le4n$. Summing instead from $m\ge2$ gives
$$
 (1-q)S_m\le a(D_{m-1}+D_m)+qM_{m-1}
 \le (a t_*+q)(M_{m-2}+M_{m-1}).
$$
Hence $S_m\le K(S_{m-2}-S_m)$ for a fixed finite K, a geometric tail. The inequality for $D_{j+1}$ and monotonicity finish the proof.

## 6. Limits and tests

The drive and the ability to revise contacts are essential to this proof. At zero drive the total product of all Z is conserved. At zero revision all physical Z contacts are frozen. At zero phase damping the experiment is unitary. Sending a coefficient to zero with volume invalidates a uniform use of the constants. In particular the conclusion is consistent with the large separation of clocks in LXIV.

The argument extends without a particular sheet geometry to a uniformly bounded-degree Pauli Hamiltonian with positive independent Z dephasing whenever (1) follows from bounded local algebraic expressions, with uniformly bounded coefficients and multiplicities. It makes no claim that all possible work mechanisms meet that condition. A protected output algebra or a different noise channel can evade it.

The proof uses no auxiliary controller. It bounds the information left in the population at a single final date. Early observation followed by storage elsewhere is a different task. For a tracial background and a small initial write, heat.md supplies a separate explicit rate even in limits where the constants here are unspecified. The companion rapid.py tests the Pauli reconstruction, entropy inequality and the derivative estimate in finite examples. The system-size claim is analytical.
