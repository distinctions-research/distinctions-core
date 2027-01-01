# What two restoring mechanisms contribute to gravity

*Technical supplement · 29 December 2026*

A laboratory has two ways to stiffen its records. Compare the effort of applying both with the efforts of applying each separately. For a large class of local Gaussian models this difference yields a finite Einstein–Hilbert term whose coefficient can be calibrated from flat data. The very same comparison also yields an extensive term. Keeping the entire answer gives a rigorous obstruction to a self-supporting static vacuum.

The calculation starts with a common positive Euclidean kinetic metric in four dimensions. Its static ground-state version can also be built from ordinary quantum oscillators. Neither construction explains the origin of that common metric. We never identify the four-setting difference with the total gravitational action without saying so explicitly. All logarithms are natural. Set \(\hbar=c=1\).

## 1. An operational four-setting cost

At each location let there be \(N\) real record amplitudes. Start with a finite nonnegative real symmetric comparison operator \(L\) on location space, for example a weighted graph Laplacian. A positive definite symmetric matrix \(M\) couples the amplitudes at a location. For two distinct components \(i,j\) write
\[
 M_{ab}=M+a e_i e_i^\top+b e_j e_j^\top,\qquad
 K_{ab}=L\otimes I_N+I\otimes M_{ab}.
\]
The two restoring mechanisms add \(a\phi_i^2/2,b\phi_j^2/2\) at each location. Take \(0\le a\le h,0\le b\le k\) with \(h,k>0\). The dimensionless equilibrium cost of a setting, up to a common constant, is
\[
 \Gamma_{ab}=-\log Z_{ab}=\tfrac12\log\det K_{ab}.
\]
This follows by integration of \(\exp(-\phi^\top K_{ab}\phi/2)\). A quasistatic experiment measures \(\partial_a\Gamma_{ab}=\tfrac12\langle\|\phi_i\|^2\rangle\) and likewise for \(b\). Define
\[
 W=\Gamma_{hk}-\Gamma_{h0}-\Gamma_{0k}+\Gamma_{00}.
\]
This is the change of the work needed to engage one mechanism when the other is already engaged. The work around a closed quasistatic reversible cycle is zero. \(W\) is neither a dissipation rate nor the full cost of running the apparatus.

**Proposition 1.** Take independent Gaussian measurement noises of variances \(1/h,1/k\) per location. In the unmodified ensemble let \(X=\phi_i+\eta_i\) and \(Y=\phi_j+\eta_j\). Then
\[
 W=-I(X;Y)=-\tfrac12\operatorname{Tr}F(L).
\]
For \(C(\lambda)=(\lambda I+M)^{-1}\),
\[
 \begin{aligned}
 F(\lambda)
 &=-\log\left(1-\frac{C_{ij}^2}{(C_{ii}+1/h)(C_{jj}+1/k)}\right)\\
 &=\int_0^h\int_0^k
       [(\lambda I+M_{ab})^{-1}]_{ij}^{\,2}\,db\,da .
 \end{aligned}
\]

*Proof.* The density at zero of the pair of noisy observations is a constant times \(Z_{hk}/Z_{00}\). The two separate densities at zero are the corresponding one-setting ratios. Their normalization factors cancel. For a centered Gaussian the log of this joint-to-product density ratio at zero is its mutual information, by the determinant formula. Diagonalizing \(L\) gives the first expression for \(F\). Alternatively the mixed derivative of \(\log\det(\lambda I+M_{ab})\) is minus the displayed square. Integrate twice. The first argument also applies to arbitrary finite joint Gaussian precision matrices and independent positive readout noises. No spectral separability is needed for that identity. \(\square\)

With just two components and
\[
 M=\begin{pmatrix}u&-w\\-w&u\end{pmatrix},\qquad 0<w<u,
 \qquad D_{ab}=(\lambda+u+a)(\lambda+u+b)-w^2 ,
\]
we have \(F=-\log(1-hkw^2/(D_{h0}D_{0k}))\). At large \(\lambda\), \(F\sim hkw^2\lambda^{-4}\). Separate determinants need ultraviolet control. This connected observable has a convergent four-dimensional continuum limit for the specified kinetic operator. The two mechanisms being distinct matters. Pinning the same component twice generally gives order \(\lambda^{-2}\), which is marginally divergent in dimension four.

## 2. From internal paths to a positive spectral mixture

For the rest of the main argument suppose \(M_{rs}\le0\) for \(r\ne s\), with \(i,j\) joined by a path of nonzero couplings. Let \(r\) be their shortest graph distance. Put
\[
 m_-^2=\lambda_{\min}(M),\qquad m_+^2=\lambda_{\max}(M_{hk}).
\]
The off-diagonal sign is a physical restriction on the internal interactions. It rules out competing path signs. The information identity itself requires no such restriction.

**Lemma 2.** \(F\) is a positive mixture of the functions \((\lambda+\Omega)^{-p}\) with
\[
 2r+2\le p\le 2N,\qquad m_-^2\le\Omega\le m_+^2.
\]
In particular it is strictly decreasing, and \(F(\lambda)=\int_0^\infty e^{-t\lambda}\,\nu(dt)\) with positive measure having finite moments of every nonnegative order as well as orders \(-1,-2\).

*Proof.* Set \(D=\lambda I+M_{ab}\). For a current subset \(S\) including \(i,j\), block elimination gives
\[
 (D_S^{-1})_{ij}
 =(D_S^{-1})_{ii}\sum_{l\in S\setminus\{i\}}(-M_{il})
                   (D_{S\setminus\{i\}}^{-1})_{lj}.
\]
At \(j\) terminate with the corresponding diagonal inverse. This finite recursion visits only simple paths from \(i\) to \(j\). Each diagonal inverse is a positive weighted sum of \((\lambda+\mu)^{-1}\) by the spectral theorem. All the principal-submatrix eigenvalues \(\mu\) obey the stated bounds by the Rayleigh quotient. Each path contributes one factor per vertex. Squaring pairs two paths. For any \(p\) factors use
\[
 \prod_{l=1}^p (\lambda+\mu_l)^{-1}
 = (p-1)!\int_{\Delta_{p-1}}
          (\lambda+\theta\cdot\mu)^{-p}\,d\theta ,
\]
where the coordinate simplex has volume \(1/(p-1)!\). This follows by multiplying Laplace integrals and separating their sum and proportions. Finally integrate over \(a,b\). The inverse Laplace density for one power is \(t^{p-1}e^{-t\Omega}/(p-1)!\), proving all the assertions. \(\square\)

The Laplace variable \(t\) is an integration device. The restoring apparatus needs no sweep of an external diffusion clock. The lemma also supplies an interpretation of spectral locality. A long path through the internal network suppresses high-frequency contributions before any ultraviolet subtraction.

## 3. The measurable curvature coefficient

Pass to a closed smooth Riemannian four-manifold, \(L=-\Delta_g\), with positive scalar curvature on the round sphere. This is an independent input. The continuum comparisons below are defined by limits of finite mode projections. They do not require pointwise values of an unsmoothed Gaussian field. A partial reduction of that input is available. Given the local calibrated principal symbol \(g^{ij}p_i p_j\), formal self-adjointness with respect to \(dV_g\) and real scalar coefficients, a second-order comparison operator differs from \(-\Delta_g\) only by multiplication. To see this, its first-order difference changes sign under the formal adjoint. If the kinetic comparison preserves constant readings, the remaining multiplication vanishes. This requirement concerns \(L\) before the mass matrix and the restoring controls are applied.

Define
\[
 A_1=\int_0^\infty F(\lambda)d\lambda=\int t^{-1}\nu(dt),
 \qquad A_0=\int_0^\infty\lambda F(\lambda)d\lambda=\int t^{-2}\nu(dt).
\]
For the enlarged metric \(g_\ell=\ell^2g\), put \(V=\int dV_g\), \(\mathcal R=\int R_g dV_g\), and
\[
 \mathcal B=\int\frac{5R^2-2|\mathrm{Ric}|^2+2|\mathrm{Riem}|^2}{360}\,dV_g.
\]
The scalar heat trace gives
\[
 \boxed{\displaystyle
 -W[g_\ell]=\frac{1}{32\pi^2}
  \left(A_0\ell^4 V+\frac{A_1}{6}\ell^2\mathcal R+
        F(0)\mathcal B\right)+O(\ell^{-2}).}
\]
Indeed the scalar heat trace at \(s=t/\ell^2\) is \((4\pi s)^{-2}(V+s\mathcal R/6+s^2\mathcal B)+O(s)\). The remainder bound extends to all \(s>0\) after increasing its constant, since the heat trace is bounded above for \(s\ge1\). Integrate against \(\nu/2\). This large-scale statement is a controlled asymptotic of the cost. For variations one may use the differentiable heat expansion along a smooth compact family of metrics, or vary only the displayed local truncation. No inference about arbitrary rapidly varying metrics follows.

In flat space restrict the comparison test to \(d\) free momentum directions and the zero mode in the others, with normalized spectator modes. The information density per unit \(d\)-volume is
\[
 i_d=\frac12\int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}F(|p|^2).
\]
This gives \(i_4=A_0/(32\pi^2)\) and \(i_2=A_1/(8\pi)\). Thus
\[
 W=-i_4\int dV-\frac{i_2}{24\pi}\int R\,dV+\text{higher derivative terms}.
\]
The two-dimensional calibration is a restriction in momentum space. Identifying it with spatial entanglement would require additional physical input. No individual coupling, diffusion time or measured curvature appears in the calibration formula. For flat quantum oscillators the equal-time vacuum covariance is \(C_{\rm vac}(\mathbf p)=\tfrac12(|\mathbf p|^2I+M)^{-1/2}\). Consequently the matrix needed to compute the restricted Euclidean comparison is \(C=4C_{\rm vac}^2\) at \(\lambda=|\mathbf p|^2\), accessible if all equal-time covariance entries can be calibrated. This is distinct from measuring the mutual information of the equal-time vacuum itself.

Matching the Euclidean convention \(-\int (R-2\Lambda)dV/(16\pi G)\) gives the *contribution*
\[
 \boxed{\displaystyle
 G_{\rm mix}^{-1}=\frac{A_1}{12\pi}=\frac23 i_2,\qquad
 \Lambda_{\rm mix}=-\frac{3A_0}{A_1}.}
\]
The second equality for \(\Lambda\) treats the mixed terms as the entire two-derivative answer. When several actions are added it is the coefficients of \(V,\mathcal R\) that add. These definitions do not make a flat Gaussian apparatus gravitate.

An independent geometric check is available for a regular scalar cone of angle \(2\pi\alpha\) times a flat plane. With the Friedrichs extension and the extensive plane contribution subtracted, the heat trace on the cone has excess \((\alpha^{-1}-\alpha)/12\). Therefore the excess of \(-W\) per transverse area is \((\alpha^{-1}-\alpha)i_2/12\). Applying \(1-\alpha\partial_\alpha\) at \(\alpha=1\) gives \(i_2/6=1/(4G_{\rm mix})\). This is a replica response of a differential cost. Its relation to physical entropy depends on the ensemble. The spectral coefficient relationship is familiar in induced-gravity work, especially Nesterov and Solodukhin, equations 4.3–4.5. The four-setting experiment makes the coefficient finite and supplies a way to calibrate it.


## 4. What prevents the induced term from supporting its own world?

**Theorem 3.** For the internal networks of Lemma 2,
\[
 \frac{m_-^2}{2N-2}\le \frac{|\Lambda_{\rm mix}|}{3}
       =\frac{A_0}{A_1}\le \frac{m_+^2}{2r},
 \qquad A_1^2\le F(0)A_0.
\]
For a single power \((\lambda+\Omega)^{-p}\), the ratio of moments is \(\Omega/(p-2)\) by elementary integration. For a positive mixture the ratio is an average weighted by the contribution to \(A_1\). This proves the bounds. Cauchy–Schwarz under \(\nu\) proves the last inequality. Both path constants are attained as limits on a chain of \(N=r+1\) sites by letting the couplings and pins approach zero while all diagonal mass squares approach one positive value. In that limit the information itself becomes small.

For two components the putative vacuum curvature scale is at least \(3m_-^2/2\) in magnitude. This gives no small-curvature limit compared with the lightest mass. Increasing the number of internal components can weaken that bound. The moment inequality still gives \(|\Lambda_{\rm mix}|F(0)/A_1\ge3\). This compares coefficients only. Some curvature-squared variations vanish on Einstein backgrounds. One should test the full functional before concluding that there is or is not a solution.

**Theorem 4.** For any such connected network, the unmodified mixed cost alone has no unconstrained stationary metric on any closed Riemannian four-manifold.

*Proof.* Let \(\lambda_n\) be all the eigenvalues of \(L\), including multiplicity. At every scale
\[
 \frac{d W[g_\ell]}{d\log\ell}
    =\sum_n \frac{\lambda_n}{\ell^2}
             F'\left(\frac{\lambda_n}{\ell^2}\right)<0 .
\]
Zero modes drop out. All other terms are strictly negative by Lemma 2. Differentiation is valid by the power bound with \(p\ge4\) and four-dimensional spectral counting. Thus the uniform rescaling direction already rules out stationarity. \(\square\)

This result uses neither an expansion nor an assumed Einstein equation. Positive sums of these connected costs have the same obstruction. Prescribing a total volume, adding a background stress, changing the signs of sectors or constraining which metric components can vary changes the question.

## 5. A ground-state check in a static universe

Let \(ds^2=-n(x)^2dt^2+g_{ij}(x)dx^idx^j\) with a smooth positive lapse on a closed spatial three-manifold \(\Sigma\). Use the common scalar kinetic term and the same restoring mechanisms. The positive Euclidean frequency operator on \(L^2(\Sigma,n\,dV)\) is
\[
 L_n(\omega)=-n^{-1}\operatorname{div}_g(n\nabla_g)+\omega^2/n^2 .
\]
The static mixed ground energy per unit coordinate time is exactly
\[
 E[n,g]=-\frac12\int_{\mathbb R}\frac{d\omega}{2\pi}
                     \operatorname{Tr} F(L_n(\omega)).
\]

For a finite spatial comparison model, write the kinetic matrix in this Hilbert space as \(B=n^{-2}\), the spatial stiffness as \(D_{ab}\), and the physical squared-frequency matrix as \(B^{-1/2}D_{ab}B^{-1/2}\). The factor \(\det B\) in \(\det(\omega^2 B+D_{ab})\) cancels in the mixed difference. For positive frequencies \(s,t\),
\[
 \int_{\mathbb R}\frac{d\omega}{2\pi}
        \log\frac{\omega^2+s^2}{\omega^2+t^2}=s-t
\]
by differentiation. Applying this identity to the four determinants gives precisely the mixed difference of one-half the sums of the oscillator frequencies. This is a quantum vacuum energy test. It does not substitute the free energy of a noisy classical guard for the Hamiltonian of a quantum field.

For the continuum use increasing Galerkin subspaces dense in the spatial form domain, common to every setting. For each \(\omega\) the eigenvalues of the compressed \(L_n(\omega)\) decrease to the true ones by the min–max principle. The traces of \(F\) increase to the continuum value. The lower bound \(L_n(\omega)\ge L_n(0)+\omega^2/(\max n)^2\), order-three spatial Weyl counting, and \(p\ge4\) ensure an integrable trace. This defines the convergent mixed energy even when each isolated ground energy diverges.

The energy obeys the exact scaling identities
\[
 E[n,g]<0,\qquad E[cn,g]=c E[n,g] \quad(c>0).
\]
The second identity follows by changing the integration frequency. In fact these two statements require no sign rule on the off-diagonal entries. Proposition 1 gives nonnegative \(F\) for any positive definite mass matrix. If \(F\) is not identically zero, the frequency integral is strictly positive before its minus sign, since the rational cross covariance can vanish at only finitely many frequencies of its scalar argument. A stationary local lapse equation for this term alone would require its integrated lapse variation to vanish as well. Return to the sign rule of Lemma 2. Even holding the lapse fixed cannot rescue unrestricted static stationarity. Under \(g\mapsto\ell^2g\) only the gradient part of \(L_n(\omega)\) scales by \(\ell^{-2}\). The constant change of Hilbert norm can be removed unitarily. The trace derivative of the energy is the frequency integral of
\[
 \operatorname{Tr}\left[F'(L_n(\omega))\,\ell^{-2}L_n(0)\right]<0
\]
with \(L_n(0)\) here denoting the original gradient operator and the argument of \(F'\) the rescaled operator. In its eigenbasis each gradient expectation is nonnegative and many are positive. This trace derivative follows by the Laplace representation and cyclicity. The same decay estimate with one extra power from \(F'\) controls the insertion of the gradient. This excludes a static saddle for the differential ground energy with freely variable spatial scale, even if uniform lapse change is just a choice of time unit. It is not a no-go for dynamic or noncompact spacetimes.

A second useful calibration uses \(n=1\) and flat infinite space. Let
\[
 e(s)=-\tfrac12\int\frac{d\omega}{2\pi}F(\omega^2+s)
\]
be the experimentally computed four-setting half-sum of frequencies at spatial squared momentum \(s\). Integrating over one spatial momentum gives
\[
 \int_{\mathbb R}\frac{dp}{2\pi}e(p^2)=-i_2,\qquad
 \frac1{G_{\rm mix}}=-\frac23\int_{\mathbb R}\frac{dp}{2\pi}e(p^2).
\]
Thus in this model a *one-dimensional spectral work test* with the remaining momenta held at zero measures the entire Einstein coefficient. The frequency measurement uses a time standard, but the result is independent of diagonalizing or observing the separate internal paths. The full volume coefficient requires the corresponding three-dimensional integral.

## 6. Repairs and remaining ambiguity

### Constant preservation matters

If the kinetic term is allowed to be \(L_\xi=-\Delta_g+\xi R\), every flat calibration above is unchanged. For sufficiently large scale the full mass-shifted operators remain positive. The heat coefficient of \(R\) becomes \(1/6-\xi\), multiplying \(G_{\rm mix}^{-1}\) by \(1-6\xi\). At \(\xi=1/6\) the leading Einstein term disappears. Thus a flat experiment predicts a gravitational term only if one knows how the register compares in a nonuniform geometry. Scalar constant preservation plus the hypotheses of §3 gave one sufficient reason. A different kinetic measure or an additional preferred direction can also change the result.

### A cancellation that retains curvature

Suppose the closed four-manifold is spin. Use four copies of the real scalar network and one four-component Dirac field per internal component with positive flavor mass matrix \(M_{ab}^{1/2}\) at each setting. Take the real part of the Euclidean fermion determinant, with opposite statistical sign to the bosons. Since the constant flavor masses commute with the kinetic operator, its squared magnitude involves the spin Laplacian \(D^2=\nabla^*\nabla+R/4\) shifted by \(M_{ab}\). The mixed functional is
\[
 W_{\rm pair}=-\tfrac12\left(4\operatorname{Tr}F(-\Delta)
                                -\operatorname{Tr}_{\rm spin}F(D^2)\right).
\]
The volume coefficient cancels. The traced spin coefficient at first order is \(4(R/6-R/4)=-R/3\), so the net scalar coefficient is \(4R/6+R/3=R\). Thus
\[
 W_{\rm pair}[g_\ell]=-\frac{A_1\ell^2}{32\pi^2}\mathcal R+O(1),
 \qquad G_{\rm pair}^{-1}=\frac{A_1}{2\pi}.
\]
The paired response has a leading Einstein term and no extensive term. The equality of spectra and the four-to-one multiplicity are extra hypotheses, and the Dirac mass settings require a coordinated change in flavor space. No claim about naturally selected field content follows. Matching removes one obstruction. Higher derivative terms remain.

For example on a closed manifold with \(R\ge0\), the spin heat trace is at most four times the scalar trace. In the heat kernel representation by closed Brownian paths, parallel transport around a loop is unitary with real traced part at most four, multiplied by \(\exp(-\int R/4)\le1\). The inequality is strict if \(R>0\) on any open set. Integrating against \(\nu\) gives \(W_{\rm pair}\le0\), strictly so in the latter case. Cancellation of the flat volume term does not cancel every finite-size or curvature response.

### The missing physical identification

Only a common kinetic sector was used. Locality and positivity give a finite differential energy and an explicit coefficient. Neither the identity \(W=-I\) nor the conservation of the total apparatus energy singles out \(W\) as the action varied by the world. Adding any setting-independent functional of the background changes no four-setting comparison. Even access to the whole difference at every geometry does not detect this freedom.

If a Lorentzian action with corresponding leading coefficients exists, all metric variations are dynamical and the remaining sectors couple through that same metric, varying the local truncation gives
\[
 G_{\mu\nu}+\Lambda_{\rm mix}g_{\mu\nu}=8\pi G_{\rm mix}T_{\mu\nu}
\]
up to higher-order terms, with convention \(T_{\mu\nu}=-2(\sqrt{-g})^{-1}\delta S_{\rm other}/\delta g^{\mu\nu}\). This last step imports a dynamical principle. The static oscillator calculation justifies a ground-energy comparison, not a Lorentzian evolution law for the background. The distinction is especially important because retaining the whole scalar difference forbids the very compact static vacuum one might infer by truncating it.


## 7. Independent checks

Run the accompanying Python program with NumPy, SciPy and SymPy. It performs symbolic identities, finite matrix checks on 30 positive networks, direct integral tests of the moment bounds and a comparison against sums of quantum zero-point frequencies. For the two-component example with \((u,w,h,k)=(1.5,0.6,1.9,0.7)\) it obtains
\[
 A_1=0.02092491055,\quad A_0=0.01967737622,\quad
 G_{\rm mix}^{-1}=0.00055505049,\quad\Lambda_{\rm mix}=-2.82114127.
\]

For a separate check, the round four-sphere of radius \(\ell\) has scalar eigenvalues \(l(l+3)/\ell^2\) with multiplicity \((2l+3)(l+1)(l+2)/6\), and squared Dirac eigenvalues \((l+2)^2/\ell^2\) with multiplicity \(8\binom{l+3}{3}\). Here \(l=0,1,\ldots\). Summing each spectrum independently, let \(I=-W\) and \(I_{\rm pair}=-W_{\rm pair}\). The predictions are
\[
 12I=A_0\ell^4+2A_1\ell^2+\frac{29}{15}F(0)+O(\ell^{-2}),
 \qquad I_{\rm pair}=A_1\ell^2+O(1).
\]

| Radius | \((12I-A_0\ell^4)/(2\ell^2)\) | \(I_{\rm pair}/\ell^2\) |
| ---: | ---: | ---: |
| 4 | 0.02323935 | 0.02233153 |
| 8 | 0.02146491 | 0.02125136 |
| 16 | 0.02105766 | 0.02100506 |
| 32 | 0.02095796 | 0.02094486 |
| 64 | 0.02093316 | 0.02092989 |

The target in both columns is \(0.02092491\). The script uses 120,000 harmonics per series and floating-point arithmetic. This is an independent spectrum test, not a formal error certificate.

## 8. Sources and scope of the argument

- Visser on Sakharov’s induced gravity discusses the assumptions behind induced couplings and the difference between predictions for absolute values and finite differences.
- Nesterov and Solodukhin, Gravitational effective action and entanglement entropy in UV modified theories, especially §§3–4, give the spectral dimension reduction behind the Newton coefficient and the cone response. Fursaev and Miele, Cones, spins and heat kernels treat the singular heat coefficients.
- Vassilevich, Heat kernel expansion, §§3–4, provides the operator conventions and local coefficients. Frolov and Fursaev on induced gravity explain the distinction between different entropy notions with nonminimal couplings.
- Giscard and collaborators, Gaussian inference by path sums develop the finite path expansion for inverse matrices. Section 2 uses its scalar elimination form and extracts bounds specific to the restoring experiment.
- Güneysu on vector bundle semigroups supplies the heat domination method. Camporesi and Higuchi on the Dirac spectrum derive the spherical spinor modes.

The underlying heat coefficients, determinant methods, spin sum rules and cone relationship are established techniques. The aim here is to make them answer a concrete question about observable restoring costs, with explicit counterexamples to the step from such costs to gravitational dynamics. No priority claim is intended.

