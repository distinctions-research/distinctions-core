# Which load can a local clock feel?

Continuum and symplectic appendix · 29 December 2026

## Findings

A rule about stopped readings can force a universal response to a **uniform** command, even when the readings are all relational. Spatial locality and Hamiltonian reciprocity do the work. To get a **pointwise** reaction one must also determine how the apparatus responds to differences between neighboring settings. In a three-dimensional class there is an exact classification of what the uniform test misses. A small set of tests on the pressure felt by the markers removes that ambiguity.

There is a separate obstruction if the control itself is to be counted. A translation of a gravitating scalar handle cannot have a nonzero constant fractional response to every smearing of the very same normal generator while keeping the spatial metric fixed. The obstruction is a Jacobi identity. A multiplier, a material handle carrying a gradient current, and a handle that changes the spatial standard are physically different possibilities.

The results below concern smooth local Hamiltonians. None supplies a reason that mere survival must guarantee the stopped-reading tests, a smooth canonical description, or sufficient preparations. Each assumption is stated at the point of use.

## 1. Setting

Work on an oriented spatial patch in three dimensions. Use compactly supported variations and test functions with buffers. A uniform setting can mean a plateau covering the observation region. All statements about functional derivatives are local. We use smooth finite-jet functions, with identities on a connected open set of compatible field jets. This means local field values and derivatives can be varied before imposing any charge equation. We return to the importance of this assumption in Section 9.

Let \(h\) be a positive metric, \(\mu=\sqrt{\det h}\), \(\pi\) its conjugate momentum density, and \(X=\operatorname{Ric}(h)-R(h)h/2\). Scalar fields \(s^A\) have conjugate densities \(\Pi_A\), and \(r_A=ds^A,\ u_A=\Pi_A/\mu,\ t_A=|r_A|^2/2\). They include four references \(T,y^1,y^2,y^3\). The matrix \(R_y\) with rows \(dy^a\) is invertible and the rate of \(T\) at fixed rod address under the live generator is nonzero. Additional canonical fields can include the means of supplying and controlling a measurement. All canonical variables are included in statements about the full system.

Write the live generator as \(G=\int\mathcal H\,d^3x\). One sufficient regularity hypothesis for the first theorem is
\[
 \mathcal H=\mathcal H_{\rm rest}
       +\mu\sum_{A=0}^3 E_A(u_A,t_A),\qquad E_{A,t}>0,             \tag{1}
\]
where the four displayed channels are the references. Terms in the rest may depend on their values without additional derivative dependence on them, and may contain arbitrary other fields. What is actually used is that the Hessian in the four momentum directions is algebraic, the mixed reference block is at most first order, and the principal spatial block in their configurations is diagonal with matrices
\[
 M_A^{ij}=\mu\big(E_{A,t} h^{ij}+E_{A,tt} r_A^i r_A^j\big).
                                                                    \tag{2}
\]
A common positive factor depending just on configuration values is harmless. Section 3 gives a more general criterion. No prescription for the contact \(K\) is made in the first theorem, apart from being a local Hamiltonian.

For any generator \(J\), write \(X_J F=\{F,J\}\) with the usual canonical signs. The spatial momentum map \(D[\xi]=\int \xi^i\mathcal D_i\,d^3x\) for a fixed vector field \(\xi\) is defined by integrating each canonical momentum against the Lie derivative of its configuration. For the metric and scalars this gives
\[
 \mathcal D_i=-2\mu\nabla_j(\pi^j{}_i/\mu)+\sum_A\Pi_A r_{Ai}.   \tag{3}
\]
Other sectors contribute by the same rule. Integration by parts gives \(X_{D[\xi]}z=\mathcal L_\xi z\) on every canonical field \(z\), including densities. This is a kinematic fact about spatial labels. No brackets of normal advances have been assumed.

## 2. Stopped readings in a material frame

Read components of all the other fields, tensors and densities in the \(y\) chart, including the reference momentum densities. A moving spatial coordinate is never itself counted as a reading. The variation of an object \(z\) at fixed material address is the pullback of
\[
 X_J z-\mathcal L_{b_J}z,\qquad b_J=R_y^{-1}X_J y .
\]
The statement for a density includes the Jacobian variation. Denote the complete list of numerical readings at an address by \(O\), including \(T\).

Assume only that every real linear combination of the readings stopped by \(G\) at that address is stopped by the uniform contact \(K\) there. It suffices to use the one-parameter comparisons \(O_i-\alpha T\). The test asks whether a derivative is zero. It tolerates arbitrary changes of nonzero units of time, and can be posed with a material time reference on the live motion.

At a fixed state, take \(\alpha=X_G O_i/X_G T\) in this comparison, using the address readings. All derivatives under \(K\) are therefore proportional to those under \(G\), with the same number
\(\lambda=(X_K T)_y/(X_G T)_y\) at that point. The subscript means a fixed rod address. This gain could initially be a function of the local state and its derivatives. The question is what a spatially varying gain would do to canonical reciprocity.

**Theorem A.** On the branch just described, the gain is constant. If both uniform generators are spatially invariant, then under either regularity condition of Section 4 the full functional derivative of \(K-\lambda G\) vanishes. A nonzero gain must be checked separately. This conclusion includes controller degrees of freedom exactly when their rates too are resolved by the tests or by equivalent observations.

## 3. Why the gain is constant

The proof uses only the symmetry of a second variation and variations supported on the four reference pairs. For these pairs put \(g_A=\delta G/\delta s^A\), \(e_A=\delta G/\delta\Pi_A\), \(P=(\Pi_A)_{A=0}^3\). Use \(R\) with four rows \(r_A\). Then \([e\ \ R]\) is invertible, by the two assumptions on the clock and rods. Let \(\xi=b_K-\lambda b_G\). The stopped-reading condition on configurations and momentum densities gives
\[
 \begin{aligned}
 X_K s^A&=\lambda X_G s^A+\xi^i r_{Ai},\\
 X_K\Pi_A&=\lambda X_G\Pi_A+\mathcal L_\xi\Pi_A+
                           \Pi_A\, b_G^i\partial_i\lambda .
 \end{aligned}                                                    \tag{4}
\]
The last term is essential. Multiplication by a varying \(\lambda\) does not commute with the Lie derivative of a density. For variations restricted to the four pairs, the differential of the Hamiltonian can thus be written
\[
 dK(\delta)=\int\left[
 \lambda (g\cdot\delta s+e\cdot\delta P)
 +\xi^i\delta\mathcal D_i
 -(b_G\cdot d\lambda)P\cdot\delta s\right]d^3x.                  \tag{5}
\]
Here \(d\lambda\) in the last term denotes spatial differentiation, while \(dK\) is the differential on field space. Equation (5) follows from \(\dot q\,\delta p-\dot p\,\delta q\) and the momentum map. In evaluating the second term one holds the vector at that state fixed.

Choose a smooth four-vector of amplitudes \(c(x)\) satisfying \(P\cdot c=0\). Choose a second four-vector \(d_*(x)\) by
\[
 [e\ \ R]^\top d_*=
       (-g\cdot c,\,-P\cdot\partial_1c,\,-P\cdot\partial_2c,
                           \,-P\cdot\partial_3c)^\top .
\]
For a test function \(f\), use the variation \(V_f=(c f,d_* f)\). It has three useful properties pointwise,
\[
 g\cdot\delta s+e\cdot\delta P=0,\qquad
 \delta\mathcal D=0,\qquad P\cdot\delta s=0 .
\]
In the middle identity the term multiplying \(df\) is zero by the choice of \(c\). Construct these vectors at the state of interest and hold their numerical components fixed when taking the second variations there.

Take the antisymmetric derivative of (5) on \(V_f,V_k\). All variations of the three displayed coefficients in (5) disappear by these properties. The second variation of \(\mathcal D_i\) is symmetric and the antisymmetric variation of \(P\cdot\delta s\) vanishes because the two variations have the same polarization. Let \(L_c\) be the scalar second-variation operator of \(G\) restricted to this polarization. It is formally self-adjoint, meaning \(\int f L_c k=\int k L_c f\). We have proved
\[
 \int\lambda(f L_c k-k L_c f)\,d^3x=0\qquad\text{for all } f,k .
\]
Hence \(L_c\) commutes with multiplication by \(\lambda\). The principal term of \(L_c\) is \(-\partial_i(M_c^{ij}\partial_j)\) with
\(M_c=\sum_A(c^A)^2 M_A\). The first-order coefficient of the commutator is \(-2 M_c^{ij}\partial_i\lambda\). Therefore
\[
 M_c\,d\lambda=0\qquad\text{for every }c\perp P .                \tag{6}
\]

On the dense open subset with nonzero reference momenta, take the polarization supported on \(A,B\) with entries \(\Pi_B,-\Pi_A\). Equation (6) gives
\[
 (M_A/\Pi_A^2+M_B/\Pi_B^2)d\lambda=0.
\]
Adding the equations for pairs \(A,B\) and \(A,C\) and subtracting that for \(B,C\) proves \(M_A d\lambda=0\) separately. Each \(M_A\) has strictly positive transverse eigenvalues. Its kernel, if present, is along \(r_A\). Two independent rod gradients therefore force \(d\lambda=0\), with extension by smoothness to the rest of the open branch.

This calculation also applies to more general mixed reference Hamiltonians if the common kernel of their projected principal matrices \(M_c\), \(P\cdot c=0\), is zero. A single positive definite projected matrix suffices. The argument works for any finite differential order of \(K\).

Finally, \(\lambda\) is a finite-jet function because the Hamiltonians are local and the clock denominator is nonzero. A finite-jet function with all spatial total derivatives zero on open compatible jets is constant. In local field coordinates, vary the free highest derivatives one order above its arguments, remove that order of dependence, and repeat to order zero. Spatial derivatives at fixed fields then vanish too. This proves constancy on a connected branch. A nonlocal functional such as \(K=F(G)\) can instead have a gain \(F'(G)\) depending on the entire preparation.

## 4. Can a spatial relabeling hide extra contact?

With constant \(\lambda\), the relational statement extends to every field as
\(X_{K-\lambda G}z=\mathcal L_\xi z\). Thus, writing \(R_*=K-\lambda G\),
\[
 dR_*=\int \xi^i\,\delta\mathcal D_i\,d^3x .                    \tag{7}
\]
The rods make it possible to replace the three momenta \(\Pi_a\) by \(\mathcal D_i\) as independent field coordinates. Equation (3) solves for them algebraically, including the remaining sectors on its right. The substitution and its inverse are local differential substitutions on smooth fields. In these coordinates (7) has zero derivative in all directions at fixed \(\mathcal D\). Therefore its remaining variational derivative \(\xi=\delta R_*/\delta\mathcal D\) depends locally only on \(\mathcal D\) and its derivatives. One can see this directly by interchanging a variation at fixed \(\mathcal D\) with an arbitrary variation of \(\mathcal D\) in (7), and using arbitrary test functions.

Either of two conditions eliminates this residual.

1. **Undifferentiated momenta.** If the two densities have no spatial derivatives of momenta, \(\xi=R_y^{-1}(X_K y-\lambda X_G y)\) contains no derivatives of \(\pi\). At fixed other jets vary the first and higher derivatives of \(\pi\). The divergence of a symmetric tensor can realize arbitrary local jets of a vector, already by independent integrations of its diagonal entries in a chart at the principal order. Lower orders are then handled successively. Hence \(\xi\) is independent of all jets of \(\mathcal D\). It is a prescribed spatial vector. Spatial invariance of \(R_*\) implies \(D[[v,\xi]]=0\) for every fixed compactly supported vector \(v\). Since \(\mathcal D\) varies freely, \([v,\xi]=0\) for all such \(v\), giving \(\xi=0\).
2. **Smoothness through zero charge.** Allow derivatives of momenta, but assume the natural differential law for \(\xi\) depends smoothly on jets of \(\mathcal D\) through zero and along the dilations below. With no other background structure, the pullback by a local dilation \(x\mapsto t x\) at its fixed point multiplies the \(j\)-th derivatives of a covector density by \(t^{4+j}\) in three dimensions. A vector there transforms by \(t^{-1}\). Smoothness as \(t\to0^+\) forces \(\xi=0\). This uses the same local expression under the changes of frame, with no extra coordinate-dependent load.

This completes Theorem A. An arbitrary functional constant on each connected component can remain. The conclusion is local and concerns functional derivatives. It does not normalize a reference energy or classify boundary actions.

### A separate vector control

Suppose that a vector setting \(b\) of a physical latch can be held fixed, with an infinitesimal contact linear in that setting, \(S[b]=\int b^i\Sigma_i\,d^3x\). Derivatives of the setting in a local linear interaction can be transferred to \(\Sigma\) by integration by parts. Assume spatial covariance under simultaneous transformation of data and setting. If every relational reading is unchanged to first order under \(S[b]\) for every fixed test profile \(b\), (7) holds for \(S[b]\) with some displacement depending on \(b\). At fixed \(\mathcal D\), the variation of \(S[b]\) vanishes for every \(b\). Hence \(\Sigma\) itself depends only on \(\mathcal D\) and its jets.

Assume this natural law is smooth through zero and admits the same dilations as above. The output is now a covector density of weight one. At a point its law satisfies
\[
 \Sigma(t^4\mathcal D,t^5\partial\mathcal D,\ldots)=
                 t^4\Sigma(\mathcal D,\partial\mathcal D,\ldots).
\]
Expand at the origin, divide by \(t^4\) and let \(t\downarrow0\). Only a constant linear map on the undifferentiated \(\mathcal D\) survives. Equivariance under linear changes of spatial basis makes the map a scalar. Consequently
\[
 S[b]=\beta D[b].                                               \tag{8}
\]
A completely inert contact passes this test, so \(\beta\ne0\) needs independent evidence. This is an inference about a family of independent *frozen* vector settings. Sensor data about one vector field calculated from and varying with the state do not by themselves supply that family. If two measured forces have gains \(\lambda,\beta\ne0\), their ratio need not be known to infer vanishing of all charges from four independent projections.


## 5. From a uniform rate to a local density

Let an independently held scalar profile \(a(x)\) have a Hamiltonian contact \(K[a]=\int a\mathcal C\,d^3x\) linear in the profile. This could be the first derivative of a nonlinear Hamiltonian with respect to a control at a specified operating point. Write \(H[a]=\int a\mathcal H\,d^3x\). The uniform contact in Theorem A is \(K[1]\). The force on the control momentum density in this linear stage is \(-\mathcal C\). Theorem A says only that
\[
 \mathcal N=\mathcal C-\lambda\mathcal H
\]
has vanishing Euler derivatives. Even a divergence integrates to a genuine interaction against a nonconstant profile.

**Theorem B.** On the minimal spatial derivative budget of *What the Clock Gives Back*, Section 10, take \(\mathcal C,\mathcal H\) to be natural densities depending on \(h,\pi,X\), scalar values \(s^A\), gradients \(r_A\) and momentum densities \(\Pi_A\). There are no other arguments, fixed background forms, derivatives of momenta, or second derivatives of scalars. The scalar list can include further controller fields. The contact is allowed arbitrary smooth dependence on all displayed arguments, including cross terms. Then every remaining difference is locally the pullback of a **closed three-form** on the space of scalar values,
\[
 \mathcal N\,d^3x=s^*\omega,\qquad d\omega=0 .                  \tag{9}
\]
The conclusion is local on oriented charts. It admits a term proportional to \(|\det dy|\) on a fixed orientation component of the rod chart. With at most two scalar fields or if both densities forbid all terms mixing gradients of three distinct scalars, the difference vanishes. All derivative restrictions here concern the density after derivatives of the control have been transferred to it.

### Proof

The momentum derivatives of \(\mathcal N\) vanish algebraically, removing all momentum dependence. The fourth-order principal symbol of the metric Euler derivative must vanish. At a point the second-order symbol of \(h\mapsto X\), up to an overall sign convention, is
\[
 (\sigma_\zeta U)_{ij}=
 \tfrac12\epsilon_{iac}\epsilon_{jbd}\zeta_a\zeta_b U_{cd}.
\]
This follows from varying the Ricci tensor and reversing its trace in three dimensions. Its image is every symmetric matrix supported on the plane perpendicular to \(\zeta\), as is seen by taking \(\zeta\) along the third axis. The only fourth-order term is \(\sigma_\zeta^\top\mathcal N_{XX}\sigma_\zeta\). For any vectors \(v,w\) there is a nonzero \(\zeta\) perpendicular to both. Therefore \(\mathcal N_{XX}(vv^\top,ww^\top)=0\). Rank-one symmetric matrices span, so \(\mathcal N\) is affine in \(X\).

For fixed \(h,X,s\), the scalar Euler equation has coefficient
\(-\mathcal N_{r_{Ai}r_{Bj}}\) against the symmetric Hessian of \(s^B\). Thus
\[
 \mathcal N_{r_{Ai}r_{Bj}}+\mathcal N_{r_{Aj}r_{Bi}}=0.         \tag{10}
\]
Taking \(i=j\) shows separate affineness in each of the three rows \((r_{Ai})_A\) of the gradient array. Consequently its expansion is a polynomial of degree at most three, even on a small open gradient patch. The other equations in (10) make the coefficients alternating in their spatial derivative indices. This is the usual minors condition, here obtained directly. It holds separately for the constant and linear parts in \(X\).

Work in an orthonormal frame. Scalar terms of degree one or two in the gradients would need an invariant vector or alternating two-tensor. Neither exists using only the metric and orientation. For the part linear in \(X\), the analogous coefficients would give a rotation-equivariant map from vectors or two-forms to symmetric matrices. Every such map vanishes. For example the image of a vector must be axial under rotations that fix it and therefore unchanged by a half-turn reversing the axis, contrary to linearity. Two-forms in three dimensions are dual to vectors. Degree zero and the alternating degree three can couple to \(X\) only through its trace. Thus the possible density on an oriented chart is
\[
 \mathcal N\,d^3x=
 \big[b(s)+c(s)\operatorname{tr}X\big]\mu\,d^3x+
 s^*\omega+(\operatorname{tr}X)\,s^*\tau
\]
for three-forms \(\omega,\tau\) in scalar-value space. The polynomial identities require only rotations near the identity on an open jet patch and extend to the connected rotation group.

The last term contributes the only third metric derivatives to the scalar Euler equations, through \(d(\operatorname{tr}X)\wedge s^*(\iota_{\delta s}\tau)\). This gradient of curvature can be varied freely at fixed lower derivatives. For instance at a normal point a conformal factor with cubic leading term changes \(dR\) by \(-4\,d\Delta\) of that term and leaves the lower jets unchanged. Hence \(\tau=0\) by varying the scalar gradients through an open set. The remaining scalar equations give \(db=dc=0\) and \(d\omega=0\) by comparing constant and cubic gradient coefficients and varying the trace of \(X\). The metric Euler derivative of \(\int\mu[b-cR/2]\) with constants \(b,c\) is proportional to \(b h^{ij}+c X^{ij}\), forcing both coefficients to vanish. This proves (9). Conversely, variation of a pullback of a closed form is a boundary term by the Lie derivative formula. This verifies sufficiency.

The first-order scalar calculation is related to Olver and Sivaloganathan, *The structure of null Lagrangians*. The proof here includes the separate metric curvature argument and explicitly retains the three-form ambiguity.

## 6. A local test using only the marker momenta

For the four references keep the gradient dependence of (1) in the live density. In the minimal class suppose the additional scalar list consists of at most two fields beyond the markers being tested. In particular the three spatial rods alone suffice with the usual \(T,\phi\) left over. Anchor a setting with \(a=1\) at the test point, and an arbitrary small gradient transverse to the selected nonzero marker gradient \(r_A\), using the measured \(h\). Require the rate of its momentum per proper volume \(u_A\), read at fixed marker address, to agree between this setting and a flat setting of the same local value. Equivalently test a vanishing response to the transverse perturbation alone.

For the Hamiltonian with the setting held fixed, the difference at the anchor is
\[
 (X_{K[a]}u_A)_y-(X_{K[1]}u_A)_y
       =\frac{1}{\mu}\mathcal C_{r_{Ai}}\partial_i a .
                                                                    \tag{11}
\]
Indeed the variation of the momentum equation supplies the differentiated setting. The metric configuration rate and the three marker configuration rates contain no differentiated setting, so the volume and moving-address corrections cancel exactly. The native contribution to the right side is \(\lambda E_{A,t}r_A^i\partial_i a=0\).

Equation (11) therefore requires \(\mathcal N_{r_A}\) to be parallel to \(r_A^\sharp\). But the derivative of a pullback three-form with respect to \(r_A\) is independent of \(r_A\). Rotate this gradient through an open cap at fixed others. The derivative must vanish. Repeating for the specified markers removes every coefficient of (9), because a three-form must involve three distinct fields. Hence
\[
 \boxed{K[a]=\lambda H[a]\quad\text{for every admitted profile}.}   \tag{12}
\]
Together with (8) this is one route to both a normal and a spatially directed contact. It does not require a numerical speed calibration or measuring an assumed gravitational stress. It uses genuinely independent information about the mechanical behavior of the apparatus at neighboring settings.

The profiles can be written from rod values by a canonical latch. For example on a bounded patch use \(a=1+\sum_a c_a(y^a-y_*^a)\) with small coefficients, written by the flow of the conjugate latch momentum times the desired expression while that momentum starts at zero. The latch settings are independent coordinates during the pulse. The response in (11) is read before unwriting or after releasing the conjugate kick first. Substituting a function of the moving markers directly into the live Hamiltonian and then varying it can give a different experiment.

### Sharp example

Take \(\mathcal C=\lambda\mathcal H+\gamma\det R_y\) on an oriented patch. Every uniform Hamiltonian test on the fields agrees at every state for all \(\gamma\), since the determinant term is a null density. Yet the latch force shifts by \(-\gamma\det R_y\). The pressure term in (11) shifts by
\[
 \gamma (\det R_y)(R_y^{-1})^i{}_A\,\partial_i a/\mu .
\]
It is visible for sheared rod charts. Orthogonal rods alone can hide it from transverse tests.

For any *dynamical* marker mask \(f(y)\), the action \(\int f(y)\det R_y\,d^3x\) is still a pullback of a closed form. Arbitrarily many such masks, differentiated together with the markers, fail to determine this term from field motion. A force measured on an independent latch, or a physical zero for the integrated load, is different. The same counterexample survives arbitrary common private additions \(G\mapsto G+V,\ K\mapsto K+\lambda V\) to uniform Hamiltonians. Such additions leave their variational difference unchanged.

## 7. The next derivative and local calibration loads

Permit a scalar Hessian \(Y=\nabla^2\phi\). A new ambiguity appears even without the rods,
\[
 \mathcal C=\lambda\mathcal H+
       \gamma\,\partial_i(\mu h^{ij}\partial_j B(\phi)).
\]
The second term is a divergence and has zero Euler derivatives at a uniform setting. Its contribution to the clocked force at a point can be nonzero. In the Hamiltonian \(K[a]\) integrate by parts twice to get the contribution \(\gamma\int\mu B(\phi)\Delta_h a\,d^3x\), with \(\phi\)-momentum rate \(-\gamma\mu B'(\phi)\Delta_h a\). Neither an arbitrary scan of uniform passive preparations nor all the transverse rod tests in Section 6 can remove it.

If the live law has no \(\phi\) Hessian, an explicit additional test suffices to return the contact to the minimal budget. At a point take \(a=1,\ da=0\), vary its Hessian \(S\), and compare the scalar momentum per volume at fixed rod address with its flat-setting rate. The difference is
\[
 -\mu^{-1}\mathcal C_Y:S .
\]
This follows by integrating the scalar variation twice. The configuration and address rates are unchanged at the point. If this local response vanishes for every \(S\), the contact is independent of \(Y\), and Theorem B applies. If the live density itself contains \(Y\), the test could exclude genuine physics. In that class the uniform generator alone cannot decide which density representative the apparatus couples to.

### A way to calibrate an arbitrary finite-order density by loading it

There is an alternative if the native hardware already admits physical changes of local rate. Let \(G_m=H[m]\), \(K_m=K[m]\) be the two Hamiltonians when the same independently latched positive mask \(m\) is applied. Assume the linear dependence is physically established and for a family of masks the stopped comparisons give \(dK_m=\lambda_m dG_m\) on the full canonical data. Here \(d\) denotes variational differentiation. This last implication can use Theorem A when the masks are realized as dynamical scalar fields included in the tests, or full canonical readings and the same second-variation calculation when positions are anchored independently. A fixed external mask can break spatial invariance, so the elimination of the vertical residual in Section 4 cannot simply be assumed in its presence.

Suppose \(m=1\) and masks \(m,1+m\) are available. If \(dG_1,dG_m\) are linearly independent as one-forms over the tested data, linearity and the third comparison force \(\lambda_m=\lambda_1=\lambda_{1+m}\). For a constant multiple of \(1\) this equality of responses follows from linearity alone. If necessary use an additional independent mask and its sums. A single reference with nonzero velocity on a region where \(m\) varies certifies independence by evaluating the two derivatives on local momentum variations.

If the masks span all smooth test functions, or a dense subset in the relevant topology, it follows that
\[
 \int m(x)\,\delta_z(\mathcal C-\lambda\mathcal H)(x)\,d^3x=0
\]
for arbitrary variations \(\delta_z\) and all tests \(m\). Thus even the pointwise first variation of the difference vanishes. Only a prescribed density independent of the fields can remain. In a fully natural model without a background density it vanishes, since no nonzero fixed density is invariant under every local spatial displacement. Otherwise a physical load zero is still needed. An independent mask coupling to the whole native density is substantial extra access. This alternative proves exactly what that capability would buy.


## 8. Can the controller be inside the measured generator?

There are three distinct situations. A measuring sector can observe other fields without appearing in their energy. A command can involve the generator of a larger set of fields, including other apparatus matter. A still stronger demand is that the command be a canonical displacement of an actual field *inside the very generator being measured*. The last situation has a sharp obstruction.

### 8.1 A self-reaction identity

Let \(a\) now be an internal scalar configuration and \(l\) its canonical momentum density. A prescribed profile \(f\) translates the field by the generator \(L[f]=\int f l\,d^3x\). The native Hamiltonian is \(H[1]\), including \(a,l\) and every other sector. The direct reaction under a change in the handle is
\[
 K[f]=\{H[1],L[f]\}=\int f\,\frac{\delta H[1]}{\delta a}\,d^3x .
\]
Its negative is the smeared rate of \(l\). This specifies *how the setting is varied*, leaving its response unknown. Suppose the strongest local conclusion of (12) held for this contact, with a constant nonzero gain,
\[
 \{H[1],L[f]\}=\lambda H[f]\quad\text{for every }f.             \tag{13}
\]
The unit profile can always be a plateau in this local calculation. Since the \(L[f]\) commute, Jacobi gives
\[
 \{H[f],L[g]\}=\{H[g],L[f]\},\qquad
 \{H[f],L[1]\}=\lambda H[f].
\]
In particular the normal Hamiltonians are all scaled by the same factor under uniform translations.

**Theorem C.** If the spatial metric is fixed by this translation and the normal generators obey the strong algebra
\[
 \{H[f],H[g]\}=c^2 D[h^{-1}(f\,dg-g\,df)]                       \tag{14}
\]
on open data with nonzero spatial charge available and \(c\ne0\) constant, then (13) is impossible.

**Proof.** Bracket (14) with \(L[1]\). The left side is \(2\lambda\{H[f],H[g]\}\) by Jacobi. On the right the inverse metric is fixed, and a uniform scalar translation leaves the spatial momentum map fixed, since the contribution of this scalar to (3) is \(l\,da\). Thus the right side is zero. Local profiles span enough directions to force \(\mathcal D=0\) as an identity if (14) vanishes for every pair. For example integration by parts in \(f\) gives \(2\mathcal D^i\partial_i g+g\partial_i\mathcal D^i=0\) in local density notation. This cannot hold on the indicated open data.

The result persists if the right side of (13) has an extra field-independent linear functional of \(f\). Its bracket vanishes in the argument. It also applies to a more general commuting family of handle translations if the unit member fixes the metric and commutes with spatial relabelings.

### 8.2 A stronger local requirement

In a model with at most first derivatives of \(a\), write the density as \(F(a,da,\ldots)\). The symmetry of \(\{H[f],L[g]\}=\int f(F_a g+F_{da}\cdot dg)\) in \(f,g\) forces \(F_{da}=0\) by comparing the first-order operator with its adjoint. Consequently (13) would imply \(F_a=\lambda F\) and \(F=e^{\lambda a}F_0\), with no dependence of \(F_0\) on \(a,da\). An independently propagating scalar handle with positive gradient stiffness is thereby excluded already at this stage.

Even a translation that changes the metric has a limitation if one strengthens (13) to
\(\{H[f],L[g]\}=\lambda H[fg]\) for every pair of local profiles. Write \(\omega=h^{-1}(f\,dk-k\,df)\) and assume \(L[g]=\int g\,\mathcal L\,d^3x\) is a spatially covariant density smearing. Jacobi and (14) give
\[
 2\lambda D[g\omega]=
 L[\omega^i\partial_i g]
 +\int\mathcal D_i\{h^{ij},L[g]\}(f\partial_j k-k\partial_j f)\,d^3x .
\]
The first term is the spatial action on the handle density. At any configuration with \(\mathcal D=0\) in the test region it follows that \(\mathcal L=0\) there, by arbitrary \(g,f,k\) and the same integration argument. Thus a genuinely independent, freely variable handle charge on that surface cannot satisfy the stronger law. These identities hold before restriction to a constraint surface. Differentiating a mere equality on the surface as if it held for unconstrained variations would be invalid.

### 8.3 What survives for a material handle

A useful escape retains the physical scalar as matter in the normal density. Let that density include
\[
 \mathcal H_a=\frac{l^2}{2\mu}+
       \frac{\mu}{2}h^{ij}\partial_i a\,\partial_j a .
\]
Assume the remaining density is independent of \(a,l\). Choose the *live* evolution \(G=H[n(a)]\) with \(n=e^{\lambda a}\). The live contact is then
\[
 \begin{aligned}
 \{G,L[f]\}
  &=\lambda H[n f]+\int n\mu\,\nabla^i a\,\partial_i f\,d^3x,\\
 \dot l&=-\lambda n\mathcal H+
                     \partial_i(n\mu\,\nabla^i a).              \tag{15}
 \end{aligned}
\]
Uniform responses give \(\{G,L[1]\}=\lambda G\) exactly. Every stopped uniform reading passes. The missing term for local commands is the spatial flux of the handle's own momentum. This model distinguishes the prescribed-profile normal family \(H[f]\) from the live \(G\). Equation (14) is about the former. The example has neither the hypotheses nor the contradiction of Theorem C.

On a compact connected slice without boundary, suppose \(\mathcal H=0\) pointwise and require zero local recoil \(\dot l=0\), with no spatial shift. Multiplying (15) by \(a\) and integrating gives \(\int n\mu|\nabla a|^2\,d^3x=0\). For a real single-valued handle this forces \(a\) spatially constant. Suppose the conditions persist over an interval. Then \(\dot a=n l/\mu\) makes \(l/\mu=u(t)\) spatially constant as well. If \(u\ne0\), the metric rate \(Z=\dot h/(2n)\) obeys
\[
 \dot u=-n u\,\mathrm{tr}Z .
\]
Hence every slice has spatially constant mean curvature, with spatially constant lapse in this coordinate choice. This is a restriction on compatible histories. Neither arbitrary gravitational data nor arbitrary observers have been shown to satisfy it.

### 8.4 An exact expanding branch

To verify nonemptiness take the Einstein equations with vanishing cosmological constant on a flat three-torus. Use metric \(h=S^2 I\), the homogeneous handle \(a\), and three free scalar rods with equal winding gradient \(k\ne0\), represented locally as \(y^i=k x^i\). Use circle-valued rods globally with the appropriate periods. In comoving coordinates \(l\ne0\) is constant. Let \(B_*=\sqrt{4\pi G_{\rm N}/3}\), where \(G_{\rm N}\) is Newton's constant. Using proper time \(\tau\) as an integration variable, the expanding solution has
\[
 \frac{da}{d\tau}=\frac{l}{S^3},\qquad
 \frac{dS}{d\tau}=B_*\sqrt{l^2/S^4+3 k^2}.
\]
Indeed the energy density and isotropic pressure are
\(\rho=l^2/(2S^6)+3 k^2/(2S^2)\) and
\(p=l^2/(2S^6)-k^2/(2S^2)\), obtained by summing the scalar stress tensors. The scalar equations hold, the momentum density is zero, and \(d\rho/dS=-3(\rho+p)/S\). The displayed scale equation is the flat Friedmann constraint. Its derivative and the continuity equation give the remaining metric equation. Eliminating proper time yields the exact relation measured by this handle,
\[
 a(S)-a(S_0)=-\frac{\operatorname{sgn}l}{2B_*}
 \left[\operatorname{arsinh}\frac{|l|}{\sqrt3 |k|S^2}
       -\operatorname{arsinh}\frac{|l|}{\sqrt3 |k|S_0^2}\right]. \tag{16}
\]
The live evolution with \(d\tau=n\,dt\) gives the same orbit because all terms from varying the lapse coefficient multiply the vanishing normal density. The handle continues to move, its kinetic energy gravitates, and its local conjugate momentum has zero drift. At large \(S\) the total remaining handle excursion is finite for \(k\ne0\). This is a compatibility example with the Einstein law already chosen. It is not an independent selection of that law.

## 9. Which components can a real test include?

**An unobserved sector.** If only some canonical pairs are read, an arbitrary extra Hamiltonian of the remaining pairs exerts no instantaneous force on the observed pairs. This remains true at the instant of the test even if the live generator has interactions between them. For example, with two coupled oscillators take
\[
 G=\tfrac12(p_1^2+p_2^2+q_1^2+q_2^2)+\gamma q_1q_2,\qquad
 K=G+p_2^2 .
\]
The first pair's two rates agree at every state. After a short test followed by return to live motion the discrepancy can propagate back through the interaction. A connected graph alone did not include the second oscillator in the one-instant comparison.

**A route by future readings.** For a finite-dimensional resolved family of variations, let \(O_j\) be directly available relational readings, and \(T\) an advancing internal readout. Construct the functions of the initial data given by reading \(O_j\) after a fixed subsequent increment of \(T\) under the live dynamics. Their first variations can be tested by applying a short contact before this common future evolution. If the differentials of a finite list of these functions separate all tangent directions modulo spatial relabelings, then proportionality on this list and \(T\) is already proportionality on the full relational tangent space. This follows by subtracting the two tangent vectors after multiplication by the common gain and using the kernel of the list. In the continuum one needs an appropriate separating family on the actual variation space. An assumption that attached modules eventually influence the apparatus is weaker than this rank condition.

**The actuator's own setting.** If the contact holds \(a\) fixed while the live flow advances its physical value at the same material address, a nonzero proportionality on *all* readings is impossible in that regime. Calling the setting a controller supplies no exception to the comparison. A calibrated probe acting on other fields, a second independently observed controller, and the native translation mechanism of Section 8 have different domains of validity.

**Data confined to a constraint.** If physical preparations have \(\mathcal H=0\) throughout a region, replace a contact density by
\[
 \mathcal C'=\mathcal C+\varepsilon\mathcal H^2/\mu .
\]
All its first-order Hamiltonian responses for arbitrary frozen profiles agree there with those of \(\mathcal C\), since the value and first variation of the difference vanish there. This example preserves the minimal derivative budget and spatial covariance. Even exact time evolution agrees on any invariant charge-zero family with unique local flows. Thus the open-data assumption in Theorem A cannot be replaced simply by the projected coverage used to reconstruct the normal algebra in the preceding paper. Projected coverage there exploited a special affine dependence and separate reference energies. Generic contact errors can vanish to higher order in the omitted variables.

**A resource ledger.** None of the rigidity arguments prices the cost of establishing these preparations, keeping the controller calibrated, clearing its scratch variables or preventing an environmental record from returning. Nor does the fixed-profile momentum map prove that material devices can implement arbitrary spatial controls. The results identify the precise consequences of those operational tests, a local ambiguity they must overcome, and a case where exact self-coupling is inconsistent with the desired dynamics.

## Reproduction and background

Run the companion Python file with SymPy. It tests the transverse gain criterion, the curvature symbol, marker volume pressure, the scalar Hessian ambiguity, a spatially nonuniform handle current, and the exact expanding solution. These are finite or symbolic checks of selected identities.

The geometric facts used here are the canonical cotangent lift, formal symmetry of second variations, and the first-order minors condition. For related background see Marsden and Ratiu, *Introduction to Mechanics and Symmetry*, Chapter 12, Olver and Sivaloganathan, and Teitelboim's hypersurface argument. The supplementary claims are analytic deductions under the stated restrictions. They have not been verified in a proof assistant, and no claim of historical priority is intended.

