# What the clock can detect when a control is unwritten

Technical appendix · 29 December 2026

## Scope

This appendix studies a classical canonical field device. It separates two operations that agree on a constraint surface and can be distinguished by a single clock away from it. A latch is returned to blank, and a conjugate variable is released to an inaccessible reservoir. The two possible orders of those operations test every component of the normal and spatial charge. Under a specific local coverage condition the requirement that the charges stay zero for a single autonomous control law forces an identity of the generators away from the constraint surface as well.

The argument has two parts with different physical hypotheses.

- Sections 1–8 give the latch experiment, the charge reconstruction and the extension from constrained data to a strong bracket identity. They apply with an optional scalar Hessian in the generator. The conclusion through that stage concerns the bracket.
- Sections 9–11 give an independent test using finite advances addressed to a material clock. This route requires more protected readings. It also explains why two bare orders of normal displacements are too strong a test even in general relativity.

We condition on the implication from persistence to agreement between the relevant successors. The main paper studies when this implication holds. A distinguishable control record, an unbounded fresh memory or a different notion of persistence can invalidate it. The equations below do not prove that a stationary population realizes the indicated local preparations.

## 1. Fields and controls

Work on a smooth three-dimensional patch, with local smooth solutions assumed wherever flows are used. All smearings are compactly supported or agree with the specified functions on a smaller region of interest. Use \(h_{ij}\) for a positive metric, \(\mu=\sqrt{\det h}\), canonical momentum density \(\pi^{ij}\), \(P=\pi/\mu\) and intrinsic curvature coordinate \(X=\mathrm{Ric}(h)-R(h)h/2\). The optional scalar \(\phi\) has momentum density \(\Pi\), \(p=\Pi/\mu\), gradient \(q=d\phi\), and possibly Hessian \(Y=\nabla^2\phi\).

Four scalar reference fields \(s^A=(T,\chi^1,\chi^2,\chi^3)\) have momentum densities \(\Pi_A\). Set \(u_A=\Pi_A/\mu,\ r_A=ds^A,\ t_A=|r_A|_h^2/2\). The \(\chi^a\) form a spatial chart. Use \(R_\chi\) for the matrix with rows \(r_a\), \(1\le a\le3\). Assume scalar canonical brackets and the symmetric canonical identity on metric components. The normal and spatial charge densities are

\[
 \begin{aligned}
 \mathcal H &=\mu\left[C(h,P,X,\phi,p,q[,Y])+
                   \sum_{A=0}^3 E_A(u_A,t_A)\right],\\
 \mathcal D_i&=\mu\left[-2\nabla_jP^j{}_i+p q_i+
                       \sum_{A=0}^3u_A r_{Ai}\right].
 \end{aligned}                                                    \tag{1}
\]

The bracketed \(Y\) indicates an optional argument. Use the minimal argument list without \(Y\) for the Einstein classification. All functions are smooth and spatially covariant. There are no background tensors, spatial derivatives of momenta or higher derivatives of the displayed arguments. Different reference species may have different energies. Assume \(E_A(0,0)=0,\ E_{A,u}(0,t)=0,\ E_{A,uu}>0,\ E_{A,t}>0\). For the full template construction take unbounded \(E_A(u,0)\) as \(u\) increases on the positive branch. A bounded range restricts the conclusions to reachable interiors.

Write \(H[N]=\int N\mathcal H\,d^3x\), \(D[\xi]=\int \xi^i\mathcal D_i\,d^3x\). Integration by parts expresses \(D[\xi]\) as \(\int\sum \text{momentum}\cdot\mathcal L_\xi\text{configuration}\), giving spatial Lie differentiation on all fields and densities when \(\xi\) is held fixed. Neither density is assumed to vanish initially. Use

\[
 X_N F=\{F,H[N]\},\qquad L_\xi F=\{F,D[\xi]\}.
\]

Here \(X_N\) is a vector field on field space, distinct from the curvature tensor \(X\). The chosen convention gives \([X_M,X_N]F=\{F,\{H[N],H[M]\}\}\).

### A material terminal reading

Let \(e_A=E_{A,u}\), \(b=R_\chi^{-1}(e_1,e_2,e_3)^\top\),
\(V=e_0-r_0 b\), and \(V>0\). A general control \(c=(N,\xi)\) gives the instantaneous rates \(Ne_A+\xi^i r_{Ai}\) when held fixed. Their matrix is \(L=[e\ \ r]\), whose determinant is \(V\det R_\chi\). The unique choice that would move \(T\) at prescribed rate \(\eta(\chi)>0\) and hold \(\chi\) fixed is

\[
 c(z)=\binom{N}{\xi}=
 \binom{\eta/V}{-(\eta/V)b},\qquad Lc=(\eta,0,0,0)^\top.       \tag{2}
\]

Here \(z\) denotes the full field state. This is one particular autonomous prescription. It measures local rates and responds to them. It uses no curvature coefficient or choice of \(C\).

The vector field \(A_\eta(z)=X_{N(z)}(z)+L_{\xi(z)}(z)\), with controls inserted after Poisson differentiation, gives the stated reference rates exactly. If the same control functions are inserted into the energy before Poisson differentiation, \(G_\eta(z)=H[N(z)]+D[\xi(z)]\), the resulting rates satisfy

\[
 \{F,G_\eta\}=A_\eta F+
 \int \mathcal C_I(x)\{F,c^I(x)\}\,d^3x,\qquad
 \mathcal C=(\mathcal H,\mathcal D_i).                          \tag{3}
\]

The second term is the reaction to the physical mechanism of setting the controls. It cannot in general be dropped. In fact

\[
 \frac{\partial c}{\partial\Pi_{\rm ref}}
     =-\frac N\mu L^{-1}\operatorname{diag}(E_{A,uu})
\]

by differentiating (2). This matrix is invertible. Thus exact agreement of the four *coordinate* reference rates between the two devices is already equivalent to \(\mathcal C=0\). The next experiment uses a single *relational* reading, eliminating a need to hold positions against an outside frame.

## 2. Two orders of releasing a latch

Adjoin a classical canonical latch field with setting \(a^I\) and conjugate density \(l_I\), initially zero. Field phase space and latch phase space have zero cross brackets. The following operations are fixed.

1. Write the setting using the unit flow \(U\) generated by \(\int l_I c^I(z)\,d^3x\). Since \(l\) is conserved, at \(l=0\) this leaves \(z\) unchanged and writes \(a=c(z)\) exactly.
2. Run a short pulse of parameter length \(s\) generated by \(K=\int a^I\mathcal C_I(z)\,d^3x\). The setting is constant and the field follows its frozen generator. To first order,
\[
 z_s=z+s A_\eta(z)+O(s^2),\qquad
 l(s)=-s\mathcal C(z)+O(s^2).
\]
3. Allow two orders of the same operations, \(U^{-1}\) and the release \(R_w\) defined below. A release *before* unwriting is called early. A release *after* unwriting is called late. Reset the remaining latch into an inaccessible register in both cases. The measured fields stay accessible.

For a scratch vector \(w\) change the latch basis by

\[
 a'^0=a^0,\qquad a'^i=a^i-w^i a^0,\qquad
 l'_0=l_0+w^il_i,\qquad l'_i=l_i .
\]

Erase only \(l'_0\) and undo the basis change. This is \(R_w\). It leaves \(a\) unchanged and maps \(l\) to \((-w^il_i,l_i)\). A dynamical \(w\) in its own auxiliary latch has conjugate density shifted by \(a^0 l_i\) in the basis change, as is seen by preserving the canonical one-form. The inverse cancels this shift exactly since neither \(a^0\) nor \(l_i\) changes in the erasure. The scratch vector can be loaded before the pulse by a separate zero-conjugate write using \(w=0\) or \(w=R_\chi^{-1}{\bf e}_a\), with \({\bf e}_a\) the unit vectors of the three rod-value labels. Its conjugate stays zero throughout, so unloading or discarding this auxiliary latch exerts no force on \(z\). This avoids treating a function of the current \(z\) as a frozen basis during the release.

For a scalar canonical pair \((A,l)\) and a fresh reservoir pair \((B,m)\) the linear map

\[
 (A,l,B,m)\longmapsto(A+B,m,A,l-m)
\]

is symplectic. Each output pair has unit bracket and all cross brackets vanish. With a reservoir point initially \((0,0)\), the accessible pair becomes \((A,0)\) and the reservoir gets \((A,l)\). This implements the erasure in the primed basis. A final swap with further blank pairs can reset the rest. Exact phase-space point preparation is a classical idealization. The sink carries information and must remain outside all future accessible readouts. Nothing about the construction makes global Hamiltonian evolution irreversible or supplies a permanent free source of blanks.

### First-order response

For any smooth reading \(F(z)\), unwriting changes \(F\) by
\(-\int l_I\{F,c^I\}\,d^3x+O(s^2)\) since \(l=O(s)\). Evaluate the bracket at the initial state for this coefficient. In the late order all of \(l\) is present. In the early order exactly its component \((l_0+w^i l_i,0,0,0)\) is absent. Therefore

\[
 F_{\rm late}-F_{\rm early}=
 s\int(\mathcal H+w^i\mathcal D_i)\{F,N\}\,d^3x+O(s^2).
                                                               \tag{4}
\]

In particular the late order has the derivative generated by \(G_\eta\). The common frozen field pulse implements ordinary Hamiltonian dynamics on the enlarged phase space. Finite pulses in this sequence need not be finite flows of \(G_\eta\).

This local calculation compares possible autonomous return mechanisms. A pulse length can be defined by an internal phase advancing at a specified rate. A Hamiltonian stage with a rotor term \(\omega I\) and a phase window multiplying a generator advances its angle at exactly \(\omega\) while supplying reaction through \(I\). Specifying a phase window alone does not make the rotor's residual momentum or the sink invisible. For an application of a persistence theorem include every accessible controller variable in the successor state. Any surviving order tag or failure to return to the tested family must be checked independently.

## 3. One protected reading measures all four charges

Let \(T_y=T(\chi^{-1}(y))\), \(\tau=r_0R_\chi^{-1}\), and \(\delta T_y=\delta T-\tau_a\delta\chi^a\), with quantities on the right evaluated at \(x=\chi^{-1}(y)\). The functional bracket in (4) uses only momentum derivatives of \(N\), because \(T_y\) involves only configuration fields. Since \(V=e_0-\tau_a e_a\),

\[
 \delta_{\Pi}V=\frac1\mu
  \left(E_{0,uu}\,\delta\Pi_0-\sum_a \tau_a E_{a,uu}\,\delta\Pi_a\right).
\]

Consequently, writing \(d(w)\) for the slope of the late-minus-early difference in \(T_y\),

\[
 d(w)=-\kappa\big(\mathcal H+w^i\mathcal D_i\big)/\mu,\qquad
 \kappa=\frac{\eta}{V^2}
   \left(E_{0,uu}+\sum_a \tau_a^2 E_{a,uu}\right)>0.                 \tag{5}
\]

Use \(w_0=0,\ w_a=R_\chi^{-1}{\bf e}_a\) and let \(d_j=d(w_j)\). The exact inverse is

\[
 \frac{\mathcal H}{\mu}=-\frac{d_0}{\kappa},\qquad
 \frac{\mathcal D}{\mu}=-\sum_{a=1}^3
                    \frac{d_a-d_0}{\kappa}\,d\chi^a.            \tag{6}
\]

If every measured slope has absolute value at most \(\varepsilon\), the normal charge per volume is at most \(\varepsilon/\kappa\) in magnitude, and the spatial charge per volume has norm at most \(2\varepsilon\sum_a|d\chi^a|/\kappa\). At finite step size one also needs a bound on the Taylor remainder. A single tilt tests just one projection of the charges.

**Operational hypothesis.** Suppose that on the tested family the protected value \(T_y\) agrees between the two successors for a sequence \(s\to0\), for all four scratch choices and for a separating set of addresses. It suffices that the differences be \(o(s)\). Equations (5)–(6) then imply \(\mathcal H=\mathcal D=0\) everywhere tested. The same holds if one compares a separating family of smooth averages over rod addresses. This allows local distributions to be used in place of point observables.

The hypothesis is about the actual successors of one physical pulse. A machine that only keeps a coarse label, or a machine for which the two orders cannot share an accessible precursor, need not satisfy it. If the hypothesis holds only for a stationary support, all the next statements concern that support and its expressly assumed local coverage.


## 4. Why one control law can test a local algebra

At \(\mathcal C=0\), the two terminal derivatives of \(z\) both equal \(A_\eta(z)\). Suppose that terminal states on the tested branch again satisfy the charge conclusion of Section 3. No invariance under all possible prescribed advances is needed here. Differentiating \(H[K]\) for an arbitrary fixed test function \(K\) along these states gives

\[
 0=\{H[K],H[N]\}+\{H[K],D[\xi]\}=\{H[K],H[N]\},
 \qquad N=\eta/V,                                               \tag{7}
\]
where \(N,\xi\) are held fixed during Poisson differentiation. Spatial covariance gives the second term as \(-H[\xi^i\partial_iK]\). The arbitrary \(K\) is a test of an equation that vanishes pointwise. It does not describe an arbitrary pulse generator built into the device.

For (1) the bracket has the form derived in Section 5,
\[
 \{H[K],H[N]\}=\int\mu(K\partial_i N-N\partial_i K)J^i\,d^3x.
                                                               \tag{8}
\]
Integrating by parts in \(K\) in (7) gives
\[
 \nabla_i J^i-2J^i\partial_i\log V
       +2J^i\partial_i\chi^a\,\partial_{y^a}\log\eta(\chi)=0.    \tag{9}
\]

Assume the same local field jets can be tested for four offsets in the *values* of the rods, leaving all spatial derivatives fixed. The reference energies in (1) depend only on gradients and momenta. Thus \(V,J\) and their spatial derivatives are unchanged by such offsets. Choose a single fixed response, for example
\[
 \eta(y)=\prod_{a=1}^3(1+\epsilon_a y_a^2),\qquad \epsilon_a>0.
\]
At \(y=0\) and \(y=b_*{\bf e}_a\) with \(b_*\ne0\), the four log-gradients affinely span the three-dimensional covector space. More generally use any function and any offsets with this property. Subtracting (9) at the first offset from its three other values and using invertibility of \(R_\chi\) yields \(J=0\).

Thus one fixed Hamiltonian rule can suffice if the hardware responds to the *values* of the material rods and admits the required different initial origins. Merely changing coordinate names would change the expression for \(\eta\) and would produce no independent equations. A device required to be invariant under all translations of its rod values has no such control. Alternatively one can take four different positive pulse functions with affinely spanning log-gradients on the same templates.

## 5. Exact current of a general normal generator

We give the computation before using any vanishing constraint. Work at a point in an orthonormal frame and write
\[
 B=C_X,\quad K_{ij}=(C_P)_{ij},\quad v=C_p,\quad A=C_Y .
\]
Here \(K_{ij}\) is a tensor, distinct from the test function \(K\) in (7). Take \(A=0\) when \(Y\) is absent. Dual tensor indices are placed with the local metric. Define
\[
 \begin{aligned}
 J_C^a &=
 \tfrac12 \epsilon_{iac}\epsilon_{jbd}
       (B_{cd}\nabla_b K_{ij}-K_{ij}\nabla_b B_{cd})+v C_{q_a}\\
 &\quad + A^{ab}\nabla_b v - v\nabla_b A^{ab}
           -A^{aj}K_{jk}q^k+\tfrac12 q^a A^{ij}K_{ij},\\
 g_A(u,t)&=E_{A,u}E_{A,t},\qquad
 J^a=J_C^a+\sum_{A=0}^3g_A(u_A,t_A) r_A^a .                    \tag{10}
 \end{aligned}
\]

**Claim.** Equation (8) holds with precisely this \(J\).

**Proof.** In the antisymmetric bracket with \(\Omega=N\,dM-M\,dN\), algebraic variations without derivatives of the lapse cancel. The variation in the curvature coordinate \(X=\mathrm{Ric}-Rh/2\) due to metric variation \(T_{ij}\) has principal term
\(\frac12\epsilon_{iac}\epsilon_{jbd}\nabla_a\nabla_b T_{cd}\), as follows by varying the Levi-Civita connection. In a normal frame the other terms involve curvature times \(T_{ij}\). Two integrations by parts in the metric functional derivative give a contraction of \(K_{ij}\) with
\[
 \tfrac12\epsilon_{iac}\epsilon_{jbd}
 [M\nabla_a\nabla_b(N B_{cd})-N\nabla_a\nabla_b(M B_{cd})].
\]
The derivative pair can be symmetrized after contraction with the symmetric matrices. The lapse Hessian difference is \(-\nabla_{(a}\Omega_{b)}\). Integrate this once and combine it with the two cross terms from the product rule. This gives the first term of (10) multiplying \(\Omega_a\).

Each gradient contributes the product of the momentum and gradient derivatives of the normal density per volume. This gives \(v C_{q_a}\) and the reference sum. For the Hessian \(Y\), variation of \(\phi\) contributes the adjoint double divergence \(\nabla_a\nabla_b(NA^{ab})\) to the scalar equation. The same integration as for metric curvature yields \(A^{ab}\nabla_b v-v\nabla_b A^{ab}\). Variation of the connection in \(Y\) contributes
\[
 -A^{ij}q^k\nabla_i T_{jk}
       +\tfrac12 A^{ij}q^k\nabla_k T_{ij}.
\]
Its adjoint contraction with \(K\) gives the last two terms of \(J_C\) in (10). This proves the claim.

For a sign check, \(C=(P:P-\tfrac12(\mathrm{tr}P)^2)/\alpha-\alpha R\) gives \(B=2\alpha I\) and the first term reduces to \(-2\operatorname{div}P\). A free scalar contributes \(p q^\sharp\). The extension with \(Y\) has the same sign in the direct calculation for \(f(\phi)R^{(4)}\) described in the companion checks.

The key structural property is that \(J_C\) is affine in the first spatial derivatives of \(P\) at fixed other central data and their derivatives. This holds even with the displayed scalar Hessian. Writing the same bracket on a much larger class with momentum derivatives could invalidate this property.


## 6. A constrained support that determines an unconstrained identity

**Local coverage assumption.** At the test point and on the specified branch, suppose the experiments of Sections 3–4 apply to the local constrained templates below, or to a set dense in the jets entering the identities, with the required four offsets. This is an assumption of access. It is strictly stronger than existence of a single regular solution or a full-support law *on some smaller invariant family*. It concerns local patches, with no assertion of extension to a compact universe.

Fix an open central tuple \((h,P,X,\phi,p,q[,Y])\) with \(C<0\) and fix the other compatible central derivatives entering \(J_C\), leaving \(\nabla P\) free. Choose \(r_0=0\) in the neighborhood. Take independent rod gradients, initially small, and choose their three momenta with total energy less than \(-C\). The momentum constraint specifies only the divergence of \(P\) at the point. The linear map from its first derivatives to this divergence is onto. Choose arbitrary remaining derivatives, then extend the fields smoothly. On the neighborhood solve
\[
 \sum_a u_a r_a=2\operatorname{div}P-pq,\qquad
 E_0(u_0,0)=-C-\sum_a E_a(u_a,t_a).
\]
The first equation uses the three independent gradients. The second has a unique positive \(u_0\), smoothly varying since \(E_{0,u}>0\) on this branch. Thus each prescribed choice of the free derivatives is realized on constrained *local* data. In particular the entries of \(\nabla P\) at fixed divergence are arbitrary.

Let \(d^i=-2\nabla_jP^{ji}+p q^i\). Since \(J=0\) on all these templates, the linear part of \(J_C\) in \(\nabla P\) annihilates the kernel of the divergence for fixed rods. By linear factorization there are a matrix \(B_*\) and vector \(j_*\), determined by the central data and the other fixed derivatives, for which
\[
 J_C=B_* d+j_*                                                   \tag{11}
\]
as an identity for **arbitrary** \(\nabla P\). Neither coefficient depends on the references.

Set all three rod momenta to zero. The fourth channel carries the energy and has zero spatial gradient. This implies \(d=0,\ J_C=0\), giving \(j_*=0\). Now activate one rod \(a\) with \(u_a\ne0,\ t_a>0\) and rotate its gradient through all directions while maintaining independence of the other two gradients. Adjust the divergence of \(P\) to keep the momentum constraint. Since the remaining two rods are at rest,
\[
 (g_a(u_a,t_a) I-u_a B_*)\,r_a^\sharp=0 .
\]
It follows that \(B_*=(g_a/u_a)I\). At every strict interior tuple take the same small active species toward zero momentum and zero gradient. Smoothness and the rest condition give
\[
 B_*=c^2 I,\qquad
 c^2=E_{a,uu}(0,0)E_{a,t}(0,0)>0.                              \tag{12}
\]
The value is common to the species and the central tuples. Equations (11)–(12) determine \(J_C\) for every freely chosen compatible central derivative and all first derivatives of \(P\).

The one-active-rod test now gives \(g_a=c^2 u_a\) for every interior rod setting admitted by the energy budget. To test the time channel choose \(r_0\ne0,\ u_0>0,\ E_0(u_0,t_0)<-C\). Choose three small independent rod gradients with one along \(r_0\). Let that rod be at rest and use a transverse rod's positive momentum to fill the remaining energy. Then \(r_0 b=0\) and \(V=e_0>0\). Set the divergence of \(P\) accordingly. These jets extend locally by the implicit function theorem because the Jacobian of the four densities with respect to the four reference momenta is \(L^\top\), which is invertible. Equation (10) on these data forces \(g_0=c^2u_0\). Continuity covers zero spatial gradients. Other connected branches need their own tests.

**Strong conclusion.** On the indicated open ranges of the central and reference data, even when the chosen derivatives of \(P\) and momenta violate the charge equations,
\[
 J^i=c^2 h^{ij}\mathcal D_j/\mu,\qquad
 \{H[N],H[M]\}=D[c^2 h^{-1}(N\,dM-M\,dN)].                    \tag{13}
\]

The extension is local to the tested ranges. For example, one can violate the total energy equation while each individual setting still lies strictly within the single-channel test budget. Agreement on a lower-dimensional subset of states would not justify this differentiation without the affine factorization and independent variation used here.

### 6B. A weaker, local hypothesis stated before solving the constraints

The large template family is convenient for calibrating at rest. There is also a local theorem with no requirement of small momenta, aligned clocks or arbitrary rotations. It requires coverage only after projecting away all four reference momenta. The projection is defined independently of any candidate constraint law.

Suppose that the local jets of the tested support, **after deleting \(\Pi_A\) and their derivatives**, contain an open set of compatible remaining jets. Use jets sufficiently high for (9), for instance derivatives through order four of all remaining fields. Assume the support consists of smooth local patches obeying the conclusion of Section 3 throughout a neighborhood. On the open projection let \(V>0\) and suppose the log-gradient of the fixed response \(\eta\) has image of full affine span on each open region of rod values. A nonsingular Hessian of \(\log\eta\) suffices.

To see why this projection suffices, the momentum equation solves the three rod momenta per volume as \(u_a=b_a^*-\tau_a u_0\) with \(b^*=(R_\chi^\top)^{-1}(2\mathrm{div}P-pq)\). The normal equation is \(F(u_0)=0\), where
\[
 F(x)=C+E_0(x,t_0)+\sum_a E_a(b_a^*-\tau_a x,t_a).
\]
At the root \(F'=V>0\), and \(F''=E_{0,uu}+\sum_a\tau_a^2 E_{a,uu}>0\). On a convex momentum interval this selects a unique root with positive derivative. Its spatial derivatives are determined by the derivatives of the projected fields. In particular the same positive quantity \(F''\) measures the clock sensitivity in (5) and the curvature of this solvability equation. Varying the values of \(\chi\) alone at fixed other jets leaves \(V,J\) and their derivatives unchanged. This verifies the offsets used in Section 4 using only small variations.

The resulting local data form an open subset of the smooth charge surface. Generically take all \(u_A\ne0,\ r_A\ne0\). In this subset vary \(\nabla P\) at fixed divergence to obtain (11). Next rotate just one of the four gradients through a small open cap at fixed lengths and all \(u_A\), adjusting the divergence to keep \(\mathcal D=0\). These adjusted templates remain in the open subset, since the changes are small and the normal equation is unchanged. Then
\[
 0=j_*+\sum_A(g_A I-u_A B_*)r_A^\sharp .
\]
Differences of vectors in any open cap of a nonzero sphere span three dimensions. Indeed a linear functional constant on the cap has zero tangential derivative there, so its representing vector is parallel to every radius in the cap and must vanish. Therefore each matrix \(g_A I-u_A B_*\) vanishes separately and \(j_*=0\).

At fixed central data one may vary an individual \((u_A,t_A)\) over a neighborhood, adjusting a different active reference momentum to absorb the change in the normal equation and then adjusting \(\operatorname{div}P\). The implicit derivative used here is \(E_{B,u}\ne0\) for the absorbing species \(B\). Thus \(g_A/u_A\) is constant on that neighborhood. Nearby central data admit overlapping reference neighborhoods, giving a common constant on the connected open branch. It is positive because \(E_{A,u}/u_A>0\) and \(E_{A,t}>0\). Continuity covers exceptional settings reached by limits. Equation (13) follows on the corresponding open sets without touching the rest point. The stiffness can now be calibrated as \(c^2=g_A/u_A\) at any regular observed setting.

This proof also applies, **after** establishing all four charge equations on the family, to a simpler positive lapse \(N=\eta(\chi)n(u_0)\), arbitrary smooth shift multiplying a vanishing spatial charge, provided \(n'\ne0\) and the release tests all four independent charge projections. In (9) replace \(-d\log V\) with \(d\log n(u_0)\). All projected reference momenta are still fixed by the charge equations on the chosen \(V>0\) branch, even though \(V\) need not be used by the controller. In the main paper's single scalar latch, the *first* step from a projected discrepancy to four charges uses actual offset comparisons at fixed momenta. The projected open set of this subsection replaces the subsequent large template requirement only.

### 6C. Nineteen local tests determine the whole central current in one fiber

There is a finite alternative to the variation of \(\nabla P\) in Section 6. Keep one central tuple and every other derivative in \(J_C\) fixed. Let \(x=\nabla P\) range over its 18-dimensional affine space. The map \(d(x)=-2\operatorname{div}P+p q^\sharp\) has linear rank three and kernel dimension fifteen. Choose one admissible nonzero rod momentum \(u_*\) and gradient length \(r_*>0\) in the strict interior. Write
\(\gamma=g_a(u_*,r_*^2/2)/u_*\).

Use sixteen affinely independent choices \(x_0,\ldots,x_{15}\) with \(d=0\) and all rods at rest. Add three choices \(x_{16},x_{17},x_{18}\) with \(d=-u_*r_*{\bf e}_i\), \(i=1,2,3\), using the same active rod rotated successively in three independent spatial directions. The other rods are at rest and the clock has zero gradient as in Section 6. The full set is affinely independent in the 18-dimensional space. On these nineteen tests, \(J(x_j)=J_C(x_j)-\gamma d(x_j)\). If the current vanishes at the nineteen points, affine interpolation gives \(J_C(x)=\gamma d(x)\) throughout the fiber, including at unconstrained values. A common active setting across a central neighborhood fixes the same \(\gamma\) throughout that neighborhood. Other reference settings still require their own calibration by (10).

This is a stable inference **from measured currents**. For affine coordinates \(x=\sum_j\lambda_j x_j\), \(\sum_j\lambda_j=1\), assume only \(\|J(x_j)\|\le\delta_j\). Then
\[
 \|J_C(x)-\gamma d(x)\|\le\sum_j|\lambda_j|\delta_j .
\]
The right side is at most \(\max_j\delta_j\) on the simplex. Extrapolation can amplify errors, as can differentiation of noisy field measurements. Small clock discrepancies alone would not bound the derivatives of the charge equations in (7) or the current error without corresponding regularity and accuracy hypotheses. Nineteen is the number needed for an unrestricted affine map on this fiber, with no claim about minimality once additional field identities are imposed.

## 7. What (13) gives and what it costs

The vector argument of \(D\) in (13) depends on the metric. For \(\omega=c^2 h^{-1}(N\,dM-M\,dN)\), varying the inverse metric gives
\[
 \{\pi^{ij},D[\omega]\}=
 \mathcal L_\omega\pi^{ij}+\mathcal D^{(i}\omega^{j)}.
\]
On the charge surface this extra term vanishes. The commutator on configurations and densities is then a single spatial displacement with the reference normalization fixed by (12). Off the surface it can have the displayed extra term. This distinction is essential in interpreting (13).

In the minimal derivative class, include the nonsingular Hessian of \(C\) in \((P,p)\) and the same local differentiability and branch hypotheses as in *The Cost of Measuring Geometry*, Sections 18–25, or its supplement *When the order of local clock advances fixes the dynamics*. With \(c=1\) after a constant normal rescaling, the reference calibration and the constrained configuration loop required there follow from (12)–(13). In that class the resulting gravitational normal Lagrangian, after local canonical boundary changes, is
\[
 \alpha [R(h)+Z:Z-(\mathrm{tr}Z)^2],\qquad Z=X_1 h/2,
 \qquad \alpha\ne0\ \text{constant}.
\]
It gives the Einstein equation including the material reference stress, with a free constant and a free gravitational coefficient. There is no inference about the magnitude of \(\alpha\) from the latch test. Its positivity needs additional input.

When \(Y\) is allowed, (13) still follows by the same proof. The minimal Lagrangian classification no longer follows. A smooth positive nonconstant \(f(\phi)\) in \(f(\phi)R^{(4)}\) is an explicit escape. More generally the local Hamiltonian class, derivative assumptions and existence of the patches are independent inputs to these results.

### Finite converse

Suppose (13) and spatial covariance hold on the open range, and start at \(\mathcal H=\mathcal D=0\). For fixed control \(a\), the brackets of \(H[K]\) and \(D[w]\) with \(\int a^I\mathcal C_I\) are homogeneous in the charge densities. This uses (13) and the spatial Lie brackets. On a well-posed invariant constraint branch, the densities stay zero during the frozen pulse. Equivalently one may verify propagation from the equations for the constraints, with a uniqueness domain and zero incoming boundary data. The latch momentum stays identically zero. Thus erasing its projection before or after unwriting gives the *same field and latch* for any pulse length for which this solution stays in the patch. This statement does not require a small-\(s\) truncation. The unavailable reservoirs can retain different histories. If they can later influence the machine they belong in the tested state.

For clarity, with \(N,\xi\) fixed the propagation equations for the densities are
\[
 \begin{aligned}
 \partial_s\mathcal H&=\mathcal L_\xi\mathcal H+
 c^2\big[2 h^{ij}\mathcal D_j\partial_iN+
              N\partial_i(h^{ij}\mathcal D_j)\big],\\
 \partial_s\mathcal D_i&=\mathcal L_\xi\mathcal D_i+
                  \mathcal H\partial_iN .
 \end{aligned}
\]
These follow by testing against \(K,w\). A solution theory for these equations is part of the finite converse. Tangency of a field theoretic vector field, by itself, is insufficient to prove a global flow. In particular the principal part of these displayed propagation equations can be weakly hyperbolic. The finite assertion applies, for instance, with analytic local propagation and uniqueness on a noncharacteristic slice or in an independently established smooth constrained development.

## 8. How to falsify a stronger reading

- With a single erased projection \(w\) the measured equation is only \(\mathcal H+w^i\mathcal D_i=0\). Other charge components may survive.
- A response independent of the reference momenta may give \(\{T_y,N\}=0\). Then the same release is silent at this order. Sensitivity of the control is doing real work.
- A fixed setting with no rod-value dependence gives only \(\operatorname{div}J-2J\cdot d\log V=0\) through the one-pulse argument. This route cannot conclude \(J=0\) from that scalar equation alone.
- The proof at \(C<0\) explores open families of field jets. A single homogeneous cosmology is insufficient even if it has perfect clocks.
- A strictly advancing, globally real-valued clock cannot itself be a stationary random variable under an invariant probability law with strictly increasing increments almost surely. A bounded strictly increasing function of its value contradicts invariance. To apply a stationary memory argument one must supply, for example, a phase clock with an appropriate recurrent law and local lifting charts. A finite statistical window or a different nonstationary inference can have different requirements. None of these choices follows automatically from the latch algebra.


## 9. Why the bare finite-order test can reject general relativity

Take units \(c=1\) and the constraint branch of (13). Let \(X=X_M,\ Y=X_1\), where profile \(1\) is constant on the region. Take a spatially relational observable \(f\), so \(L_w f=0\) for prescribed spatial displacements. On this surface \([X,Y]=L_\omega\) with \(\omega=\nabla M\). A cubic expansion of the two pullbacks yields
\[
 \begin{aligned}
 (e^{sX}e^{sY}-e^{sY}e^{sX})f
 &=s^2[X,Y]f\\
 &\quad+\tfrac12s^3\big((X+Y)[X,Y]+[X,Y] (X+Y)\big)f+O(s^4).
 \end{aligned}
\]
The quadratic term is zero for \(f\). Its derivative along the tangent field \(X+Y\) is also zero. The other cubic contribution is \(L_\omega X_{1+M}f\), with \(\omega\) evaluated at the state. In this evaluation use the bracket with a *fixed* displacement \(w=\omega(z)\). Since \(L_w f=0\) identically as a spatially relational quantity, spatial covariance gives
\[
 (e^{sX}e^{sY}-e^{sY}e^{sX})f
       =-\tfrac12s^3 X_{|\nabla M|^2}f+O(s^4).                  \tag{14}
\]
Taking \(f=T_y\) gives a coefficient \(-V|\nabla M|^2/2\). It is nonzero on a regular clock patch wherever the duration has a gradient. The sign reverses upon exchange of the two orders. The derivation uses the smoothness of the local flows to fourth order in \(s\).

Thus exact equality of these finite bare orders for arbitrarily small positive \(s\) would reject evolving relativistic solutions. The disagreement is physical in the sense that the two terminal surfaces have different material clock readings. Matching their spatial labels alone misses it. The latch experiment in Sections 2–3 avoids this problem because the two orders apply to restoring a setting and clearing its conjugate. They share the same field pulse.

### An exact flat-spacetime check of the cubic term

The foliation effect itself can be seen in two-dimensional Minkowski spacetime, without solving a gravitational source problem. Take the initial line \(T=0,\ X=x\), a normal advance of unit lapse and one with \(M(x)=b+a x>0\), \(a\ne0\). The latter by itself takes the line to
\[
 T=(b+a x)\sinh(as)/a,\qquad X=((b+a x)\cosh(as)-b)/a .
\]
Differentiating in \(s\) gives \(M\) times the future unit normal, and differentiating in \(x\) gives a unit tangent. A subsequent uniform advance adds \(s(\cosh(as),\sinh(as))\) to the pair \((T,X)\). Taking the uniform advance first instead translates the entire first formula by \((s,0)\). At the same final spatial address \(X=y\) the two times are
\[
 T_{M,1}=\frac{b+a y}{a}\tanh(as)+s\,\mathrm{sech}(as),\qquad
 T_{1,M}=\frac{b+a y}{a}\tanh(as)+s .
\]
Their exact difference is \(s(\mathrm{sech}(as)-1)\), which starts at \(-a^2s^3/2\). The spatial and time coordinates in this kinematic example serve as scalar readings on the two lines. This checks the foliation effect, without asserting that material sources with these readings have zero stress.

## 10. An independent repair using a common terminal clock

Consider instead the continuously sampled vector fields \(A_\eta\) of (2), with controls evaluated at the current state after Poisson differentiation. For these vector fields,
\[
 A_\eta\chi^a=0,\qquad A_\eta T=\eta(\chi).
\]
Any two orders reach the same terminal readings of all four reference fields exactly. This is a feedback law, with the energetic interpretation of (3). An implementation as a closed Hamiltonian off the charge surface would have extra terms. In particular \(A_\eta\) cannot be a Hamiltonian vector field on a full unconstrained open set of the original phase space. Prescribed reference rates would make its Hamiltonian linear in \(\Pi_0\) and independent of the \(\Pi_a\), up to a functional independent of all four momenta. The metric rate would then be independent of their spatial derivatives. Instead \(A_\eta h=N C_P+\mathcal L_\xi h\) involves the first derivatives of the reference momenta through \(\partial_i \xi^j\), with nonzero coefficients by the invertibility following (3). This test can therefore be used either as a distinct control hypothesis with an actuator, or on the charge surface where (3) is already satisfied.

Suppose an inaccessible order choice between \(A_\eta\) and \(A_\rho\) has the consequence that all other relational configurations and momentum densities agree to \(o(s^2)\) for the two orders. All references agree exactly. In the fixed rod chart this yields \([A_\eta,A_\rho]=0\) on those data. Reference momentum densities must be included in the test. With only configuration readings, restrict the conclusion to the configuration part below.

### Accounting for the varying lapse and shift

Write \(M=N_\eta,\ N=N_\rho,\ \xi=\xi_\eta,\ \zeta=\xi_\rho\). At a state the bracket expands as
\[
 \begin{aligned}
 [A_\eta,A_\rho]&=[X_M,X_N]_{\rm fixed}
  +X_{\zeta(M)-\xi(N)+A_\eta N-A_\rho M}\\
 &\qquad +L_{[\zeta,\xi]+A_\eta\zeta-A_\rho\xi}.
 \end{aligned}                                                 \tag{15}
\]
Here \([X_M,X_N]_{\rm fixed}\) uses profiles independent of the varied phase point. The fixed-profile relations are \([X_M,L_\zeta]=X_{\zeta(M)}\), \([L_\xi,L_\zeta]=L_{[\zeta,\xi]}\), as follows from the Poisson convention of Section 1. The new terms in (15) are exactly the variations of the profiles in the two derivatives of a composition of vector fields. Hence the bare commutator must be respectively a normal and a spatial displacement with some coefficients \(n,w\).

For any fixed profiles, direct differentiation of the reference rates gives
\[
 [X_M,X_N]s^A=k_A\, r_A(\Omega^\sharp),\qquad
 k_A=\partial_{u_A} g_A,\qquad \Omega=N\,dM-M\,dN.
\]
Let \(R\) have the four rows \(r_A\), and \(K_*=\operatorname{diag}(k_A)\). On a neighborhood with \([e\ R]\) invertible, the only possible displacement coefficients are
\[
 n=\lambda\,\Omega^\sharp,\quad w=B\,\Omega^\sharp,\qquad
 K_*R=e\lambda+RB.                                             \tag{16}
\]
Here \(\lambda\) is a covector and \(B\) an endomorphism of the local tangent space. They are fixed by the local fields, independent of the two profiles. Because (16) holds on a neighborhood, their derivatives determine the Lie derivatives of other fields.

### A finite catalog of positive commands

On a bounded rod patch take \(\rho=1\). Use nine choices \(\eta=1+\epsilon p(y)\), with \(p\) one of the three linear and six quadratic monomials in \(y\). Take \(\epsilon\) sufficiently small to keep every command positive. The corresponding
\(\Omega=V^{-2}d\eta\) and \(S=\nabla_{(i}\Omega_{j)}\) span all three first and six symmetric second derivatives at every point of the patch. The reason is that the map from the first and second derivatives in rod coordinates to \((\Omega,S)\) is triangular with invertible diagonal blocks. Linear combinations are taken only among identities evaluated on the same state. They do not prescribe actual negative commands.

For the minimal argument list of Section 1 the configuration commutators involve only \(\Omega,S\). Indeed \(X_N h=N C_P\), \(X_N\phi=N C_p\), and the first variations of the rates have at most two derivatives of a profile. Antisymmetrization removes undifferentiated products, and \(N\nabla^2 M-M\nabla^2 N=S\). At a combination with \(\Omega=0\), the antisymmetric derivative of \(\Omega\) also vanishes in this catalog because \(d\Omega=d\log(V^{-2})\wedge\Omega\). Therefore the commutator on \(h\) at that point must be \(BS+SB^\top\) in an orthonormal frame.

### Eliminating the residual normal displacement without aligning the clocks

The actual metric Hessian response at fixed \((h,P,X,\phi,p,q)\) is independent of the reference settings. The reference energies carry no metric derivatives, and their first metric variation contains no differentiated lapse. The map \(B\mapsto[S\mapsto BS+SB^\top]\) is injective. A kernel element is skew by taking \(S=I\), and must commute with every symmetric \(S\), so vanishes.

Assume that the same tuples can be tested under small joint rotations of all four reference gradients at fixed \(u_A,t_A\), with any necessary adjustment of the derivatives of \(P\). This follows, for example, from open local constrained templates. It can instead be required directly on an unconstrained tested family. In (16) replacing \(R\) by \(RO\) transforms \(B\) to \(O^\top B O\). Since the metric test fixes \(B\), it must commute with these rotations, hence \(B=k_*I\). Each row of (16) now reads
\[
 (k_A-k_*) r_A=e_A\lambda .
\]
Whenever two nonparallel reference gradients have nonzero \(e_A\), this forces \(\lambda=0\). If all gradients are nonzero, all \(k_A=k_*\). Extend by continuity to limits of these tests. Independent local variations of \((u_A,t_A)\) at fixed central data and overlapping reference settings across nearby central tuples make \(k_*\) a common constant on a connected open branch. Assume the constant is positive, for example by coverage approaching a rest point. The density argument below also determines its sign on any active branch with the energy conditions of Section 1.

Consequently the only inferred displacement on configurations is \(w=k_*\,\Omega^\sharp\). The symmetric derivative of \(\Omega\) suffices for the metric Lie derivative since \(k_*\) is constant.


## 11. Closing the finite catalog test

From the last section, \(g_A=k_*u_A+b_A(t_A)\) locally. Subtract \(D[k_*\Omega^\sharp]\) from the bracket (8), holding \(N,M\) fixed as in (15). The only remaining dependence on the reference fields is \(\sum_A\int\mu b_A(t_A)\Omega_i r_A^i\). The reference momentum densities in the comparison require zero excess over the spatial relabeling. At \(\Omega=0\) and arbitrary symmetric derivative \(S\), the excess on \(\Pi_A\) is
\[
 \mu S_{ij}\left[b_A h^{ij}+b_A' r_A^i r_A^j\right].
\]
A rank-one projector perpendicular to \(r_A\) forces \(b_A=0\). This argument uses the current (10) before any gravity classification. It follows that \(k_*=g_A/u_A>0\) on active settings by the rest and convexity conditions, with extension by continuity. Choose units \(k_*=1\).

On a branch covering open central tuples and compatible \(\nabla q\), the configuration proof in *The Cost of Measuring Geometry*, Sections 21–23, now applies to the minimal derivative class with a regular Legendre transform. Its tests use only \(\Omega=0,S\) arbitrary and \(\Omega\) arbitrary, \(S=0\). Both are supplied by the finite catalog. To check this last assertion for each test, at the evaluation point the bare configuration loops depend only on these two tensors. One may represent them there by \(N=1,M=0\) with \(dM=\Omega,\ \nabla^2 M=S\) in the *computation*. This does not require the hardware to command that pair of bare profiles. The calibrated displacement also uses just these tensors on configurations.

After removal of the spatially covariant canonical boundary terms, the residual current in (8) beyond \(D[\Omega^\sharp]\) is \(J_{\rm res}^i=U_p U_{q_i}-p q^i\) for the optional scalar Hamiltonian \(U(\phi,p,q)\). The same comparison on its momentum density at \(\Omega=0\) gives \(\mu S_{ij}\partial_{q_j}J_{\rm res}^i=0\). Rotational covariance makes \(J_{\rm res}^i=f(\phi,p,|q|^2)q^i\). The projector perpendicular to \(q\) gives \(f=0\) for \(q\ne0\), and smoothness covers \(q=0\). This is the scalar boost equation. With no coupled scalar the residual is absent. Both density tests have only the stated finite derivative dependence after the indicated cancellations.

The now exact bracket gives the metric momentum correction in Section 7. Its absence for all three independent \(\Omega\) forces \(\mathcal D_i=0\). If the tested family remains in the family under these feedback advances, tangency tested against \(D[w]\) then gives \(\mathcal H\partial_i(\eta/V)=0\) for every catalog member. Subtracting \(\eta\) times the identity for \(\rho=1\) gives \(\mathcal H\,\partial_i\eta/V=0\). Since the linear command gradients span, \(\mathcal H=0\). In using \(D[w]\) here, \(w\) is a fixed mathematical test field. No additional physical command is applied.

### Exact local converse for material commands

On an invariant charge surface obeying (13), the first term of (15) is a spatial displacement, including on the momenta because the correction in Section 7 is zero. Every other term is already a normal or spatial displacement. But the bracket annihilates all four references identically by \(A_\eta T=\eta(\chi),\ A_\eta\chi=0\). Invertibility of \([e\ R]\) forces both total displacement coefficients to vanish. Hence the continuously sampled feedback vector fields commute on that surface. If they admit sufficiently smooth unique local flows there, they commute for finite times on their common domain. One can prove the last step by differentiating the pushforward of either vector field under the flow of the other and using uniqueness of the resulting evolution. It requires the relevant differentiability of those flows in field space.

The converse explains the difference from (14). A fixed endpoint prescribed in material readings supplies the common terminal clock. Merely ordering two coordinate lapse functions does not.

## Relation to earlier work

The use of material reference fields and of constraints adapted to their readings is established in canonical gravity. Relevant primary references include Brown and Kuchař, *Dust as a Standard of Space and Time in Canonical Quantum Gravity*, Dittrich, *Partial and Complete Observables for Canonical General Relativity*, and the discussion of phase-space dependent profiles in *Hypersurface deformations*. The classical reconstruction question is closely related to Teitelboim, *How Commutators of Constraints Reflect the Spacetime Structure* and Hojman, Kuchař and Teitelboim, *Geometrodynamics Regained*.

The latch experiment and local support calculations are specific mathematical constructions under the indicated assumptions. No claim of historical priority, empirical realization, global solution theory or machine-verified proof is made. The accompanying Python script checks finite symbolic identities, including the latch transformation, pulse sensitivities, current signs and command rank.

