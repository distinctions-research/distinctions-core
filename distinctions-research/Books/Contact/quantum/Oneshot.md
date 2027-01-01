# One hidden contact and the seven-qubit threshold

Technical appendix · 29 December 2026

## 1. A stronger spectral statement

A connected graph on the physical qubits specifies the possible interactions of a live Hamiltonian \(G\). A different graph, on the *energy eigenstates* of \(G\), records which transitions a proposed contact \(C\) can induce. This appendix proves that every two eigenstates have many common destinations unless \(C\) is affine in \(G\). As a result, in a specified experiment with a single hidden contact, no perfectly distinguishable bit survives any nonaffine coupling. The statement includes mixed-state encodings and arbitrary finite spectator systems that initially carry no distinguishable record of the chosen bit on their own.

Let \(D=2^n\), and let \(\mathcal T_n\) be the real vector space of all Hermitian terms on at most two qubits, including the identity and **every** pair. Its dimension is \(m_n=1+3n+9\binom n2\). The allowed space for \(G\) includes every one-site term and every two-site term on edges of the given connected graph, with independent coefficients. Generic means outside a proper real algebraic subset of this space. It need not include a conditionally sampled family with additional exact symmetries.

Use the energy basis of a generic \(G\). For \(C\in\mathcal T_n\) set
\[
 N_C(i)=\{k\ne i:\langle k|C|i\rangle\ne0\},\qquad
 q_n=3n^2-n-22,\qquad L_n=D-1-q_n.
\]

**Theorem 1.** For every connected physical graph and \(n\ge7\), a generic \(G\) has the following property simultaneously for all \(C\in\mathcal T_n\). Choose distinct centers \(i,j\) and disjoint sets \(A,B\) of other labels, with \(|A|+|B|=q_n\). Then
\[
 \left.
 \begin{aligned}
 C_{ki}&=0 &&(k\in A)\\
 C_{kj}&=0 &&(k\in B)
 \end{aligned}
 \right\}
 \quad\Longrightarrow\quad C=\lambda G+\nu I .
 \tag{1}
\]
There is **no condition** on the entry \(C_{ij}\).

For any nonaffine \(C\), this implies
\[
 |N_C(i)\cap N_C(j)|\ge L_n \quad\text{for every }i,j.           \tag{2}
\]
Indeed each label other than \(i,j\) that fails to be a common neighbor can be assigned to one of the centers where the corresponding entry is zero. There can be at most \(q_n-1\) such labels. For \(i=j\), apply the distinct-center conclusion with any other center.

| Qubits | Levels \(D\) | Tested zero entries \(q_n\) | Guaranteed common neighbors \(L_n\) |
|---|---|---|---|
| 7 | 128 | 118 | 9 |
| 8 | 256 | 162 | 93 |
| 9 | 512 | 212 | 299 |
| 10 | 1024 | 268 | 755 |

The lower bounds on common neighbors are sufficient bounds. Their optimality is open here. The onset at seven is sharp against the six-site case in §8.

## 2. Why one labeled certificate suffices

We recall the spectral permutation argument, as its quantifiers matter. Complexify the coefficients of the allowed Hamiltonians. Over the simple-spectrum locus, ordering the eigenvalues gives a finite covering. On this cover the projectors are algebraic via
\[
 P_i=\prod_{j\ne i}\frac{G-E_jI}{E_i-E_j}.
\]
For every connected physical graph the eigenvalue permutations obtained by analytic continuation generate \(S_D\).

**Proof.** It suffices to use a spanning tree. The two-qubit tree permits arbitrary complex matrices, hence all permutations, for example by using companion matrices with freely moving distinct roots. Suppose the assertion for an old tree. First, all ordered nonzero energy gaps are generically distinct. If an equality between two different ordered gaps held identically for one labeling, every permutation would give another identity. The resulting nonzero, sum-zero coefficient vector in a linear relation among the eigenvalues has two unequal entries. Subtracting its transposition forces two eigenvalues equal. Second, any fixed nonscalar Hermitian one-site matrix \(A_0\) generically has every off-diagonal entry nonzero in the energy basis. Otherwise permutation gives \(P_i A_0P_j=0\) identically for all \(i\ne j\), which contradicts the existence of a one-site term that does not commute with it.

Choose an old Hermitian \(G\) with these properties. Add a leaf at the site of \(A_0\), using the allowed block matrix
\[
 G_\epsilon=\begin{pmatrix}G&\epsilon A_0\\
                        \epsilon A_0&G+tI\end{pmatrix}.          \tag{3}
\]
For \(\epsilon=0\), each crossing at \(t_0=E_i-E_j\ne0\) has just the two colliding labels \(i0,j1\). In this two-dimensional spectral cluster the discriminant has expansion
\[
 (t-t_0)^2+4\epsilon^2 |(A_0)_{ij}|^2+
 O((|t-t_0|+|\epsilon|)^3).
\]
The leading term follows by projecting the first-order perturbation to the colliding plane. The separated complement contributes only second and higher order corrections to that matrix. Set \(t-t_0=\epsilon z\) and divide by \(\epsilon^2\). Both roots at \(\epsilon=0\) are simple in \(z\), giving nearby simple discriminant zeros for sufficiently small nonzero \(\epsilon\). Circling one interchanges the pair. Travel from a common base along the \(\epsilon=0\) line avoiding other crossings, then inside the isolated two-level neighborhood. The resulting transpositions join every \(i0\) to every \(j1\) except its own matched label. This bipartite graph is connected, so the transpositions generate all permutations. This proves the induction.

Consequently a nonzero rank minor at one labeled simple-spectrum point is generically nonzero for every relabeling of its index pattern. One way to see this is to take its product over the finite cover after analytic continuation. Each factor is a nonzero function on the connected cover. The product descends to a nonzero rational function of the original coefficients. Clear denominators. The real Hermitian coefficient slice is Zariski dense in the complexified space by the polynomial identity theorem in each coordinate. The generic rank therefore holds also there. Finitely many patterns can be enforced simultaneously.

In using this argument for (1), impose **both directions** of every zero, \(P_k C P_i=0\) and \(P_i C P_k=0\), and similarly at \(j\). Over the Hermitian slice they are equivalent as adjoints. Over the complexification both equations are essential. A full rank witnessed in this complex-linear system proves the Hermitian assertion. Conversely, on a Hermitian witness its complex kernel is the complexification of the real Hermitian kernel since it is closed under taking adjoints.

## 3. Seven-site certificates

The package includes **oneshot.py**, **double_stars.json** and the shared **core/seven.py**. The verifier needs only Python and NumPy. It checks 67 exact rank certificates covering 11 trees and all 60 sizes of the larger set, \(59\le |A|\le118\). The two sites designated as centers are energy labels, independent of the tree vertices.

### Construction and independent checks

Use the prime \(p=1009\) and the product basis \(I,X,Z,XZ\) for the complexified local operator spaces. The last basis matrix is skew-symmetric. Transposes use its sign as recorded by the array \(T\) in the shared script. For each tree the integer seed constructs a matrix \(M\) with only the permitted terms by the deterministic recipe in **core/seven.py**. Generic complexification allows these witnesses to be nonsymmetric. The solver space for \(C\) always contains all 211 operators.

A certificate stores the seed, two distinct field elements \(i,j\), a list of monic polynomials \(f_r\) in ascending coefficient order and two disjoint index sets \(S_A,S_B\). The verifier checks that
\[
 f(x)=(x-i)(x-j)\prod_r f_r(x)
\]
has degree 128, is coprime to its derivative and is the characteristic polynomial of \(M\). For the last check it finds a cyclic vector \(v\) by testing coordinate vectors, verifies independence of \(v,Mv,\ldots,M^{127}v\) and verifies \(f(M)v=0\). Thus the recurrence has full degree and coincides with the characteristic polynomial. All roots are distinct in a splitting field. No factor is required to be irreducible.

For \(t=i\), let \(q_t(x)\) be the product of \((x-i)(x-j)\) and all \(f_r\) with \(r\notin S_A\). Define \(q_j\) using \(S_B\) instead. Both centers themselves are exempt in both products. Let \(v_t,w_t\) be right and left eigenvectors, using \(M^\top w_t=t w_t\). For each center stack the two column systems
\[
 q_t(M)\,C v_t=0,\qquad
 q_t(M)^\top C^\top w_t=0 .                                    \tag{4}
\]
At any root assigned to the center, the polynomial is nonzero. At each other eigenvalue it vanishes. By the spectral decomposition, (4) is therefore precisely the bidirectional zero test on the assigned labels. Polynomial filtering avoids representing the splitting field numerically.

The verifier obtains rank 209 for the stacked \(512\times211\) coefficient matrix over \(\mathbb F_{1009}\). The two kernel directions \(I,M\) are independent and unavoidable. All entries are computed with signed 64-bit integers. Reduced products of length at most 211 are below \(211p^2\). In the elimination routine a nonpivot entry receives at most 211 products of residues before reduction. The coefficient loops and polynomial arithmetic likewise reduce before any 64-bit limit is approached.

### Coverage and lifting

Let \(a=\sum_{r\in S_A}\deg f_r\), \(b=\sum_{r\in S_B}\deg f_r\). The minor certifies (1) for all larger zero sets containing these two patterns. By the permutations from §2 it covers each larger-center size in
\[
 [\max(59,a),118-b]\cap\mathbb Z.
\]
The union is verified separately for each tree, without an interpolation assumption about intermediate sizes. For example, on the first tree the intervals are \(105\)–\(118\), \(62\)–\(75\), \(87\)–\(100\), \(76\)–\(89\), \(94\)–\(107\) and \(59\)–\(72\).

For the characteristic-zero lift, use the same integer combination of the permitted basis matrices. Its monic characteristic polynomial is squarefree over \(\mathbb Q\) because the discriminant is nonzero modulo \(p\). In a splitting number field take a prime over \(p\). The roots are algebraic integers and remain distinct modulo that prime. Match them by reduction to the labeled roots used in (4), and form the polynomials \(q_t\) over the number field as products of the corresponding linear factors. Spectral projectors have denominators invertible at the prime. A nonzero reduced \(209\)-minor of the spectral zero system therefore lifts to a nonzero minor in characteristic zero. Equivalently use (4) with lifted eigenvectors obtained from nonzero projector columns and rows, whose reductions differ from the verified eigenvectors only by invertible scalar factors. The rank is then the same over the complex numbers after embedding the number field. Section 2 gives the desired generic conclusion. Restriction to trees gives witnesses on every connected graph by setting the additional couplings to zero for the witness only.


## 4. An auxiliary two-vector rank lemma

Let \(\mathcal O_n\) be the complex space of one-site operators including scalars, with \(b_n=1+3n\). For generic \(G\) and every pair of distinct energy vectors \(e_i,e_j\),
\[
 (L,M)\longmapsto L e_i+M e_j,\qquad
       (L,M)\in\mathcal O_n\oplus\mathcal O_n
 \quad\text{has rank }2b_n.                                   \tag{5}
\]
For \(n=7\) this is the rank 44 test of **core/seven.py** on every tree. Here only the two selected roots must be simple. The verified one-dimensional right and left kernels with nonzero pairing make each corresponding adjugate have nonzero trace, certifying a simple root. Lift their projector columns by the argument in §3, using the adjugate divided by the derivative of the characteristic polynomial. If another root upstairs is repeated, a small complex perturbation preserves the two simple lines and their witnessed rank while reaching the simple-spectrum locus, since the graph family contains diagonal matrices with simple spectrum. Apply §2. We prove the induction in detail since there are four disappearing columns when the new coupling goes to zero.

Use (3), and put *both* selected centers in the upper layer, \(i0,j0\). Write \(b=b_n\), \(U=\mathcal O_n e_i+\mathcal O_n e_j\), so \(\dim U=2b\), and let \(P\) be the quotient map by \(U\). Generically \(P e_k\ne0\) for every \(k\notin\{i,j\}\). Indeed there is at least one by dimension, and the nonzero rank after adjoining a third column transfers to all other labels by §2. The perturbed energy vectors have expansions
\[
 e_{i0}(\epsilon)=
 \binom{e_i}{\epsilon v_i(t)}+O(\epsilon^2),
 \qquad v_i(t)=(E_i-G-tI)^{-1}A_0 e_i ,
 \tag{6}
\]
and likewise for \(j\). Choose real \(t\) away from the layer crossings. The formula follows by projecting the first-order eigenvector equation to the lower layer.

**Claim.** For generic \(t\), \(P v_i(t)\) and \(P v_j(t)\) are independent.

Suppose their exterior product vanishes identically. At the pole \(\alpha_k=E_i-E_k\), \(k\notin\{i,j\}\), the first vector has a nonzero residue proportional to \(P e_k\). The second is regular by distinct gaps. Thus \(P v_j(\alpha_k)\) is a multiple of \(P e_k\). Choose \(2b+1\) such distinct indices \(k\) and disjointly \(2b+1\) other indices \(\ell\) avoiding \(i,j\). This is possible since \(D-2\ge4b+2\) for all \(n\ge7\).

For each chosen \(k\), subtract from \(v_j(\alpha_k)\) a scalar times \(e_k\) to put the result in \(U\). On the chosen \(\ell\) coordinates the resulting square array is
\[
 \left[\frac{\langle e_\ell,A_0 e_j\rangle}
 {E_j-E_\ell-\alpha_k}\right]_{\ell,k}.
\]
Every numerator is nonzero. After row rescaling this is a Cauchy matrix with two disjoint sets of distinct parameters, hence nonsingular. For a direct proof, a vanishing column combination gives a rational function \(\sum_k a_k/(x-\alpha_k)\) with \(2b+1\) distinct zeros at \(x=E_j-E_\ell\). Clearing denominators gives a polynomial of degree at most \(2b\), so every residue is zero. The array therefore has rank \(2b+1\), impossible for vectors in \(U\). This proves the claim.

At zero coupling, the upper outputs of the one-site map span \(U\) and the lower outputs span \(\operatorname{span}\{e_i,e_j\}\). Each input has two missing leaf operators, \(|1\rangle\langle1|\) and \(|0\rangle\langle1|\). Divide their four columns by \(\epsilon\). By (6) these supply \(v_i,v_j\) in the lower and upper layers respectively. They are independent modulo \(U\), hence also modulo \(\operatorname{span}\{e_i,e_j\}\). The resulting rank is \(2b+2+4=2b_{n+1}\). A nonzero minor persists at small nonzero \(\epsilon\). Section 2 transfers the result to all pairs. This completes the induction.

## 5. Induction for the two centers

Assume (1) for \(n\ge7\). Then \(q_{n+1}=q_n+2b_n\). Fix a desired split of \(q_{n+1}\) labels between distinct centers. Use the block matrix (3) and take the centers \(i0,j0\). The larger share contains at least \(2b_n\) labels since \(q_n\ge2b_n\). Call its center \(i0\).

Choose \(k\ne i\) among the old labels. By (5), some set \(R\) of \(2b_n\) energy coordinates retains the full rank of \((L,M)\mapsto L e_i+M e_k\) after projection \(\Pi_R\). Place exactly those labels in the lower layer as zeros for \(i0\). Place the remaining \(q_n\) zeros in the upper layer with the required residual split, avoiding both centers. There is room because \(q_n\le D-2\). By (6), as \(t\) approaches \(E_i-E_k\), a scalar multiple of \(v_i(t)\) tends to \(e_k\) up to a nonzero constant. Hence choose a nearby real \(t\) away from every crossing such that
\[
 (L,M)\longmapsto\Pi_R(L e_i+M v_i(t))
 \quad\text{is injective on }\mathcal O_n\oplus\mathcal O_n.   \tag{7}
\]
The use of the near crossing here proves a minor is nonzero. No exact collision is used for the contact test.

Suppose a sequence \(\epsilon\to0\) admitted extra Hermitian contacts obeying the stated zeros. Choose \(C_\epsilon\) of unit Hilbert–Schmidt norm orthogonal to \(I,G_\epsilon\). Pass to a converging subsequence. Its limit has block form
\[
 C_0=\begin{pmatrix}B_0&L^\dagger\\L&B_1\end{pmatrix},
 \quad B_0,B_1\in\mathcal T_n,\quad
 L,\ B_1-B_0\in\mathcal O_n .
\]
These restrictions follow by separating terms that contain the leaf from terms that do not. At the limit, the upper-layer zeros give \(B_0=\lambda G+\nu I\) by the induction hypothesis. The lower-layer zeros give \(\Pi_R L e_i=0\), hence \(L=0\) by (7).

Subtract \(\lambda G_\epsilon+\nu I\) from the whole sequence. This preserves every required off-diagonal zero. The resulting \(\widetilde C_\epsilon\) has limit \(\operatorname{diag}(0,B')\) where \(B'\in\mathcal O_n\), including the possible scalar contribution from \(t\). Denote its lower-left block by \(L_\epsilon\in\mathcal O_n\). The \(2b_n\) tested lower-layer matrix elements together give
\[
 0=\Pi_R L_\epsilon e_i
     +\epsilon \Pi_R B' v_i(t)+o(\epsilon).                    \tag{8}
\]
Indeed the perturbation of a tested bra multiplies \(\widetilde C_\epsilon e_{i0}(0)\to0\). The perturbation of its ket is given by (6). This argument requires no differentiability of the chosen contacts.

Project (8) onto the quotient by \(\Pi_R\mathcal O_n e_i\), then divide by \(\epsilon\). Equation (7) forces \(B'=0\). Thus the original limit was \(\lambda G_0+\nu I\), contradicting its unit norm and orthogonality to both directions. Some small nonzero coupling therefore witnesses full rank for the desired split. The permutation argument transfers the witness to every choice of labels, and spanning trees cover every connected graph. This proves Theorem 1.

In particular any contact sharing a proper nonempty reducing subspace with a generic \(G\) must be affine. A reducing subspace of the simple-spectrum \(G\) is a set of energy lines. Two vertices on opposite sides of a common reducing cut would have no common neighbor. This observation also connects the one-shot result to the permanently attached qubit in §7 of **Service.md**.


## 6. One hidden contact

Let \(F_{ki}=|k\rangle\langle i|\) in the energy basis. Consider any channel \(\mathcal E\) whose complex Kraus span contains \(F_{ki}\) for every directed edge of \(N_C\). For example suppose a single positive-probability branch contains the operators
\[
 e^{itG}V(s)e^{-itG},\qquad
 V(s)=e^{isG}e^{-is(G+C)} ,                                   \tag{9}
\]
with the unrecorded start \(t\) and duration \(s\) having joint support containing an open rectangle. A common final free unitary has been removed. Such a family represents one interval of additional coupling during free evolution. The same reasoning works with either sign of \(C\) or a random sign. It also works with any analytic \(V\) on a connected parameter interval extending to zero, with \(V'(0)\) a nonzero scalar multiple of \(C\). The timing law must describe an actual channel with inaccessible labels after all accessible records are included.

For fixed \(s\), distinct nonzero gaps make the functions \(1,e^{it(E_k-E_i)}\), \(k\ne i\), linearly independent on an open \(t\) interval. This follows by differentiating through the Vandermonde system at an interior point. The coefficients \(V(s)_{ki}F_{ki}\) therefore belong to the operator span. Since \(V'(0)=-iC\), every requested edge has a nonzero coefficient somewhere in any open duration interval. For a continuum of Kraus matrices, the support of their integrated positive Choi matrix contains each vectorized matrix on the support of the law by continuity. This proves the Kraus span premise. An alternative is a single jump proportional to \(e^{itG}C e^{-itG}\) with an open interval of hidden start times and any trace-preserving completion. No duration parameter is then necessary.

**Theorem 2.** For the generic networks of Theorem 1 and nonaffine \(C\), every such channel has no perfectly distinguishable pair of outputs. In fact it strictly contracts trace distance by a common input-independent factor.

**Proof.** Let \(J\) be the Choi matrix with unnormalized entangled vector, and \(\eta>0\) its smallest *positive* eigenvalue. The vectorized edge units are orthonormal vectors in its range. Consequently
\[
 \mathcal E\ \succeq_{\rm CP}\
 \eta\sum_i\sum_{k\in N_C(i)} F_{ki}(\,\cdot\,) F_{ki}^\dagger . \tag{10}
\]
The symbol means that the difference is completely positive. For any two input densities \(\rho,\sigma\), take the trace of the product of the two positive lower bounds. Dropping the other positive contributions can only decrease it. Equation (2) gives
\[
 \operatorname{Tr}[\mathcal E(\rho)\mathcal E(\sigma)]
 \ge \eta^2\sum_{i,j}\rho_{ii}\sigma_{jj}
              |N_C(i)\cap N_C(j)|\ \ge\ \eta^2L_n .              \tag{11}
\]
Squared root fidelity dominates the trace overlap, so the trace distance is at most \(\sqrt{1-\eta^2L_n}\). Apply the same inequality to the normalized positive and negative parts of an arbitrary input difference to obtain
\[
 \frac{\|\mathcal E(\rho)-\mathcal E(\sigma)\|_1}{2}
 \le \sqrt{1-\eta^2 L_n}\,\frac{\|\rho-\sigma\|_1}{2}.             \tag{12}
\]
A final decoding channel cannot increase the left side. This proves the claim.

For the converse in the pulse model (9), if \(C=\lambda G+\nu I\), every energy projector is preserved. Thus the existence of even one perfectly retained bit in this specific model is equivalent to the affine conclusion. Arbitrary extra channels in a more general trace-preserving completion can of course erase a bit independently.

### What the conclusion protects against

Allow a finite untouched spectator \(R\), with initial live and spectator states \(\rho,\sigma\) that may be entangled. Denote the diagonal blocks in the live energy basis by \(\rho_{ii},\sigma_{jj}\), now positive matrices on \(R\). Exactly the same bound gives
\[
 \operatorname{Tr}\big[(\mathcal E\otimes\mathrm{id})(\rho)
                       (\mathcal E\otimes\mathrm{id})(\sigma)\big]
 \ge \eta^2 L_n\,\operatorname{Tr}(\rho_R\sigma_R).              \tag{13}
\]
Here each \(\operatorname{Tr}(\rho_{ii}\sigma_{jj})\ge0\), so the overlap estimate remains valid. The outputs can be orthogonal only if the two spectator marginals were already orthogonal. The argument also applies to \(r\) independent parallel uses by taking products of the edge units, with the coefficient \((\eta^2 L_n)^r\). It allows arbitrary entangled encodings across all the uses. It makes no assumption of an externally provided code or decoder. In the language of zero-error communication the Kraus products span the full matrix algebra, since \(F_{ki}^\dagger F_{kj}=|i\rangle\langle j|\) for a common neighbor \(k\).

A nonzero error is weaker than a large error. Neither the smallest Choi eigenvalue nor the energy resolution is uniformly controlled by graph connectivity alone. Arbitrarily small departures from an affine \(C\) can leave an excellent approximate bit.

## 7. Quantitative version using the energy entries directly

A fixed generic \(G\) gives a useful control on small off-diagonal entries. For each assignment in (1) take the minimum Euclidean norm of its listed entries over Hermitian \(C\in\mathcal T_n\) with \(\|C\|_2=1\) orthogonal to \(\operatorname{span}\{I,G\}\). Let \(\zeta\) be the minimum over all assignments. It is positive by Theorem 1 and compactness. Write \(\delta=\operatorname{dist}_2(C,\operatorname{span}\{I,G\})\).

Given distinct \(i,j\), order the \(D-2\) remaining labels by increasing
\(m_k=\min(|C_{ki}|^2,|C_{kj}|^2)\). Assign each of the first \(q_n\) labels to its smaller entry. Affine components do not affect these entries. Thus their sum is at least \(\zeta^2\delta^2\). The \(q_n\)-th entry and every later one must be at least \(\zeta^2\delta^2/q_n\). Consequently every pair has at least \(L_n\) common destinations on which **both** transition amplitudes are at least \(\zeta\delta/\sqrt{q_n}\). Again a distinct second center supplies the same guarantee when \(i=j\).

For a single jump \(e^{itG}C e^{-itG}/c\), \(c\ge\|C\|_\infty>0\), suppose the channel includes its integrated completely positive term for a probability law of \(t\) with interval support. Let \(g>0\) be the least eigenvalue of the Gram matrix of the distinct gap characters including the zero frequency. It is positive by the linear independence used in §6. Factoring that Gram matrix out of the Choi form yields a lower bound like (10), with the individual edge weights \(g|C_{ki}|^2/c^2\) in place of \(\eta\). Thus (11) holds with
\[
 L_n\left(\frac{g\,\zeta^2\delta^2}{q_n c^2}\right)^2
 \tag{14}
\]
on its right. An additional probability for the whole event multiplies (14) by the square of that probability. No uniform estimate of \(g\) for arbitrarily short start-time windows is implied.

## 8. Why six is different

On six qubits the space \(\mathcal T_6\) has real dimension 154. Fix one energy eigenvector of any simple-spectrum \(G\). Requiring it to be a \(C\) eigenvector imposes at most \(2(64-1)=126\) real linear conditions. The remaining space has dimension at least 28, so a nonaffine \(C\) exists preserving that line. Hermiticity preserves its orthogonal complement too. All pulses (9) preserve the bit consisting of the line versus its complement, for every choice of hidden times. This establishes sharpness at the step from six to seven within the unrestricted two-body class. Smaller allowed spaces for \(C\) could change that threshold.

The proof at seven relies on generic *independent* complexified interactions and the exact certificates. A network with translation symmetry, a conserved excitation number, a real-matrix restriction or a deliberately engineered code requires a separate analysis. Recoverable timing data or a different physical actuator changes the Kraus span. A bound on the number of qubits in each term is an independent physical assumption.

### Context and replay

The zero-error interpretation uses the channel framework of Duan, Severini and Winter. The trace-distance inequality used in (12) is the Fuchs–van de Graaf bound. The energy-basis rank argument and its exact computational certificates are supplied for review, without a priority claim.

From the root of the archive run **python core/seven.py** and **python quantum/oneshot.py** with assertions enabled. The former checks the two-vector base case. The latter verifies all polynomial and rank witnesses in **quantum/double_stars.json**. Neither the finite numerical examples in **quantum/check.py** nor a random-rank computation is used to prove (1).

