# Audit of the spectral cut induction

This appendix supplies one missing step in the orbit induction and checks the passage from finite matrices to generic Hermitian parameters. It uses the notation of the spectral proof. No claim about continuum fields is needed here.

## 1. Four missing columns in the joint orbit

Write \(D=2^n\), \(b=1+3n\), and \(O\) for the complex one-body space including the identity on the old system. Let \(G\) have simple eigenvalues \(E_i\) with distinct ordered nonzero gaps. Use orthonormal eigenvectors written \(i,j,k\), and assume that \(Oi\) and \(Oj\) have dimension \(b\) each and form a direct sum when \(i\ne j\). Take a parent operator \(A\) with every off-diagonal entry in this basis nonzero. The enlarged Hamiltonian is
\[
 G_\epsilon=\begin{pmatrix}G&\epsilon A\\
                       \epsilon A&G+tI\end{pmatrix}.
\]
Avoid the finitely many coincident energies at \(\epsilon=0\). The two eigenvectors continuing \(i0,j1\) have first-order corrections in the opposite layers only,
\[
 (i,\epsilon v_i)+O(\epsilon^2),\qquad
 (\epsilon v_j,j)+O(\epsilon^2),\qquad
 v_i=(E_i-G-t)^{-1}Ai,\quad v_j=(E_j+t-G)^{-1}Aj .
\]

At zero coupling the joint one-body image is \(W_0\oplus W_1\) with
\[
 W_0=Oi+\mathbb C j,\qquad W_1=Oj+\mathbb C i.
\]
These have dimension \(b+1\) each. The desired dimension is \(2(b+3)\), so **four** independent columns must be recovered. The opposite-layer projector and the directed leaf matrix unit from layer 1 to layer 0 both kill \(i0\). Applied to its continued vector and divided by \(\epsilon\), they supply respectively \(v_i\) in layer 1 and \(v_i\) in layer 0. The two analogous columns for \(j1\) supply \(v_j\) in both layers. Avoiding the old subspaces separately does not prove independence of this pair. The following argument does.

## 2. Paired-pole lemma

Let \(P\) be the quotient by either \(W_0\) or \(W_1\). Both \(i,j\) disappear. Put \(m=D-2\), \(t_k=E_i-E_k,\ u_k=E_k-E_j\) for \(k\notin\{i,j\}\), and \(\sigma(t)=E_i-E_j-t\). Then \(\sigma(t_k)=u_k\), and the two lists together contain \(2m\) distinct points by the gap assumption. Form the vector polynomials
\[
 F(t)=\prod_k(t-t_k)Pv_i(t),\qquad
 J(t)=\prod_k(t-u_k)Pv_j(t).
\]
Both have degree at most \(m-1\). Their values \(F(t_k)\) and \(J(u_k)\) are nonzero scalar multiples of the same vector \(Pk\), even if \(Pk\) itself vanishes. In particular the values of \(F\) span the full quotient, of dimension \(D-b-1\).

Suppose the rational pair were dependent identically. Then \(F\wedge J=0\) identically. At \(u_k\), \(F(u_k)\wedge J(u_k)=0\) implies \(F(u_k)\wedge F(t_k)=0\), also in the case \(Pk=0\). Thus \(F(t)\wedge F(\sigma(t))\) vanishes at all \(2m\) points. Its degree is at most \(2m-2\), so it vanishes identically. Center at \(t_*=(E_i-E_j)/2\) and write
\[
 F(t_*+z)=B(z^2)+z C(z^2).
\]
The reflection gives \(B(w)\wedge C(w)=0\) for all \(w\). If \(B\) is not identically zero, all values of \(F\) lie in the span of the coefficients of \(B\), first generically and then everywhere by polynomial continuation. If \(B=0\), use \(C\) instead. Therefore their span has dimension at most
\(\lfloor(m-1)/2\rfloor+1\). This contradicts \(D-b-1>\lfloor(D-3)/2\rfloor+1\) for \(n\ge7\).

The pair is therefore independent modulo each \(W\) for all but finitely many real \(t\). Choose one \(t\) avoiding both exceptional sets and the crossings. The four divided columns join a basis of the zero-order image to give full rank by continuity. This completes the joint orbit induction.

## 3. Transfer and cut checks

**Certificates.** In the real signed-permutation basis \(I,X,Z,XZ\), every integer coefficient lift of the finite matrix lies in the complexification of the requested graph family. A one-dimensional left and right kernel at a finite root \(t\), with \(w^\top v\ne0\), implies that this root is simple. Indeed the adjugate is a nonzero multiple of \(v w^\top\), with nonzero trace. One can transfer the nonzero ranks directly using a prime above the certificate prime in a splitting field of the lifted monic characteristic polynomial. Its roots are algebraic integers. Reduction of the split factorization shows that every simple finite root is the reduction of one simple lifted root. Its projector is the adjugate divided by the characteristic derivative, which is a unit at that prime. Choose nonvanishing columns and rows to represent its eigenvectors. The nonzero minors therefore remain nonzero in characteristic zero. If other lifted eigenvalues are repeated, perturb inside the complex graph family to a fully simple spectrum, keeping the selected simple eigenlines by continuity. The diagonal one-body family contains simple spectra so such perturbations are available.

**Genericity.** On the simple-spectrum locus the ordered-root cover is finite and étale. Full symmetric monodromy makes it connected, and smoothness then makes it irreducible. A nonzero rank minor on a labeled chart gives a proper algebraic rank-failure set on the cover, using projectors or all possible eigenvector charts. Its image is proper because the map is finite and preserves dimension. This justifies simultaneous genericity for every choice of labels. The Hermitian real form is Zariski dense in its complexification. At a Hermitian Hamiltonian, the complex kernel of the projector commutator is the complex span of its Hermitian kernel, by taking Hermitian and anti-Hermitian parts separately. This last property is what permits the compactness arguments to use Hermitian operators.

**Single line.** Once the old direct-pair property is established, the pole of \(v_i\) at \(t=E_i-E_j\) has residue a nonzero multiple of \(j\). Thus \([Oi,\ O v_i]\) has full rank generically after scaling just the second block by the pole factor. In the limiting one-line argument the upper component of the continued vector changes by \(O(\epsilon^2)\) with the indicated choice of phase. Quotienting the lower equation by \(Oi\) *before* division by \(\epsilon\) removes the unknown \(L_\epsilon i\) exactly, without assuming differentiability of the normalized candidate operators.

**Nontrivial cuts.** For each \(i\), injectivity of \(O\to Oi\) implies that the rows indexed by \(k\ne i\) of the evaluation in an eigenbasis have rank \(b-1\), since the kernel consists of scalar operators. At least one set of \(b-1\) rows is independent, and the labeled transfer gives all such sets generically. For any proper cut a source in the smaller component has at least \(D/2\ge b-1\) targets in the complement for \(n\ge6\). In the leaf argument with disjoint \(S,J\) and \(|J|\le2\), there are at least \(D-|J|-1\ge b-1\) off-diagonal targets outside \(J\) for a source in \(S\). Therefore \(L\) is scalar and \(Li\in\operatorname{span}J\) forces that scalar to vanish. When the old graph has six sites and the new selected dimension is two, the coupled certificate is essential. For larger dimensions use the two-line old certificate on \(J\), then the one-body cut test on \(B_0-B_1\).

After subtracting the affine terms with their limiting coefficients, the limiting operator is \(\operatorname{diag}(0,dI)\). Collect the continued cross-cut elements against all bras in the second layer outside \(J\). The moving bras times the limiting operator applied to \(i0\) contribute zero at first order. With bounded normalized candidates the remaining error from those bras is \(o(\epsilon)\). Consequently
\[
 L_\epsilon i+\epsilon d v_i\in
       \operatorname{span}J+o(\epsilon)
\]
where the error is measured by the orthogonal projection onto the complement. Passing to the quotient by \(Oi+\operatorname{span}J\) removes the first term exactly. Varying \(t\), the residues of \(v_i\) span at least \(D-1>b+|J|\), so choose one nonexceptional \(t\) before taking the sequence. This forces \(d=0\), contradicting the nonzero normalized limit orthogonal to \(I,G_0\).

I found no additional obstruction to the finite-dimensional argument after accounting for the four joint orbit columns and making these transfer qualifications explicit.

