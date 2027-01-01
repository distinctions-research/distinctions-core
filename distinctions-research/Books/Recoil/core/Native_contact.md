# A quantum test of balance with one linearly coupled bit

Companion to §§45–47 of *What the Clock Gives Back*. The calculation uses the first word that reaches a forbidden subspace. The simpler physical coupling gives up the calibrated value of the ring experiment.

## 1. A finite-time read

Take arbitrary Hermitian live matrices \(G,C\) in dimension \(d\). Append one two-state instrument prepared at \(|0\rangle\). In units with \(\hbar=1\), use
\[
 H=I\otimes G+X\otimes C
\]
with \(X\) the Pauli flip. No operator function of the unknown generator is required in constructing the device. For the operational readout let each pointer level decay to its own terminal display with the same rate \(\kappa>0\), leaving the live vector untouched at capture. The jumps are \(\sqrt{\kappa}\,|\mathrm{display}\ j\rangle\langle j|\otimes I\), with the displayed subspace absorbing. Conditional on no exit, the evolution is unitary. The survival law is \(e^{-\kappa t}\) regardless of input. The display freezes a single bit at a random internal event.

Diagonalization of the flip gives the level-one amplitude for a unit input \(\psi\) as \(F(t)\psi\), where
\[
 F(t)=\tfrac12(e^{-it(G+C)}-e^{-it(G-C)}).
\]
The exact flag probability on any initial live density \(\rho\) is \(\mathrm{Tr}(\rho R_\kappa)\), where
\[
 R_\kappa=\int_0^\infty \kappa e^{-\kappa t}F^\dagger F\,dt
          =\tfrac12(I-\mathrm{Re}\, S),\qquad
 \kappa S-i(G+C)S+i S(G-C)=\kappa I .
\]
Here \(\mathrm{Re}\,S=(S+S^\dagger)/2\). To derive the equation integrate \(e^{it(G+C)}e^{-it(G-C)}\) against the exponential density and integrate its derivative by parts. The eigenvalues of the Sylvester map have real part \(\kappa\), proving uniqueness. In the commuting case \(R_\kappa=2C^2(\kappa^2 I+4C^2)^{-1}\).

## 2. All later violations and their strength

For every positive rate,
\[
 \ker R_\kappa=\bigcap_{j=0}^{d-1}\ker(CG^j)=:\mathcal K .
\]
Indeed this subspace is invariant under \(G\) by Cayley–Hamilton, and \(C\) kills it. Conversely let \(m\) be the least integer with \(CG^m\psi\ne0\). In a word in the two matrices acting from the right, the first \(C\) must be preceded by at least \(m\) factors of \(G\). At length \(m+1\) only the word \(CG^m\) contributes to the difference. Thus
\[
 F(t)\psi=\frac{(-it)^{m+1}}{(m+1)!}CG^m\psi+O(t^{m+2}).
\]
It has nonzero integrated squared norm. The same kernel is obtained by requiring \(C e^{-itG}\psi=0\) for all \(t\), by differentiation and the exponential series. For mixed inputs zero probability is equivalent to support in \(\mathcal K\). At finite accuracy, if \(R_\kappa\ne0\), its smallest positive eigenvalue times the weight outside the kernel is a sharp lower bound.

**The rate measures the first failed derivative.** Squaring the expansion and integrating yields
\[
 \lim_{\kappa\to\infty}\kappa^{2m+2} \Pr(1)
 =\binom{2m+2}{m+1}\|CG^m\psi\|^2 .
\]
The integral of the leading monomial is \((2m+2)!/\kappa^{2m+2}\). On any fixed small time interval the remainder after squaring integrates to \(O(\kappa^{-2m-3})\). The rest is exponentially suppressed since \(\|F(t)\|\le 1\). Thus at high capture rates immediate imbalance appears at order \(\kappa^{-2}\) with coefficient 2, and initial balance followed by first-order escape at \(\kappa^{-4}\) with coefficient 6. In either case the coefficient multiplies the appropriate squared load. One fixed positive rate suffices for the ideal zero test. Estimating a rate exponent needs separate settings and repetitions.

## 3. Scope

The Hamiltonian and pointer are finite, and the read is an autonomous open transition. There is no derivation of a universal coupling to \(C\). A flag is a physical output, and its interpretation as a service failure requires a separate premise. The test continues to work for noncommuting \(G,C\). It assumes the initially clean pointer is uncorrelated with the live input. This finite quantum device neither pays the classical oscillator's energy cost nor proves a continuum gravitational constraint.

The companion program checks the exact rate operator against a full doubled-space spectral sum and derives the first four large-rate coefficients by exact matrix powers.

