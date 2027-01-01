# The two periods in a vacancy edit

A strengthening of the transport estimate in Sweep.md. The two periods below are arithmetic indices already present in the contact law.

**Claim.** For the table displacement and chart conclusion of Theorem S, it suffices that $\lambda q g\to0$, with $T=Ng,\ g\to\infty,\ g=o(N)$. One may also use the hole count $2N-q$ in place of $q$. At a strictly positive density of particles and holes this sufficient condition still gives $\lambda T\to0$. The gain concerns a growing sparse population that can itself do substantial work while the vacancy moves. Keep the separate condition $\lambda g^2\to0$ for the packet estimate (S5) in Theorem U.

**Proof.** For each $p\in\{N,N-1\}$, compute the comparison observables and the integrals of section 1 of Sweep.md using $k+x_j\bmod p$ instead of a common period $N$. Keep the original representatives $0,\ldots,N-1$ of every cell $x_j$. With $p=N-1$, two labels have the same residue. The test counts particles and allows a multiplicity, so the coincidence is harmless.

For both comparisons the contact lengths modulo $p$ are bounded by $b+1$. An edge of length at most $b$ modulo $N$ may need one wrap when taking the difference of the two representatives. Changing the modulus by one adds at most one to its length. For the changed edge write $k=s(N-1)+r$. Its black endpoint $i=N-r-1$ satisfies **exactly**
$$
 k+i\equiv0\pmod{N-1}.
$$
The white endpoints $j$ satisfy **exactly**
$k+j\equiv -1,0\pmod N$.
In the other period each endpoint is still within $b+2$ of zero by the contact length bound. Frozen regions have no differences. Thus the proof of (S1) and (S2) goes through for either period with $b+2$ and the new mean subtraction $1/p$. Absorption only requires $\lambda q b\to0$. We obtain
$$
 M_N+M_{N-1}\le C_\delta q(1+g).
$$

For the shift $S^l$ in section 3, expand the commutator by telescoping as before. Every nonzero entry of every single difference has at each end a particle whose relative index is within $|l|+1$ of zero **in at least one of the two periods**. This follows from the two exact congruences, with at most $|l|$ displacement to adjust the table label of the tested vector. An unsigned row or column sum of a single difference is at most $4\lambda$ in the fermion basis. The event of having such a particle is bounded by the sum of the two counts over the narrow interval. Its time integral is at most $(2|l|+3)(M_N+M_{N-1})$. The integrated commutator bound is therefore
$$
 C\lambda |l|(|l|+1)(M_N+M_{N-1}).
$$
After summing coefficients, the right side of (S3) becomes $C_\xi/T+C_{\xi,\delta}\lambda q(1+g)$. The rest of the proof is unchanged.

Finally changing every particle operator to a hole operator sends $d\Gamma(A_k)$ to $\operatorname{Tr}A_k-d\Gamma(A_k^{\mathsf T})=d\Gamma(A_k)$, since each $A_k$ is traceless and purely imaginary skew under transpose. This equivalence is performed in the undressed frame and leaves table probabilities unchanged. It transfers the argument to the smaller charge. At charge zero and full occupation the bare vacancy law is exact.
