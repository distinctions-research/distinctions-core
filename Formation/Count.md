# A macroscopic count with timing tolerance

Sharpen Theorem R of Service.md for independent fair occupations or uniform fixed half filling. Use its geometry and horizon, with **any predetermined successive intervals** in $[0.995,1.005]/\lambda$, taking the displacement cut for the longest length. With probability tending to one each two-interval test has

* at least $N/40$ disjoint pairs of resident comparisons that toggle together and both restore, and
* at least $N/250$ such pairs where on both intervals exactly the central white input changes among the three white inputs seen by those comparisons.

The second count is included in the first. Positions may vary across tests. Both counts are relative to the number of cells N. This is a statement about the actual inspection experiment, without independent timing assumptions or an independent error source.

## One interval

Take one isolated safe ball at occupation trace with free one-body evolution U for work time u. Write $x,y,z$ for the occupation changes modulo two at $W_{j-1},W_j,W_{j+1}$. The two resident changes are $x\oplus y,\ y\oplus z$. The double toggle has exactly two preimages, 010 and 101.

For any subset A of the three sites the mean product of the two readings of its occupation parity is $|\det U_{A,A}|^2$. Expand the parity as a product of the two Majoranas at each site. Distinct Majorana monomials are orthonormal at normalized trace. Each of the two Majorana families evolves by the same real orthogonal matrix. Antisymmetry makes the coefficient of the initial monomial a product of two principal determinants. Full initial and final inspections give the same expectation at trace.

The honeycomb submatrix U₃ has real diagonal a, nearest off-diagonals b and end-to-end coefficient c. Expanding the two comparison indicators or three separate occupation-change indicators gives respectively
$$
 p_{\rm both}=\tfrac14[1-2(a^2-b^2)^2+(a^2-c^2)^2],\qquad
 p_{010}=\tfrac18[1-a^2-2(a^2-b^2)^2+(a^2-c^2)^2+(\det U_3)^2].
$$
Only a and b need bounds. They are Fourier coefficients at zero and the first horizontal step of $\cos(u|1+e^{ip}+e^{iq}|)$. At u=1, $0.0104<a<0.0106$ and $-0.2397<b<-0.2395$. The program count.py verifies these intervals with rational coefficients through degree 20 and remainder $3^{22}/22!$. The derivative has magnitude at most three. Throughout the work-time interval $|a|<0.026,\ |b|<0.255$. Even with the factorial tail error for large isolated balls, the probabilities exceed 0.247 and 0.123.

## Two intervals

At trace the complete middle word is uniform. Conditional on it, the earlier and later outcomes are independent for the isolated comparison experiment. Transition probabilities of entire words are symmetric at each fixed lag. Indeed the bipartite sign reversal conjugates the generator to its negative and is diagonal on occupation words, so forward and backward transition magnitudes agree. With equal lags the joint probability is the mean square of the conditional single-interval probability.

For different lags let f and g denote those conditional probabilities. Given the middle word, either event asks for a diagonal output projector supported on three white sites. At most nine edges touch them. For a projection the commutator norm with a self-adjoint edge term is at most the term's norm, by its off-diagonal block form. Thus $|f-g|\le9(0.010)=0.09$. Using $2fg=f^2+g^2-(f-g)^2$ gives the lower bounds
$$
 0.247^2-0.09^2/2>0.056,\qquad
 0.123^2-0.09^2/2>0.011 .
$$

Repeat the disjoint-ball moment estimate of Service.md with class thresholds 0.053 and 0.009. The fixed positive margins give the same powers for the failure estimates. At least $0.49N$ eligible odd centers remain for large N after discarding small classes and exceptional roots. Since $0.49(0.053)>1/40$ and $0.49(0.009)>1/250$, both conclusions follow. At fixed charge N the sector density relative to fair trace is at most $2N+1$ by the binomial mode bound. This polynomial factor is harmless in the moment estimate.

The Hamiltonian never receives any dates. Uniformity means that the supremum of failure probability over predetermined lag sequences tends to zero. It does not assert one trajectory passing every possible incompatible quantum inspection.
