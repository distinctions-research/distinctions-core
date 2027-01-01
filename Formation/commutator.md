# A refinement of the dense estimate

Theorem D uses the maximum possible edit norm in the last commutator. The trace argument permits a stronger version without changing the Hamiltonian.

Write $p=2r$ and let $0<j\le m<N-1$. A difference $W_{k+j}-W_k$ is a sum of $j$ single-edit terms, each of norm at most $2\lambda$, on **distinct black labels**. The black parity pairing proof of (D3) now gives, on every sector with its own normalized trace,

$$
 \|W_{k+j}-W_k\|_{2p}\le 2\lambda\sqrt{2jp}.
$$

In each product of (D4) use Hölder with exponents $2p,2p$, including $\|W_k\|_{2p}\le3\lambda\sqrt{2Np}$. Since the table shift is isometric, the bound for the $j$-th commutator is $24\lambda^2 p\sqrt{jN}$. Summing the fixed triangular weights yields

$$
 \|[W,B]\|_p\le24\lambda^2 p\,m^{3/2}\sqrt N.
$$

Consequently the final term of the sufficient condition (D1) may be replaced by $T\lambda^2 p\,m^{3/2}\sqrt N$. This improves the allowed powers of N when $m$ grows polynomially. For example take $g=N^{1/25}$, $m=\lceil N^{27/125}\rceil$, $\lambda=N^{-\beta}$. The three exponents apart from logarithms are $0.716-\beta,\ 0.932-\beta,\ 1.864-2\beta$, all negative for $\beta>0.932$. A growing local evolution time also needs $\beta<1.04$. This is a sufficient range. There is no claim of a sharp threshold.

The program force.py verifies the telescoping identity, even-label path count, finite Schatten inequalities including the refinement, and the final phase comparison using the exact finite-cycle unitary at small sizes.

## Allow some order at launch

The estimates use only that $p$ is even and large enough to absorb the localization factor $L^{1/p}$. Take the refined exponents above with $\beta=24/25$. One can use the even integer nearest $N^\eta$ for every fixed $0<\eta<0.056$. The three errors still vanish, since the powers become $-0.244+\eta/2,\ -0.028+\eta/2,\ -0.056+\eta$.

Let d denote the dimension of the chosen matter space. At table zero, take an arbitrary matter density matrix $\sigma$ in the undressed frame whose entropy deficit in nats is
$\Delta=\log d-S(\sigma)=o(N^\eta)$.
Split its spectrum into weights with $d\sigma_i\le e^p$ and weights above this threshold. The second part has total mass at most $(\Delta+1/e)/p$, because $x\log x\ge-1/e$. Its contribution to a difference of unitaries is at most twice that mass. The first part has density bounded by $Le^p$ relative to the normalized trace on table and matter, and trace mass at most one. Its dual Schatten norm is at most $e L^{1/p}$. Thus the comparison to the ideal phase still converges. The stated velocity distribution and chart conclusion hold with this entropy deficit. For example, on full Fock space one may fix the occupations at $\lfloor N^{1/20}\rfloor$ sites in advance and draw all remaining occupations independently and fairly. This is a sufficient extension, with no requirement that the initial deviations be spatially separated.

More generally $\Delta=o(N^{0.056})$ suffices by choosing an even $p$ asymptotic to $\log^2 N+\sqrt{(\Delta+1)N^{0.056}}$. This keeps $\Delta/p\to0$, $p=o(N^{0.056})$ and $L^{1/p}$ bounded. The order allowance here concerns the distribution of the launched matter after undoing the initial dressing. Extra requirements for auditing a specific service must be checked separately.

## Repeated service with the same order allowance

The entropy extension also preserves the high-probability conclusion of Theorem R in Service.md for **diagonal occupation input on the full Fock space**, with the same independent physical registers. Use the same work times, cuts, centers and coloring there. In this paragraph $d=2^{2N}$. The high-eigenvalue part of the initial state has mass $o(1)$ and is discarded for the estimate of the whole experiment just once. The low part has density bounded by $e^p I/d$. The power-law tail from a fixed moment in Service.md would be insufficient to compensate this prefactor. The following comparison operates in norm before applying the density bound.

Fix a single retained class of n disjoint working balls and one two-interval test on a cut component. Consider the event that fewer than $p_* n/2$ of the sufficient local patterns occur. Its effect on the input to this test differs in operator norm by less than any fixed inverse power of N from the effect defined by deleting the boundaries of **all** its disjoint balls. The operator estimate holds independently of the input. To verify it, use a separate zero ancilla per occupation reading of the tested sites, temporarily in the proof. Copy each tested occupation by the unitary
$$
 C_j=I+n_j\otimes (X_{\rm ancilla}-I).
$$
Implement the nonselective complete inspections of matter and table by averaging independent onsite occupation phase signs and independent phase signs on the table basis after each batch of copies. This gives the required joint classical law of the copies. The dephasing of the measured basis removes coherences between distinct histories at that inspection. The final event is a projector on copies alone.

For a fixed choice of all those phase signs, write the total copying evolution in the interaction picture of the matter and table evolution with phase signs included, with no copies in that reference evolution. The final matter and table unitary cancels from the event. What remains is a chronological product of the $C_j$'s, each with $n_j$ separately conjugated by the reference evolution up to its own date. This identity follows by inserting consecutive inverse products. There are $O(n)$ factors, each unitary. For one such conjugated occupation the isolated-ball comparison in Service.md applies on at most two intervals with the intermediate phase signs fixed. On the isolated side each linear field stays linear, each phase sign preserves the support of a truncated field, and the table signs commute with the isolated observables. Truncating at radius $r/4$ per interval and integrating commutators with all deleted edges, still polynomially many, gives a superpolynomially small norm error per factor. The product difference costs only the sum of these errors by telescoping between unitaries. Forming the effect costs at most another factor two. Compression to the initial ancillas and averaging phase signs do not increase the norm. This gives the asserted comparison for the whole class without any sum over exponentially many outcome strings.

Under the reference trace the isolated-ball trials are independent and each has probability at least $p_*$. The failure effect there has normalized trace at most $\exp(-c_* n)$ for $c_*=(1-e^{-1}-1/2)p_*>0$, by applying the exponential moment at exponent minus one to the success count. At an unnormalized branch of the low part the failure cost is at most
$$
 L e^p \exp(-c_*n)+o(N^{-A})
$$
for every fixed A. Indeed the forgotten inspections and intervening cut evolution preserve the density bound. The **norm error** contributes at most itself since branch mass is at most one. The isolated contribution uses the density bound and at most L retained tables. The retained classes all have $n\ge N^{1/2}$, while $p=o(N^{0.056})$, so polynomial unions over classes, starting tables and tests are harmless. Bad initial charts, the high spectral part and the cut errors were already controlled. The inspection resources and interpretation of a successful event are the same as in Service.md.

## Fixed charge and biased occupations

The original fixed-moment proof of R already admits bulk fixed-charge input by a short comparison. Let $\nu\in[\nu_0,1-\nu_0]$ for some fixed $\nu_0>0$, and take the occupation product state $\omega_\nu$ with single-site probability $\nu$. It is a scalar on each charge sector and commutes with all the dynamics and occupation inspections of the undressed model, including the cut comparison. It factors over isolated balls. Replace the reference state in R by the uniform table tensor $\omega_\nu$. The first local pattern probability becomes $\nu(1-\nu)^3$, so $p_*$ can be replaced by $\nu_0^4\delta^4/4$. The same moment and counting proof works for this product input.

For a prescribed bulk charge q take $\nu=q/(2N)$. Then the uniform state in that sector obeys
$$
 \frac{\Pi_q}{\binom{2N}{q}}\ \le\ (2N+1)\omega_\nu .
$$
Indeed q is a mode of the binomial distribution with this parameter, by the consecutive mass ratio, so its probability is at least $1/(2N+1)$. The extra factor $2N+1$ is harmless even with the original polynomial failure bound $O(N^{-8})$ per class of Service.md, including the two factors of L and the test and color counts. This proves R at fixed bulk charge. For a diagonal ensemble in that sector with deficit $o(N^{0.056})$ from its sector maximum entropy, the preceding norm comparison works with the same polynomial factor and the same biased reference. No new source of random occupations is used during service.

## The later mode test

For the sign transmission experiment F of Service.md the deficit estimate extends directly. In the initial undressed variables the relative entropy to uniform table tensor $\omega_\nu$ is at most
$\log L+\Delta+\log(2N+1)$ for the fixed-charge preparations just described. This follows by restricting the reference to charge q. At full trace with deficit $\Delta$ use $\nu=1/2$ and drop the final logarithm. Unitary evolution conserves this relative entropy because the reference commutes with the Hamiltonian. Forgotten inspections and the final table reading can only decrease it. Decomposing over the classical table leaves average conditional matter relative entropy at most the same bound. For each disjoint class of balls, subadditivity gives the sum of local relative entropies to the respective product marginals bounded by the conditional global one. Pinsker and the same coloring yield mean local half trace distance
$$
 O\left(u\sqrt{(\log L+\Delta+\log(2N+1))/N}\right)=o(1).
$$
Here $u=N^{1/200}$ as in F. The result at fixed half filling therefore uses the same asymptotic readout formula as at full trace. In the biased reference the root has probability $\nu$ of occupation. For root reading $a\in\{0,1\}$, the conditional output occupation is $\nu+(a-\nu)p_E$, by the same covariance propagation. The conditional contrast remains $p_E$. The probability that the output agrees with the root is $\nu^2+(1-\nu)^2+2\nu(1-\nu)p_E$, without claiming this is the optimal guess for biased inputs.
