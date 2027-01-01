# Can an exchange write the direction it preserves?

The service model of *What the Next Observer Inherits*, pp. 19–33, moves $2N$ active qubits by routing and exponentials of sums of swaps. Classical shapes follow the old reversible dynamics. Time reversal fixes a shape and conjugates its quantum state in the real basis. We ask what this workload can do before introducing any additional carrier.

## An exact protected direction and its limitation

Let $Y_i$ be Pauli $Y$ on active job $i$. Define

$$
B_*=\operatorname{sgn}\left(\sum_{i=1}^{2N}Y_i\right),
\qquad \operatorname{sgn}(0)=0.
$$

Conjugation reverses $B_*$. Every routing and every exchange in the model preserves it exactly. Consequently two histories starting from the same state give the same distribution of its readings. This remains true for histories selected by their classical trajectory. At equilibrium the maximally mixed workload also remains maximally mixed on every classical trajectory. A classical encounter mark alone supplies no write into this protected direction.

There is a sharp abstract ceiling when the eventual exit response must lie in the permutation-invariant algebra, the fixed algebra identified on pp. 29–30. Use the normalized trace and the stationary endpoint pairing of pp. 36–38. For a Hermitian contraction $B$ write $B_o,B_e$ for its odd and even parts under conjugation. Continuation probability $C$ satisfies

$$
P=2C-1=\|B_o\|_2^2-\|B_e\|_2^2 .
$$

By the real form of Schur–Weyl decomposition for $2N$ qubits, a permutation-invariant operator acts in spin blocks of sizes $2j+1$, $0\le j\le N$, with identity on each multiplicity factor. A real basis can be chosen by successive spin addition with real Clebsch–Gordan coefficients. Magnetization $j$ occurs once in every spin block of index at least $j$. Counting computational words of that magnetization and subtracting the count for $j+1$ gives multiplicity

$$
m_j=\binom{2N}{N-j}-\binom{2N}{N-j-1}.
$$

The imaginary Hermitian contraction $B_o$ has a null direction in each odd block, since a real skew matrix of odd size has zero determinant. Thus the lost dimension is at least $\sum_j m_j=\binom{2N}{N}$. The operator $B_*$ loses exactly the tie words. In the abstract effect model the bound is attained by effects $(I\pm B_*)/2$ with scalar survival and conjugate entrances. It follows that

$$
1-C\ge \frac12 c_N,\qquad c_N=\binom{2N}{N}/4^N .
$$

At $N=66$ this loss is about 0.034658. The Wallis integrals of $\sin^k x$ from zero to $\pi/2$, at exponents $2N-1,2N,2N+1$, give $1/(\pi(N+1/2))<c_N^2<1/(\pi N)$. At the rounded target $\epsilon=154472/10^9$, the invariant effect criterion first passes at $N=3{,}334{,}960$, or $3{,}334{,}962$ on rings $N=4m+2$. These thresholds concern abstract readout of an invariant mode. The required global readout, label-sensitive entrance and storage of a fresh sign do not follow from the old exchanges.

## A bound on writing a transient direction

Consider a pending process with stationary shape weights $\pi_x$ and orthogonal transports $U_e$ on operator space at internal rates $r_e$ for edges $e:x\to y$. Use the normalized trace on each fiber. Write $B$ for the eventual exit response, $L$ for the internal generator on observables, $E=\langle B,-LB\rangle$, and $\Theta$ for reversal. Assume $L^\dagger=\Theta L\Theta$ and internal stationarity. Then the symmetric dissipative form splits into even and odd parts. In particular

$$
\sum_{e:x\to y}\pi_x r_e\,d_e^2=2E(B_o)\le 2E,\qquad
d_e=\|B_o(y)-U_e B_o(x)\|_2.
$$

Here and below the edge sum includes all source shapes. Assume a signed density $H$ is produced along paths $c$ with normalized frequencies $w_c$, lengths $\ell_c$, and reversal-even initial contrasts $h_c$. Precisely, for every test $f$,

$$
\langle f,H\rangle=\sum_c w_c\langle f(y_c),U_c h_c\rangle,
$$

where $y_c$ is the final shape and $U_c$ is the ordered transport. Let $n_e(c)$ count traversals. Define the load

$$
K=\max_{e:x\to y}
\frac{\sum_c w_c\ell_c n_e(c)\|h_c\|_2^2}{\pi_x r_e}.
$$

A positively charged edge unavailable during pending motion has infinite load. Pair the transported contrast with the odd response at each step. It starts at zero, and the absolute change on edge $e$ is bounded by $\|h_c\|_2 d_e$. Cauchy along each path and then over paths gives

$$
|\langle B_o,H\rangle|^2\le 2KE .
$$

Two different choices of $H$ give useful consequences for $P\ge0$.

* **Occupied instants.** If the paths produce the full pending past-sign density $H=\Theta B$, then $|\langle B_o,H\rangle|=\|B_o\|_2^2\ge P$. Under the response assumptions of Lean XXV §4, $2E\le s(1-P)$ for exit rate bound $s$. Hence $P^2\le sK(1-P)$.
* **Openings only.** Suppose the total exit hazard is the constant $sI$, with signed rate $A=a_+-a_-$. Apply the path assumption only to the entrance density $H=\Theta A/s$. Its norm is at most one. The response equation gives $P\le\|B\|_2^2+E/s=\langle B,\Theta H\rangle\le\|B_e\|_2+\sqrt{2KE}$. The exit square inequality gives $2\|B_e\|_2^2+2E/s\le1-P$. Cauchy therefore yields $P^2\le(1/2+sK)(1-P)$, even with subsequent internal motion.

At the target, $P^2/(1-P)$ must exceed $3234.83287$. For example, if opening paths have length at most $k$, contrast norms at most one and average traversals $\sum_c w_c n_e(c)\le k\pi_x r_e/s$ on every edge, then $sK\le k^2$ and at least 57 steps are necessary. This is a constraint under the stated traffic comparison. It gives no sufficiency result. Rare paths, different opening moves, concentrated inputs or already odd records require a separate accounting.

**Verification.** LegacyMode.lean proves conservation, the finite path and load inequalities, the multiplicity telescope, rational Wallis bracket and scaled thresholds. LegacyOpening.lean checks the opening reduction. The spin decomposition, operator interpretation, representation of the actual path ensemble and real integral estimates are written arguments or model inputs. The standard-library script legacy_mode.py checks the finite counts and threshold arithmetic.
