# Can a steady current deliver a new edit?

Companion to *What the Next Observer Inherits*, Recursion LX and LXII (DCCCXXXI), Common World CMLXI–CMLXXX, and Lean XXV.

A slow direction is useful only if opening and closing operations couple to it. Under paired entrance and exit fluxes, a sign carried only by internal motion cannot give better than even odds of continuing an edit **per job started** when the signed exit operator is time-even. An inspection of jobs in progress can report a very different result.

## Two ways to sample

On a finite stationary pending ensemble use a normalized faithful trace $\tau$ and real inner product $\langle U,V\rangle=\tau(UV)$ on self-adjoint operators. Diagonal matrices give the classical version. Let $\Theta$ be an orthogonal reversal involution preserving the identity and squares. Let $a_+,a_-\ge0$ be exit rate operators, $A=a_+-a_-$, $S=a_++a_-$, $D=\tau S>0$. Suppose all jobs eventually close. The difference $B$ of eventual exit effects is a self-adjoint contraction. We assume the response equation

$$
-LB+K B=A,\qquad K X=(SX+XS)/2,\qquad E=\langle B,-LB\rangle\ge0.
$$

Write $F=\tau(SB^2)$, so $\langle A,B\rangle=E+F$. Let $X_e=(X+\Theta X)/2$ and $X_o=(X-\Theta X)/2$. Continuing means unlike entrance and exit labels. Write $P=2C-1$ for continuation probability $C$.

Assume the stationary entrance fluxes per unit pending mass have densities $\Theta a_\pm$. At an ordinary pending instant the densities contributed by those entrances are the reversed eventual effects $\Theta(I\pm B)/2$. This second assertion uses the paired survival law of Common World or must be checked separately. Multiplying by the eventual exit effects gives

$$
P_{\rm start}=-\langle\Theta A,B\rangle/D,\qquad P_{\rm pending}=-\langle\Theta B,B\rangle .
$$

The first law samples each job once. The second samples units of occupied time. Neither formula needs equal sign priors.

## How much of the exit rule must be odd?

If $\Theta A=A$, then $D P_{\rm start}=-E-F\le0$. The ceiling is one half even for coherent internal motion and varying exit rates.

For the quantitative result assume $\Theta S=S$. Then $K$ commutes with $\Theta$ by polarization. Write $K^+$ for its inverse on its range and zero on its kernel. The kernel consists of matrices supported on the null space of $S$. Since $-S\le A\le S$, the source and both parity components are in the range. For every self-adjoint $X$,

$$
0\le\tau[a_+(I-X)^2+a_-(I+X)^2]
=D-2\langle A,X\rangle+\langle X,K X\rangle.
$$

Take $X=K^+A$. Put $U_j=\langle A_j,K^+A_j\rangle$ for $j=e,o$ and $\|X\|_K^2=\langle X,KX\rangle$. Thus $U_e+U_o\le D$. Completing the square gives

$$
D(1-P_{\rm start})=(D-U_e-U_o)+U_e+E+\|B-K^+A_o\|_K^2 .
$$

Indeed $D P_{\rm start}=2\langle A_o,B\rangle-E-F$. Each term in the deficit is nonnegative. Passing the rounded tolerance of 154.472 failures per million starts requires $U_o/D>0.999691056$. Interference at the exit itself can contribute to the odd part. The inequality concerns the effective exit operators derived from the physical gate.

## How an inspection can pass while almost all starts fail

On a directed ring put $k$ transit sites between stations L and R on each arc. Move forward at rate $\lambda$. Only L and R have exits, at rate $s$ with marks plus and minus respectively. Use an idle state with the same stationary mass as each ring site. Return from idle to L or R at rate $s$ per station through the same mark. Reflection fixes both stations and reverses the motion. The marked rates satisfy paired reversal and pending mass is uniform.

The exit expectations at L and R are $b,-b$ for $b=s/(s+2\lambda)$ by conditioning on the next event. Each transit site inherits the value at its next station. Opposite transit arcs exchange under reflection. Consequently

$$
P_{\rm pending}=\frac{k-1}{k+1}b^2,\qquad
C_{\rm start}=\frac{1-b}{2}.
$$

At $k=10000$ and $\lambda/s=1/100000$ pending error is about 120 per million, while only about 10 per million starts **succeed**. The many prompt failures disappear quickly. This illustration supplies an oriented track and a reversal. It is independent of the matching gas.

## Even sources also constrain pending jobs

Here rescale time so $S\le I$. Let $Q=\|B\|^2$ and $V=\|B_e\|^2$. Then $P_{\rm pending}=Q-2V$. Trace positivity gives $F\ge Q+D-1$ and $\|A\|^2\le D$. For the latter apply the rate-square inequality with $X=A$ and use $\tau SA^2\le\tau A^2$. For even $A$,

$$
Q+D-1\le F\le\langle A,B_e\rangle\le D/8+2V .
$$

Thus $1-P_{\rm pending}\ge7D/8$. In unscaled units an even signed exit source needs mean exit rate divided by maximum exit rate below $0.000353079$ to pass the pending target. With $S=I$ the ceiling is $C_{\rm pending}\le9/16$. Equality occurs for a qubit with ordinary conjugation, $L=i[H,\cdot]$, $H=\sqrt3\,X/2$, $A=Z$ and $B=(Z+\sqrt3\,Y)/4$, using Pauli matrices and the stated paired entrance law. More generally with $S=I$, the inequality $Q\le\langle A,B\rangle$ and completing squares on each parity give $3P_{\rm pending}\le\|A_e\|^2+3\|A_o\|^2\le1+2\|A_o\|^2$.

## Two distinct interpretations of the matching dynamics

In the real swap frame of Recursion LX, insist that the response commute with all dressed customer matrices. This leaves a graph operator tensored with identity. Use ordinary conjugation as reversal. Its odd part is imaginary skew, with zero diagonal.

**Resolved jumps.** Suppose a physical channel distinguishes each directed graph transition $i\to j$ and acts by its matrix unit with symmetric rates. Its Lindblad dissipator acts on every off-diagonal coefficient $B_{ij}$ by multiplication by $-(d_i+d_j)/2$, where $d_i$ is the total rate leaving $i$. The odd damping is at least $\min_i d_i$. In the full partial matching graph on $M=2m$ slots a matching with $2f$ vacancies has $m-f$ deletions and $f(2f-1)$ additions, hence degree $m+2f(f-1)\ge m$. A lower bound $\kappa$ per move gives the Lean XXV gap bound $\gamma\ge m\kappa$. Restricting allowed moves requires recomputing the degrees. Coherent Hamiltonian evolution alone supplies no such dissipator.

**Unresolved vacuum motion.** Let $H$ be the bare real symmetric Hamiltonian and $v$ the empty matching. For any real skew matrix $J$ commuting with $H$, the moments $(H^i v)^T J H^j v$ depend only on $i+j$ by moving powers across $J$. Interchanging $i,j$ also negates the moment. Therefore the compression of every conserved odd sign $iJ$ to the cyclic subspace generated by the vacuum vanishes. It could map that subspace into a different sector. The argument concerns the states reached from the supplied seed.

For a quantitative comparison suppose the paired tracial pending model operates on this cyclic sector with $L=i[H,\cdot]$, $S=sI$. The restriction of $H$ has simple spectrum by cyclicity. Let $\delta$ denote its smallest energy spacing. In a real energy basis the odd part of $B$ has zero diagonal. Thus

$$
s^2\ge\|A\|^2=s^2\|B\|^2+\|[H,B]\|^2
\ge (s^2+\delta^2)P_{\rm pending}.
$$

The middle equality uses the skew adjointness of the coherent generator. The norm of the commutator here is the Hilbert–Schmidt norm. This is a random exit calculation, distinct from instantaneous operator norm drift on the full invariant supports in Common World.

The cyclic basis is uniform on each pairing count $k$. Counting additions and deletions between adjacent levels gives squared tridiagonal entries $(k+1)(M-2k)(M-2k-1)/(2M)$ in LX coupling units. For 254 slots the 128 eigenvalues have minimum spacing strictly between $38947203/66584576$ and $38947205/66584576$. The pending target then requires $s>33$. The coherent vacuum preparation does not itself guarantee a stationary tracial ensemble on that sector.

## Checks

MatchingGap.lean checks finite coordinate inequalities, the start deficit from the flux and square inputs, jump damping and degree bounds, the cyclic moment argument, and the spectral score from its norm inputs. Matrix reductions, support and trace statements, physical interpretations and the sparse ring example are written arguments. Run **python3 -B matching_gap.py** for exact edge enumeration through ten slots and integer sign certificates for the radial polynomial. Disjoint intervals with opposite endpoint signs exhaust its degree.
