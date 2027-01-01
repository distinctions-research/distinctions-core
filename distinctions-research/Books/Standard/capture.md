# What an unequal detector can learn without a clock

Technical supplement · Distinctions · 29 December 2026

Can detector efficiency impersonate geometry? This supplement removes the assumption of a common detection rate in two models. It also distinguishes the models from observed visits.

The data are **where the excitation was prepared and where it was eventually collected**. A duration, signed phase mask, or independent energy reading is unnecessary. The observer still needs a set of distinguishable addresses, a way to launch there, enough records, and a physical route for comparing the records. No information is extracted from the absence of a click at some chosen time.

The results are conditional on the specified one-excitation Hamiltonian. The closed construction uses an identical internal hopping strength in the guide interiors. The entrance coupling at every address is unknown. Multiplying every frequency by the same positive constant leaves all observations unchanged.

## 1. Two detectors on the same material

Decompose the live space into finite address blocks $P_i$ of known dimensions $d_i$. Let the live Hamiltonian be $\omega h$, with $h$ dimensionless and Hermitian. A shot starts in $P_i/d_i$. Use normalized block powers $m_{ji}=\|h_{ji}\|_F^2/d_i$, where the Frobenius norm is unnormalized. Write $P=(p_{ji})$ for the transition matrix from launch $i$ to record $j$. The column convention matters. In the formulas below $a=\sum_i a_iP_i$ is a positive operator.

### A. Continuous absorption

Let local irreversible capture have rate $\gamma_i=g a_i>0$. The no-click propagator in units of $1/g$ is
\[
 M(t)=\exp[-t(a/2+i\rho h)],\qquad \rho=\omega/g.
\]
The records of a complete capture give
\[
 p_{ji}=\frac{a_j}{d_i}\int_0^\infty\|M(t)_{ji}\|_F^2\,dt.                     \tag{1}
\]
This is the probability for local loss from the current block, with survival already included. Weighting the free evolution by an exponential with the *destination's* rate would be incorrect for unequal hazards.

A frequency representation of (1) will make the comparison precise. Apply Fourier Parseval to the causal propagator, whose transform is $(a/2+i\rho h-ixI)^{-1}$ with frequency $x$. Put $x=\tan u/2$, $-\pi/2<u<\pi/2$. Then
\[
 p_{ji}=\frac{a_j}{d_i}\int \|F_{ji}\|_F^2\,d\mu,\qquad
 F=(D-\rho b h)^{-1},                                                       \tag{2}
\]
where $D_i=a_i\cos u-i\sin u$, $b=-2i\cos u$ and $d\mu=du/\pi$. Each $D_i$ multiplies the whole block. The split into $a$ and $g$ here is a choice of units. Only $\omega/\gamma_i=\rho/a_i$ is intrinsic.

### B. Reversible guides

Give each live block a private sequence of copies numbered $1,2,\ldots$. The hop from the live block to copy 1 is $g\sqrt{a_i}\,I$, all subsequent hops are $gI$. No guide-to-guide links are present. Keep the live Hamiltonian at depth zero. In this case $\rho=\omega/g$ and $a_i$ are separately meaningful. Assume
\[
 0<a_i<2,\qquad \rho\|h\|_{\rm op}+\|I-a\|_{\rm op}<1 .                         \tag{3}
\]
These convenient sufficient conditions exclude trapped modes. Formula (2) holds in the late-time limit with
\[
 0<k<\pi,\quad z=e^{-ik},\quad
 D_i=1+(1-a_i)z^2,\qquad b=z,\qquad d\mu=(2/\pi)\sin^2 k\,dk .                  \tag{4}
\]
The recorded outcome is the address, summed over guide depths. The atom can remain a coherent excitation of a reversible device. Separate storage of the decision introduces further material costs.

**Proof of (4).** Write $K$ for the whole Hamiltonian in units of $g$. For $E=z+z^{-1}$ with $|z|<1$, the decaying solution of the discrete resolvent recurrence gives
\[
 [(E-K)^{-1}]_{00}=zF,\qquad [(E-K)^{-1}]_{n0}=z^{n+1}\sqrt a F\quad(n\ge1).
\]
Indeed the first guide layer acquires the extra factor $\sqrt a$ and contributes the self-energy $za$ to the live resolvent. Condition (3) gives an analytic inverse with bounded derivative all the way to $|z|=1$. The live spectral measure has no poles or singular component, by the bounded boundary values and the scalar resolvent inversion formula on every live vector.

For a live vector $v$, the amplitude in depth $n\ge1$ is the integral of
\[
 \frac{i\sin k}{\pi}e^{-2it\cos k}
 \big[e^{-i(n+1)k}\sqrt a F(e^{-ik})
      -e^{i(n+1)k}\sqrt a F(e^{ik})\big]v\,dk .
\]
The term with positive exponent has norm $O((n+1+t)^{-1})$. Integrate by parts using the scalar factor $\sin k/(n+1+2t\sin k)$. Its maximum and total variation are $O((n+1+t)^{-1})$. The derivative of the remaining amplitude is bounded by (3). Thus the omitted term has total squared norm $O(1/t)$. The same estimate applies to all nonpositive Fourier indices of the first term. The few omitted low positive indices have squared norm $O(1/t)$, for instance by splitting off endpoint intervals of length $t^{-1/2}$ and integrating by parts in the rest. The live amplitude decays by the same argument. Full Fourier Parseval of the outgoing term on the circle, extending by zero outside $(0,\pi)$, gives (4) with probability error $O(t^{-1/2})$. Constants can be uniform under fixed slack in (3).

For length $L$ the infinite and cut guide propagators agree on a live input through power $L$ in the exponential series. If $C$ bounds both generator norms, the vector difference is at most $2\sum_{n>L}(Ct)^n/n!$, exponentially small at $Ct<(L+1)/(2e)$. This simple estimate already yields an arbitrarily long read interval with a growing but finite device. The infinite-time record belongs to the limiting guide, since a fixed finite reversible machine can recur. No claim of a reusable closed reservoir follows.

## 2. Stationarity is an internal calibration

**Theorem 1.** In either experiment, at every allowed strength,
\[
                  P(d_i a_i)_i=(d_i a_i)_i .                              \tag{5}
\]
If the graph of nonzero off-diagonal blocks of $h$ is connected and $\rho>0$, this determines all relative $a_i$ uniquely. There is no time-reversal hypothesis.

For the absorbing case integrate $-\partial_t(M^\dagger M)=M^\dagger aM$ and $-\partial_t(M M^\dagger)=MaM^\dagger$. Both integrals are the identity by positive absorption. The first gives the column sums and the second gives (5). For the guide use $G=zF$. For $0<k<\pi$ its inverse has imaginary part $a\sin k$. Hence
\[
 G^\dagger aG=GaG^\dagger=-(\operatorname{Im}G)/\sin k.
\]
The block traces of the first expression give normalization via (4) and the second gives the weighted incoming sum. For irreducibility in the absorbing case a nonzero direct block contributes a nonzero first derivative of $M(t)_{ji}$ at zero. In a guide it gives a nonzero Taylor coefficient of the analytic $F(z)_{ji}$ at $z=0$. In both cases its integrated squared norm is positive. The finite irreducible Markov chain has a unique stationary probability. Disconnected components leave independent scale freedoms in this stationary test.

**Local alternative.** Suppose a diagonal address parity operator $\Pi$ with values $\pm I$ obeys $\Pi h\Pi=-h$. Then
\[
                 d_i a_i p_{ji}=d_j a_j p_{ij}.                            \tag{6}
\]
For absorption, $\Pi M(t)\Pi=M(t)^\dagger$. For a guide, $\Pi F(e^{-ik})^\dagger\Pi=F(e^{-i(\pi-k)})$. Change the integration variable. Thus if $d_i=d_j$, the ratio $p_{ji}/p_{ij}$ reads $a_j/a_i$ on a single edge. A complex triangle in the verifier fails this reciprocity while satisfying (5). Checking (6) before using local inversion is a way to falsify the bipartite model.

**An actual sequence of local records.** In experiment A a new trial can follow each click immediately by the jump map $\mathcal J_i(X)=a_i\operatorname{Tr}(P_iX)P_i/d_i$ in rescaled units. This is a homogeneous Lindblad process, using matrix units of the address block as Kraus operators. Its click sequence has transition matrix $P$. Therefore a visit histogram alone gives (5) in the ergodic limit, with no prescribed series of launches. A transported tag can record the previous address at the next click. The tag is carried by the particle and the propagation is tensored with identity on it. Recording and overwriting a tag require additional supplies. One cannot compare logs in separate places before transporting them.

The stationary mean physical time per click is $(\sum_i d_i)/(\sum_i d_i\gamma_i)$. Integrate the survival probabilities in the stationary launch mixture and use $\int MaM^\dagger=I$. This is a prediction in an external time convention. The sequence itself contains no absolute second.

## 3. Certifying a weak measurement signal

Two lower bounds guard against interpreting a small off-diagonal count with no model check.

**Absorption.** Normalize the rates from (5) by choosing one of them to be one, and absorb the common factor into $g$. On matrices use the unnormalized Hilbert–Schmidt inner product, $R(X)=\{a,X\}/2$ and $L=R^{-1/2}[h,\cdot]R^{-1/2}$, a self-adjoint operator. Integrating the no-click evolution gives $(R+i\rho[h,\cdot])^{-1}$. Taking its real quadratic form yields
\[
 p_{ii}=\frac{\langle P_i,(I+\rho^2 L^2)^{-1}P_i\rangle}{d_i},
 \quad
 \frac{\rho^2 b_i}{1+\rho^2 \Lambda^2}\le 1-p_{ii}\le \rho^2 b_i,\qquad
 b_i=\sum_{j\ne i}\frac{4m_{ji}}{a_i(a_i+a_j)} ,
\]
where $\Lambda=2\|h\|_{\rm op}/\min_i a_i$ or any valid upper bound on $\|L\|$. The coefficient follows by expanding $\|LP_i\|_F^2/d_i$. Departure is strictly increasing in $\rho$ for a coupled block at fixed $h$. When the observable departure $q$ satisfies $q\Lambda^2<b_i$, it certifies $\rho^2\le q/(b_i-q\Lambda^2)$. This works with unknown phases if the magnitude data fix $b_i$ and supply a uniform norm bound.

**Guide.** For a bipartite medium (4) extends to a full-circle average since a half-turn changes $F$ by parity conjugation. It equals half the mean squared norm of $(1-z^2)F_{ji}$ times $a_j/d_i$. If the block graph distance from $i$ to $j$ is $r>0$, the first possible nonzero Taylor coefficient of $(1-z^2)F_{ji}$ is $\rho^r(h^r)_{ji}$ at degree $r$. A diagonal $z^2$ step cannot replace any of the required off-diagonal steps. Parseval gives
\[
              p_{ji}\ge\frac{a_j\rho^{2r}}{2d_i}\|(h^r)_{ji}\|_F^2.            \tag{7}
\]
A direct launch and a known positive lower bound on the entrance parameter can therefore certify the weak regime within (3). Interference can make the right side vanish for a longer route. Sorting records by destination alone can never certify the absence of an unmodelled population of trapped modes.


## 4. One-hop and two-hop records separate two detector mechanisms

Assume bipartite parity, known direct strengths and a fixed compact range of $a_i$ interior to the allowed interval. Write $f_a=|D_a|^{-2}$. In a small $\rho$ expansion let
\[
 J(a,b)=\int |b_{\rm step}|^2 f_a f_b\,d\mu,\qquad
 T(a,b,c)=\int |b_{\rm step}|^4 f_a f_b f_c\,d\mu .
\]
Here $b_{\rm step}$ is the step numerator $b$ of (2), distinct from the argument denoting a local strength. For this section use a straight route $i\to j\to k$ with $\{a_i,a_j,a_k\}=\{a,b,c\}$ in the indicated order. The two-hop route is unique and its normalized product power is $m_{kj}m_{ji}$, as holds for scalar times unitary hops between equal dimensions. Then
\[
 \begin{split}
 p_{ji}&=\rho^2 b\,m_{ji}J(a,b)+O(\rho^4),\\
 p_{ki}&=\rho^4 c\,m_{kj}m_{ji}T(a,b,c)+O(\rho^6),\\
 \frac{p_{ki}}{p_{ji}p_{kj}}&=\frac{T(a,b,c)}{bJ(a,b)J(b,c)}+O(\rho^2).
 \end{split}                                                             \tag{8}
\]
Expand $F=D^{-1}+\rho b_{\rm step}D^{-1}hD^{-1}+\cdots$. Parity permits only even powers in the probabilities. Section 6 controls the remainders including derivatives.

The leading expressions are explicit.

| Detector | $J(a,b)$ | Leading two-hop ratio |
|---|---|---|
| A, absorption | $4/[ab(a+b)]$ | $1+b/(a+c)$ |
| B, guide | $1/[ab(a+b-ab)]$ | $1-b+b/(a+c-ac)$ |

For A, $x=\tan u$ turns the two integrals into $4/\pi$ and $16/\pi$ times integrals over the real line of the products of $(x^2+a^2)^{-1}$ for the two and three arguments respectively. Partial fractions give $T=16(a+b+c)/[abc(a+b)(a+c)(b+c)]$. For B, $f_a^{-1}=a^2+4(1-a)\cos^2 k$ and $\int f_a\,d\mu=1/a$ by (4) at zero hopping. The identity
\[
 f_a f_c=\frac{(1-a)f_a-(1-c)f_c}{(c-a)(a+c-ac)}
\]
gives both entries in the table. Use continuity when arguments coincide.

**Operational consequence.** Let $r=b/a$ and $s=c/a$ as read by (6) on the two links with equal block dimensions. The Markov leading ratio equals $1+r/(1+s)$. The guide prediction with the same observed ratios is
\[
              G(x;r,s)=1-rx+\frac{r}{1+s-sx},\qquad x=a.                       \tag{9}
\]
In the undercoupled regime $a,b,c\in[\ell,u]\subset(0,1)$ this is strictly decreasing as a function of the common scale $x$. Its derivative is $r[-1+s/(1+s-sx)^2]$. Since $1+s-sx>1$ and $1+s-sx>s$ under both $x<1$ and $sx<1$, the magnitude is bounded below uniformly on a compact subinterval. The separation from absorption is
\[
 1+\frac b{a+c}-G(a;r,s)
       =b\left[1-\frac{ac}{(a+c)(a+c-ac)}\right]\ge b/2 .
\]
Here $a+c-ac\ge\max(a,c)$. A sufficiently weak experiment distinguishes the two families from destination data under the stated promises, despite arbitrary unequal entrance strengths. For equal rates one obtains $3/2$ under A and $1-a+1/(2-a)$ under B. At a perfectly matched guide, $a=1$, the latter equals 1. Its derivative in $a$ vanishes at matching. We cannot infer an unknown common strength stably near that endpoint with this leading ratio alone.

**An alternative when entrance strengths can exceed one.** If the ratios $\alpha_i=a_i/\xi$ are already known, two edges with distinct $1/\alpha_i+1/\alpha_j$ give a leading linear recovery. For B,
\[
 \frac{m_{ji}\alpha_j}{p_{ji}}
      =\frac{\xi^2}{\rho^2}
       \left(\frac1{\alpha_i}+\frac1{\alpha_j}-\xi\right)+O(1).
\]
The slope and intercept give $\xi$ and $\rho$ to relative $O(\rho^2)$ when the difference of the two abscissae is bounded below. This extra nondegeneracy is unnecessary in (9).

## 5. An interference measurement for the corrected optical model

Use the transverse family from §21 of *How an Observer Builds a Standard*. In dimensionless units let the live spinor symbol be
\[
 h=\sin k_x\,X+L_y(x,k_y)\,Y+L_z(x,k_z)\,Z,
\quad
 L(x,k)=\sin(k+\theta)+A\sin(3k+\phi)+B\sin(5k+\chi),
\]
\[
 A=1/16,\quad B=1/32,\quad
 (\theta,\phi,\chi)=(\arcsin(2s),\arcsin(-3s/A),\arcsin(s/B)),
 \qquad 0\le s\le 3/160 .
\]
The notation means real-space nearest-neighbour hopping in $x$ and translation-invariant transverse hopping within a layer, with two independent parameters $s_y(x),s_z(x)$. $X,Y,Z$ are Pauli matrices. Take periodic even lengths at least 6 in $x$ and at least 18 in $y,z$. The graph is bipartite because all the hop lengths are odd. Its direct hop magnitudes are fixed, including when $s$ varies. The strength of the detector can vary at **every vertex**, including within a transverse layer.

Instead of the $+6$ readout, consider the $+4$ readout in one transverse direction. There are four ordered shortest paths, with jumps $(1,3),(3,1),(-1,5),(5,-1)$. Two factors of the same Pauli give identity. Put $i$ at the origin of this comparison, $j=i+4$ and
\[
 R_1=D_{i+1}^{-1}+D_{i+3}^{-1},\quad
 R_2=D_{i-1}^{-1}+D_{i+5}^{-1},\quad
 w=\frac{a_j|b_{\rm step}|^4}{16 |D_iD_j|^2}.
\]
Here each $D_{i+v}$ is the scalar function of the detector at address $i+v$. Two positive and one positive plus one negative hop give opposite product signs. Up to a convention of conjugating the hopping coefficients, the two groups of amplitudes are proportional to $-A e^{-i(\theta+\phi)}R_1$ and $B e^{-i(\chi-\theta)}R_2$. The integral of $wR_1\overline{R_2}$ is real by the conjugation symmetry of the integration variable. Its real part is strictly positive. In the Markov case the numerator of $\operatorname{Re}(D_p^{-1}\overline{D_q^{-1}})$ over a positive denominator is $a_pa_q\cos^2 u+\sin^2 u$. For B the numerator is
\[
 1+(1-a_p)(1-a_q)+(2-a_p-a_q)\cos(2k).
\]
Its minimum is the smaller of $a_pa_q$ and $(2-a_p)(2-a_q)$, positive even with one overcoupled and one undercoupled entrance. Thus
\[
 \begin{split}
 \rho^{-4}p_{ji}&=C_0(a)-C_1(a)c_i+O(\rho^2),\\
 C_0&=\int w\,[A^2|R_1|^2+B^2|R_2|^2]\,d\mu,\qquad
 C_1=2AB\int w\,\operatorname{Re}(R_1\overline{R_2})\,d\mu>0,\\
 c_i&=\cos(2\theta+\phi-\chi).
 \end{split}                                                               \tag{10}
\]
No accidental phase cancellation in an unequal environment can remove this leading coefficient on a compact interior box. The angle decreases strictly from zero to about $-1.688$ radians. Its derivative is at most $4/\sqrt{1-4(3/160)^2}-48-32<0$. Thus $c_i$ determines $s$, and hence the optical coefficient
\[
          [\cos\theta+3A\cos\phi+5B\cos\chi]^{-1}.
\]
This is parameter recovery for a specified optical Hamiltonian. The propagation and continuum estimates are given in *The Geometry of Possible Interactions*.

With all transverse detector parameters equal to one in model B the leading expression reduces to $(A^2+B^2-2ABc_i)/4$. Its absolute derivative in this cosine coordinate is $AB/2$, 32 times the absolute derivative $BA^2/4$ of the $+6$ expression in its own cosine coordinate. These are different coordinates. The slope ratio alone does not give a Fisher information ratio in the geometrical parameter.

## 6. A finite, nonzero detector setting suffices

**Theorem 2.** In the above model, take each geometric parameter in a fixed compact subinterval of $(0,3/160)$ and each Markov rate within a fixed finite contrast ratio, or each guide parameter in $[\ell,u]\subset(0,1)$. For sufficiently small positive hopping relative to detection, independently of the torus lengths, the following data uniquely determine all strength ratios $\gamma_i/\omega$ in A, or all $a_i$ and $\omega/g$ in B, together with both optical parameters in every layer.

- For each positive $x$ link, measure the two opposed one-step destination probabilities.
- For each origin measure the destination two steps ahead in $x$.
- In each layer measure one $+4$ destination probability in each of the two other directions.

The second line can be dropped under A if the detector model is supplied. With both lines it tests which model is consistent, by §4, for sufficiently small parameters within the two classes. Exact probability data and a known local addressing scheme are assumed. No absolute clock or probe phase is needed.

**Proof.** Let $\epsilon$ be the square root of the forward one-step probability at one fixed edge. In A choose $g=\omega/\epsilon$, so $\rho=\epsilon$ and the unknown dimensionless rate at each vertex is $a_i=\epsilon\gamma_i/\omega$. These parameters lie in a fixed compact positive interval by (8) and the contrast promise. In B write $\rho=\epsilon v$. Here $v$ also belongs to a compact positive interval by (8). In both cases consider candidate boxes for the unknown coordinates $z=(a,c)$ or $(a,v,c)$, with the cosine variables from (10). The number $\epsilon$ is held fixed in the following forward and inverse operations. Direct probabilities divided by $\epsilon^2$ and two-hop probabilities divided by $\epsilon^4$ are the normalized data $Y_\epsilon(z)$.

All displayed remainder estimates hold in $C^1$ in these coordinates with a bound independent of the number of sites, using the maximum norm for data, parameters and variations. To see this, take for a block matrix the maximum over rows of the sum of the block operator norms. The matrices $h$ and their derivatives in directions of maximum norm one are bounded uniformly by the fixed stencil and smooth interior parameterization. The same holds for $D^{-1}$ because each denominator is uniformly separated from zero on the chosen compact box. The Neumann expansion of $(D-\rho b_{\rm step}h)^{-1}$ is therefore absolutely convergent for sufficiently small $\epsilon$, with differentiated terms bounded by a geometric sequence times a linear factor in the order. Integration over the bounded measure and passage to squared block norms preserve this control. Parity removes every odd power in a probability. The omitted terms in (8) and (10), after normalization, are $O(\epsilon^2)$ also in first derivative.

The zero-order map $Y_0$ has a smooth left inverse $L$ on a uniform neighbourhood of its image. The formulas below use the original unscaled probabilities for readability.

1. In A, take a forward edge and set $y=p_{ji}$, $z'=p_{ij}$. The leading solution for its source is $a_i=2\epsilon\sqrt{m_{ji}z'/[y(y+z')]}$, where $m_{ji}=1/4$ on the reference links.
2. In B use (6) along two consecutive links and invert (9) at every origin. The branch has both $x<1$ and $sx<1$ in the notation of (9). The derivative bound gives a uniform smooth inverse on a slightly enlarged box. Recover $v=\sqrt{(p_{ji}/\epsilon^2)a_i(a_i+a_j-a_i a_j)/m_{ji}}$ by any one of the reference edges or the mean over all edges.
3. In either experiment insert these estimates into $(C_0-p_{ji}/\rho^4)/C_1$ for each transverse measurement in (10). All required local middle rates have already been estimated. The denominator has a uniform positive lower bound.

These formulas use only finitely many entries per recovered coordinate, except for optional averaging with norm one. In normalized data their derivatives through second order are uniformly bounded. Consequently the residual $E_\epsilon(z)=L(Y_\epsilon(z))-z$ has maximum norm and Lipschitz constant $O(\epsilon^2)$. Take $\epsilon$ small enough that this Lipschitz constant is below $1/2$. The map
\[
                z\ \longmapsto\
        \operatorname{clip}_{\rm box}\big(L(Y_{\rm observed})-E_\epsilon(z)\big)       \tag{11}
\]
is a contraction. The exact solution is a fixed point and is unique on the box. There are no hidden rate solves in this iteration. The forward model includes every return path, with the linear and quadratic formulas used only to precondition the inverse. For two candidate vectors the separation in normalized data bounds their parameter separation from below by a constant times $\|z-z'\|_\infty$, by the same argument. ∎


## 7. What the observer spends

For the data in Theorem 2, direct probabilities are of order $\epsilon^2$ and selected two-hop probabilities of order $\epsilon^4$. Constants may depend on the stencil and parameter box. With $N$ independent trials per source, Bernstein's bound and a union bound over $b$ measured entries give, with probability at least $1-\delta$, a maximum **normalized** data error of order
\[
          \sqrt{\frac{\log(2b/\delta)}{N\epsilon^4}}
             +\frac{\log(2b/\delta)}{N\epsilon^4}.                            \tag{12}
\]
One may estimate the normalization from a direct edge and express the candidate parameters in those empirical units, since the empirical $\epsilon$ is within constant factors of the true one in this regime. The dimensionless inverse error is at most the normalized error times a box constant by (11). A finite-guide systematic probability error $\eta$ contributes another $O(\eta/\epsilon^4)$. A long guide or a certified interior plateau can therefore be expensive.

A regenerative experiment need not assume an external choice of launch at every step. Its first $N$ outgoing transitions at each site can be coupled to independent stacks of random transition draws sampled in advance, one per site. The inequalities for complete stacks still hold if collection waits for all stacks. The total number of clicks required is random and can far exceed $N$ times the number of sites. Conditioning on an unusually short collection time could bias the estimates. Gathering the data and the information that all sites have completed their runs is a physical communication task.

### The mixing time is a further physical scale

In model A with parity, write $D=\operatorname{diag}(d_i a_i)$ and let $W e_i=P_i/\sqrt{d_i}$ in Hilbert–Schmidt space. The self-capture formula extends to
\[
 S=D^{-1/2}P D^{1/2}=W^\dagger(I+\rho^2 L^2)^{-1}W .
\]
Sandwich the no-click resolvent between the normalized block projectors, with the two factors of $a_i$ absorbed by $R^{-1/2}$. Conjugation by parity anticommutes with $L$ and fixes the projectors. Thus the odd part vanishes between them. In particular the eigenvalues of the symmetrized kernel are nonnegative. As quadratic forms,
\[
 \frac{\rho^2}{1+\rho^2\Lambda^2}\, W^\dagger L^2W
      \ \le\ I-S\ \le\ \rho^2 W^\dagger L^2W .
\]
For a real vector $x$, expansion of $\|LWx\|_F^2$ gives
\[
         \sum_{i<j}\frac{4\|h_{ji}\|_F^2}{a_i+a_j}
          \left(\frac{x_i}{\sqrt{d_i a_i}}-\frac{x_j}{\sqrt{d_j a_j}}\right)^2.
\]
On the bounded-contrast rectangular tori above the spectral gap is of order $\rho^2/L_{\max}^2$ at weak hopping, with $L_{\max}$ the largest side length. For the lower bound keep the nearest edges, compare the weighted variance with uniform variance, and use the first nonconstant Fourier mode of the ordinary discrete Laplacian. For the upper bound test that same mode in a longest direction. All extra jump lengths are at most five and their weights are bounded, so the quotient stays of order at most $L_{\max}^{-2}$ before multiplication by $\rho^2$. The relaxation time of this sequence of re-emissions need not coincide with coherent wave travel time.

## 8. Finite moment calibration even for an unknown scalar Hamiltonian

The control construction in the companion paper permits additional passive measurements on guides. It sends part of each outgoing amplitude through $m$ extra links and adds or subtracts the delayed copy using an orthogonal junction. After summing over guide depth, the difference of the two output intensities reads the spectral weight times $\cos(mk)$. This follows from the outgoing Fourier coefficients in §1. An orthogonal rotation on every downstream copy of a bundle of equal chains simply changes basis at the junction. Different arm lengths contribute the relative phase. Since $U_m(\cos k)=\sin((m+1)k)/\sin k$ is a linear combination of cosines through order $m$, this supplies the Chebyshev moments of the emitted intensity. The mask is passive and the guides are private. Classical comparison still requires access to each result.

**Theorem 3.** Consider $n$ scalar live addresses with arbitrary Hermitian matrix $B$ in guide hopping units. Set $A=\operatorname{diag}(a_i)$ and assume $\|B\|+\|I-A\|<1$. For each localized launch, measure the total emitted spectral moments through order $4n-2$ and the probability of return to its own address. These quantities determine every $a_i$ without knowing $B$, including on a non-bipartite graph.

**Proof.** Write
\[
 F(z)=[I-zB+z^2(I-A)]^{-1},\qquad
 W_{ji}(k)=a_j|F_{ji}(e^{-ik})|^2,\qquad
 w(de)=\sqrt{4-e^2}\,de/(2\pi),\quad e=2\cos k .
\]
The measure $w$ is the pushforward of (4). By the jump of the live resolvent $G=zF$ from §2 the spectral measure of live vector $i$ is exactly $w(de)\sum_j W_{ji}(k)$. For $|z|<1$, use $E=z+z^{-1}$ in the spectral integral for $G_{ii}$ and divide by $z$. The Chebyshev generating function gives
\[
 F_{ii}(z)=\sum_{m\ge0}z^m\int U_m(e/2)\sum_j W_{ji}(k)\, w(de).
\]
The numerator of this rational function has degree at most $2n-2$, its denominator degree at most $2n$ with constant one. Two candidates agreeing through coefficient $4n-2$ are identical, since the cross product difference is a polynomial of degree at most $4n-2$ vanishing to order $4n-1$. Removable cancellations are harmless. In particular the diagonal response is fixed on the unit circle. Thus
\[
                a_i=\frac{p_{ii}}{\int|F_{ii}(e^{-ik})|^2\,w(de)} .            \tag{13}
\]
The denominator is positive because $F_{ii}(0)=1$. ∎

**Full directional version.** Measure the same moments at each destination separately. No other spectral orders are needed to determine each $W_{ji}$ as a function. Put $C(z)=I-zB+z^2(I-A)$ and $Q(e)=|\det C(e^{-ik})|^2$. The determinant has real coefficients by Hermiticity for real $z$, so $Q$ is a positive polynomial in $e$ of degree at most $2n$. Since $C(\bar z)=C(z)^\dagger$, multiplying
\[
               W_{ji}/a_j \ \pm\ W_{ij}/a_i
\]
by $Q$ gives for the sum a polynomial of degree at most $2n-2$, and for the difference $\sin k$ times one of degree at most $2n-3$. This separates the even and odd parts of the squared modulus of the adjugate entry, a trigonometric polynomial. For any two candidates, cross multiplication gives degrees at most $4n-2$ and $4n-3$, respectively. The moments of their difference against every polynomial through $4n-2$ vanish. Test with the respective cross numerator. The integrals of its square against $w/(Q Q')$ or $\sin k\,w/(Q Q')$ vanish, so both cross numerators are zero.

A known localized detuning at a pivot $p$ now changes $F$ by the same rank-one resolvent identity as for identical guides. At $z=-i$, a real shift $bP_p$ changes $F_{ji}$ to
\[
              F_{ji}+\frac{bz}{1-bzF_{pp}}F_{jp}F_{pi}.
\]
Here $G=zF$ has strictly negative definite imaginary part because $G^{-1}=iA-B$. Two distinct nonzero permitted shifts give real-linearly independent complex coefficients. The magnitudes and the two intensity differences therefore recover $F_{jp}F_{pi}\overline{F_{ji}}$. If the pivot row and column are nonzero, choose site phases making the off-pivot entries $F_{ip}$ positive. Using $j=i$ recovers $F_{pi}$ from the known nonzero $F_{ii}$. The remaining products reconstruct all entries. Inverting $G$ gives $B=iA-G^{-1}$. This last step uses pivot accessibility, static alternative configurations, and the same no-trapping promise in each configuration. Singular or poorly illuminated pivots require extra work. Equation (13) itself needs no detuning.

There is no uniform noise guarantee here. A rational interpolation near cancelled poles can be ill-conditioned. Multiplying the live part, guide interiors and entry links by one common scale still leaves all observations unchanged. An unresolved internal block also prevents replacing its matrix response by its scalar trace in (13).


## 9. Reproduction and limits of the calculation

Run `python capture.py` with NumPy and SciPy. All reported probabilities are simulated means. The reported joint errors are maximum absolute errors in the dimensionless vector used for the contraction, including the cosines. The principal example has a $6\times18\times18$ torus with two spin components per vertex. For computational economy the detector parameters vary across six layers and repeat within a transverse plane. The two transverse phase parameters per layer vary independently in the inverse. The theorem allows an unknown parameter at every address. The numerical experiment exercises only the restricted layered instance.

| Quantity | Reversible guide | Continuous absorption |
|---|---:|---:|
| Nominal $\rho$ before data normalization | 0.071 | 0.071 |
| Initial joint error | 0.0891 | 0.0146 |
| Refinement steps | 12 | 7 |
| Final joint error | $6.30\times10^{-11}$ | $5.77\times10^{-11}$ |
| Largest error of the recovered optical factors | $5.64\times10^{-12}$ | $3.44\times10^{-12}$ |
| Smallest of the selected transverse probabilities | $1.75\times10^{-8}$ | $2.24\times10^{-8}$ |

The full finite-rate response used transverse Bloch reduction and two different integration resolutions for synthetic data and inversion. The stopping rule in the calculation uses the known generating parameters to report the iteration count. On real data these parameters would be unknown. A certified contraction factor $q<1$ gives the usual error test from the difference of two consecutive iterates, multiplying the last step by $q/(1-q)$. The proof ensures contraction at sufficiently weak hopping. The numerical example demonstrates convergence for its chosen inputs and does not certify a uniform contraction factor at those numerical settings.

The smallest guide probability would require about 57 million independent launches for **one expected event** of that type at that source. Achieving the displayed inverse accuracy by counting is a very different task. An extensive supply of records, long enough storage and a way to pool observations are real costs. The clean numerical inverse should never be read as a feasible sample count.

Other checks include the exact stationary distribution, failure of detailed balance on a magnetic triangle, the reversible-kernel formula of §7, twenty unequal-parameter integral tests, the direct path floor, and a finite guide of increasing length. For lengths 20, 40, 80 and 160, read at dimensionless time $0.4L$, the largest address errors in the small example were about $2.35\times10^{-6}$, $4.20\times10^{-7}$, $4.88\times10^{-8}$ and $2.28\times10^{-9}$. This cut is a direct finite simulation, beyond the especially conservative series estimate in §1.

On a scalar four-address magnetic example the total moments through order 14 and the four return probabilities recovered the four unknown entrance strengths with largest error below $10^{-12}$. A separate test of the pivot step supplied the exact directional intensities at $z=-i$ and recovered the scalar live generator to within $10^{-10}$ up to site phases. This latter check does not numerically implement the rational inversion for every directional density. The analytic uniqueness argument is in §8.

### Dependence on the main work

See *The Geometry of Possible Interactions* for the optical stencil and *How an Observer Builds a Standard* for the closed uniform guide, spectral readout and pivot protocol. The arguments above extend these constructions to unequal unknown strengths. None provides an independent source of energy, common time orientation, frictionless reset, automatic launch preparation, or a derivation of the optical family from arbitrary matter. An address comparison can use the routes of the model itself, but the time and resources to compare the resulting records still have to be paid.

