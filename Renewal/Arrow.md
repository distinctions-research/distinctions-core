# How quickly can the correction to a record current decay?

*An Arrow from Every State* uses a position whose increment at depth $n$ is
$c_n=1-\tfrac23\,2^{-n}$. On a tree with three letters this is the fastest
decay compatible with positive acceleration **among geometric corrections**.
Both its rate and its amplitude are forced at that endpoint.

## From the hopping rule to a positive form

Write $b=d-1\ge2$ for the number of children away from the root. In a
sector starting at depth $\ell$, put $B_0=b+1$ if $\ell=0$ and $B_j=b$
otherwise. The multiplicities obey $p_0=1$ and $p_{j+1}=p_j B_j$.
Write $x_j$ for the amplitude per site. The adjacency acts by
$(Ax)_j=x_{j-1}+B_jx_{j+1}$ with the parent omitted at zero.

Let $f$ be diagonal with increments $c_{\ell+j}$, $H=-A$, $J=i[f,A]$
and $K=i[H,J]=[A,[f,A]]$. For any nonzero wave supported on $j<N$,
write $\delta_j=c_{\ell+j+1}-c_{\ell+j}$. Then

$$
2\langle x,Kx\rangle_p
\ \ge\ \sum_{j<N}p_jB_j\delta_j\,|2x_j-bx_{j+2}|^2\ >0 .
$$

The last occupied level contributes a strictly positive square. A hop
out of the support and back still contributes to the commutator.
Cutting the tree at the last occupied level would change the result.

[ArrowCurrent.lean](ArrowCurrent.lean) preserves the supplied edit and
parity proofs. [ArrowSector.lean](ArrowSector.lean) derives the actual
commutator coefficients. [ArrowEnergy.lean](ArrowEnergy.lean) treats both
boundary levels and identifies a two-step difference that cancels in the
sum. [ArrowStrict.lean](ArrowStrict.lean) proves `form`, `strictly_positive`
and `complex_positive` for integer components, multiplying position and
increments by $3\cdot2^{N+\ell}$ to clear denominators.

## Why the coefficient is sharp

Here is the algebra connecting the more general family
$c_n=1-\alpha\rho^n$, $\alpha>0$, $0<\rho<1$, to the tests in
[ArrowSharp.lean](ArrowSharp.lean). Put $y_j=\sqrt{p_jB_j\delta_j}\,x_j$.
The two-step coefficient uses $\delta_{j+2}=\rho^2\delta_j$, so the
cross term is $-2\operatorname{Re}(\bar y_j y_{j+2})/\rho$.
The interior diagonal is $2/\rho$. Completing the squares leaves

$$
\langle x,Kx\rangle_p
=\rho^{-1}\sum_{j\ge0}|y_j-y_{j+2}|^2
+\frac{2E_0}{\delta_0}|y_0|^2
+\frac{2E_1}{b\delta_1}|y_1|^2 ,
$$

where $E_0=c_\ell-\delta_0/(2\rho)$ and
$E_1=bc_{\ell+1}-B_0c_\ell-b\delta_0/2$.
The root is the hardest case. Away from it $E_0$ increases and
$E_1=b\delta_0/2>0$. Each negative endpoint term fails on a single
parity sequence $L,L-1,\ldots,1,0$. The difference cost grows linearly
in $L$ and the boundary term quadratically. Thus at the root

$$
\frac{2}{2+b(1-\rho)}\le\alpha\le\frac{2\rho}{1+\rho}
\quad\Longleftrightarrow\quad E_0,E_1\ge0 .
$$

The interval is nonempty exactly when $b\rho\ge1$. At $b=2$ and
$\rho=1/2$ both bounds equal $2/3$.

Lean checks the finite taper and both directions of the integer row
test, the dyadic interval, and necessity and sufficiency of the rate
bound for the cleared rational endpoint inequalities (`geometric_iff`). The general
change of variables above is a written derivation. The full tree
decomposition, extension to infinite waves and time evolution remain
analytical. Strict positivity alone gives no uniform lower bound or
lifetime for a directional memory.
