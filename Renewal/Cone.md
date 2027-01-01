# When does a local reader need two signals to travel at the same speed?

A source writes one sign into two outgoing fields. Suppose separate receivers can only measure observables that preserve each receiver's parity. If the fields arrive in different thin shells, then most of the first field lands in receivers that see little of the second. This gives a quantitative limit on how reliably even a coordinated set of these receivers can read the sign.

## A bound from the receiver's radial span

Write $p_j$ and $q_j$ for the fractions of the two fields in block $j$, with each list summing to one. Suppose each block covers radii within $d$ of its assigned central radius. At time $t$ at least $1-a$ of the first field lies within $w_+$ of radius $c_+t$, and at least $1-b$ of the second lies within $w_-$ of $c_-t$. Take $0\le a,b\le 1/2$.

If

$$
|c_+-c_-|t > w_+ + w_- + 2d,
$$

no block can meet both shells. For the tracial two-component preparation of Recursion LXVI, the squared bias after separate parity averaging is $D^2=\sum_j p_j q_j$. Then

$$
\boxed{D^2\le a+b-2ab.}
$$

Group the blocks that can meet the first shell. They contain first-field mass $1-u$ and second-field mass $v$, with $u\le a$ and $v\le b$. The sum of the products inside each group is bounded by the product of its totals. Thus $D^2\le(1-u)v+u(1-v)$. This expression increases in each argument up to one half. Two blocks carrying $(1-a,b)$ and $(a,1-b)$ attain the bound as mass profiles. Actual dynamics need not attain them.

For instance, if both shells contain 99% of their respective fields, separated blocks can give at most $D=\sqrt{0.0198}$, about **57.04%** equal-prior success. For the guarantee over arbitrary input backgrounds in *How an Observer Travels*, Theorem 5, the bias is at most $\max_j\sqrt{p_jq_j}$. The squared guarantee is therefore at most $\max(a,b)$, or 55% success in the example.

[The finite receiver proof](ConeDelivery.lean) uses integer masses totaling $M$, radii in doubled units and widths that already include the block allowance $d$. The theorems `tracial`, `tight`, `guaranteed` and `price` check the inequalities and the two-block extremizer. The quantum formulas translating mass profiles to bias come from the cited works. Shell localization is an explicit premise. Wide ballistic distributions from a site launch need not satisfy it.

## From a successful delivery to a coupling constraint

For the two fields of Recursion LXVI, pp. 47–48, the characteristic speeds and their gap in ordinary units are

$$
c_\pm=\tfrac32 |J\pm h|,\qquad
|c_+-c_-|=3\min(|J|,|h|).
$$

Consequently a higher bias than the separated-shell bound requires

$$
3\min(|J|,|h|)t\le w_++w_-+2d.
$$

For fixed couplings and successful flights of unbounded duration with sublinear total width, this forces $Jh=0$. A nonzero transition amplitude from straight-straight to shifted-shifted means $h\ne0$, leaving pure pair conversion. This uses the ability to act on a straight pair. A population prepared in a different pattern need never have started in complete agreement.

The finite inequality holds for any single tested date. The limiting implication is a written consequence. In common integer coupling units, `Cone.Delivery.select` already forces $J=0$ when the total doubled width falls below $6t$ and the creation channel is live. The same theorem applies to rational data after a common rescaling. With no lower bound on the unit of coupling, a finite test only limits the smaller magnitude.

## Where the speed formula enters

[The edge calculation](ConeSelect.lean) reduces the Majorana sign block of *While the Road Is Changing*, Part XI, to the amplitudes $h$ for equal signs and $J$ for opposite signs after stripping off the common flip and phase. [The algebraic proof](ConeAlgebra.lean) proves the scalar squared-speed criterion from explicit laws valid over the reals, gives an integer instance and establishes the exact finite-resolution estimate.

[The symbol calculation](ConeSymbol.lean) uses coordinates $x+i\sqrt3\,y$ and regular unit bonds. At a standard valley the three bond phases are $1,\omega,\bar\omega$, with $\omega=(-1+i\sqrt3)/2$. A weighted sum of these phases with real weights vanishes exactly when all three weights agree. Requiring this separately for $J_i+h_i$ and $J_i-h_i$ forces uniform $J_i$ and uniform $h_i$ on the three directions. This argument requires the regular valley location.

The doubled directional projections of momentum $(x,\sqrt3\,y)$ are $2x,-x+3y,-x-3y$. Summing with doubled phases gives $6(x\pm i\sqrt3\,y)$, four times the linear coefficient up to a common phase. Squaring the two-sublattice symbol yields the scalar $36(J\pm h)^2(x^2+3y^2)$ in these cleared units. Even one nonzero momentum suffices to test equality **if both characteristic forms are separately accessible**. The proof checks the cleared coefficients exactly. Passing from the lattice to an envelope, propagating a chosen launch into sufficiently narrow shells and arranging the block measurements are independent physical or analytical requirements. Other sectors can have different speeds.
