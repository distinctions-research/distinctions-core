# How a place begins

Suppose one reader disappears. Another reader elsewhere can answer its three sign questions as well as a joint test on the whole population. How many sites could still share the work of remembering those answers?

Under the finite assumptions below, **two specific readers already account for the full surviving signal**. Their projected signs are identical. Each is the arithmetic mean of the two original local signs. The proof allows arbitrary operators on the remaining sites.

[Read the finite criterion](../distinctions-lean/Distinctions/Observer/SustainPlacesProjection.lean#L66) · [See the four vanishing blocks](../distinctions-lean/Distinctions/Observer/SustainPlacesBlocks.lean#L71) · [Find the cycle](../distinctions-lean/Distinctions/Observer/SustainPlaces.lean#L688)

## Which measurements suffice?

Call the two local signs $G,H$ and their surviving images $X=PG,Y=PH$. Use the real trace pairing $\langle B,C\rangle=\tau(B^*C)$, with a faithful positive trace and unit squared length for each local sign. The two signs are orthogonal. Choose the first reader so that $\|X\|^2\ge\|Y\|^2$.

The [projection assumptions](../distinctions-lean/Distinctions/Observer/SustainPlacesProjection.lean#L17) say that $P$ is additive, idempotent and symmetric for this pairing. It respects adjoints and its image is closed under cubes. For each axis a total $J$ is fixed by $P$. The total is the sum of the two signs and an outside term acting only on the remaining sites. The pairing of each sign with its matching total is one, and with the other totals is zero.

Take three aligned sign axes at each site. Distinct axes at one site anticommute. Use the same two readers for the three axes and the three sums of two different axes. For each direction require the squared-length ordering above. Require the second reader's absolute correlation with the first image to match or exceed the scores of two joint tests.

| Joint test on the normalized image $X$ | Score |
|---|---|
| $X$ | $\tau(X^2)$ |
| $(3X-X^3)/2$ | $(3\tau(X^2)-\tau(X^4))/2$ |

The [formal inequalities](../distinctions-lean/Distinctions/Observer/SustainPlacesProjection.lean#L25) clear the scale factors for the pairwise sums. Competing with all admissible joint tests would include these two when the normalized image is a self-adjoint contraction. Lean checks that [the scalar cubic preserves the interval from minus one to one](../distinctions-lean/Distinctions/Observer/SustainPlacesCubic.lean#L16). The finite theorem assumes the two score comparisons directly.

## Why the cubic matters

Projection symmetry gives $\langle X,H\rangle=\langle X,Y\rangle$. The first comparison forces the squared length of either $X-Y$ or $X+Y$ to vanish. Both images have the same nonzero pairing with a conserved total, which [excludes the opposite sign](../distinctions-lean/Distinctions/Observer/SustainPlacesPair.lean#L72).

The second comparison now gives $\tau(X^4)\ge\tau(X^2)$. Because $X^3$ also belongs to the projected space, the squared error satisfies

$$
\|(G-X)X\|^2=\tau(X^2)-\tau(X^4).
$$

The right side is nonpositive. A squared length cannot be negative. Applying the [same calculation](../distinctions-lean/Distinctions/Observer/SustainPlacesCubic.lean#L68) to $H$ gives $GX=HX=X^2$. Thus the two signs agree everywhere the projected answer has support. This argument uses no eigenbasis of the surviving operator.

## The four diagonal blocks

The calculation uses a specific basis on two qubits. It consists of a singlet $s$ and three triplet vectors $b_a$. The input fixing this basis is

$$
D_a=\frac{G_a-H_a}{2}
=|s\rangle\langle b_a|+|b_a\rangle\langle s|.
$$

Every entry may itself be a matrix on the rest of the population. Write $X_a=PG_a$. The support equation $D_a X_a=0$ kills the rows at $s$ and $b_a$. Self-adjointness kills the corresponding columns. Testing a sum of axes gives the [polarized identity](../distinctions-lean/Distinctions/Observer/SustainPlacesBlocks.lean#L46)

$$
D_a X_b+D_b X_a=0.
$$

Take row $s$ and column $b_b$. The result is $(X_a)_{b_b b_b}=-(X_b)_{b_a b_b}=0$. This removes the remaining diagonal blocks. The [partial trace](../distinctions-lean/Distinctions/Observer/SustainPlacesBlocks.lean#L76) over the pair vanishes as an operator, so the outside term contributes nothing to the pairing with $J$.

Consequently $1=\langle X,J\rangle=2\|X\|^2$. The components along $G,H$ already exhaust this squared length. The [pair average](../distinctions-lean/Distinctions/Observer/SustainPlacesPair.lean#L99) follows. The correlation $1/2$ corresponds to $3/4$ correct answers for a fair binary sign.

## From a pair to a cycle

A third site in the same family would have to explain a nonzero family member invisible there. The [bracket argument](../distinctions-lean/Distinctions/Observer/SustainPlacesBracket.lean#L48) makes this precise. It assumes that the family contains the commutator of the conserved pair sum with a second total. That commutator is nonzero and commutes with every observable confined outside the pair. Faithful action of the family at each participating site therefore excludes a third participant.

Now count incidences between sites and families. Suppose every family has exactly two sites and every site has exactly two families. Require a connected pattern with at least one site and at most one incidence for any given site and family. The [cycle theorem](../distinctions-lean/Distinctions/Observer/SustainPlaces.lean#L688) constructs a cyclic enumeration and proves that each family joins consecutive sites. No starting site is required. For two sites, two different families can join the same two endpoints.

The [slack estimate](../distinctions-lean/Distinctions/Observer/SustainPlaces.lean#L641) also allows sites with fewer than two families and families with more than two sites. The number of exceptions is at most twice the difference between the site and family counts.

## What remains open here

The finite results leave several bridges to the physical model. They assume the aligned two-qubit representation and the projection laws. Deriving those laws from stochastic motion, deriving the score comparisons from a laboratory protocol and obtaining faithful family actions need separate arguments. Cyclic incidence supplies neither a metric nor a preferred direction. The [ordered-slot model](Slots.md) starts with both rank and side information.
