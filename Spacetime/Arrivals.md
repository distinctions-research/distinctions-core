# Can the controller come back clean after doing the wrong job?

Yes. A temporary change to a request can spoil **every output** even when the controller returns exactly to its starting state. The simplest way to see what a return certifies is to follow two bits through the exchange.

## 1. Which way did the signal go?

In ReturnHome XXXV, the arriving gate sends $(a,b)$ to $(b,a\oplus b)$, where $\oplus$ means XOR. Keep the first output and pair the second with the available bit $a$. The [inverse gate](Spacetime/RH35Exchange.lean#L17) takes that pair to $(b,a)$. The [three resulting labels](Spacetime/RH35Exchange.lean#L23) are $(b,b,a)$. Using the [forward gate again](Spacetime/RH35Exchange.lean#L24) fails already at $a=1,b=0$. This is a calculation on Boolean labels.

The same two gates appear in Recursion XXX under the names [back and up](Spacetime/C30Arrivals.lean#L20), respectively. On the return journey, [two labels with the same mask](Spacetime/C30Arrivals.lean#L35) give

$$
(a\oplus b)\oplus(a\oplus c)=b\oplus c.
$$

A [completed sweep](Spacetime/C30Arrivals.lean#L72) replaces every bit $b_i$ of any nonempty finite list by $b_i\oplus c$, in order, then appends $c,a$. A [missed return](Spacetime/C30Arrivals.lean#L77) leaves the right bit exactly when $a=c$. The theorem specifies the path of the gates. Whether the encounters occur is a separate question.

## 2. Check the output as well as the controller

XOR cancellation is the two-element case of a [group identity](Spacetime/C30Relative.lean#L58). For any group, $(hu)^{-1}(hv)=u^{-1}v$. Call this relative label $d$. In the [allowed finite histories](Spacetime/C30Relative.lean#L419), later entries can change while the oldest request survives. Each recorded job sends every input $y$ to $dy$.

Now replace $d$ by $ad$ for one encounter, with $a$ different from the identity. Undo the change on the controller afterward. The [fault survives in every output](Spacetime/C30Relative.lean#L242) because $(ad)y=dy$ would force $a$ to be the identity by cancellation. Even [one output](Spacetime/C30Relative.lean#L252) distinguishes the requests.

## 3. Can order leave a phase?

In a separate amplitude model, a selector chooses the order of a shift and a phase operation on four states. [Exchanging their order](Spacetime/C30Order.lean#L70) adds a quarter turn $(x,y)\mapsto(-y,x)$. The [joint identity](Spacetime/C30Order.lean#L136) returns the prepared selector and applies that extra turn in the selected sector, even with an arbitrary reference index.

A second calculation compares [transport alone](Spacetime/C30Crossing.lean#L53) with [transport around a mixing operation](Spacetime/C30Crossing.lean#L48). Only the latter adds the sign. For the specified four-visitor product $D$, [moving the observable through the product](Spacetime/C30Crossing.lean#L96) gives $Z_3D=D(-X_1Y_2)$. [The all-zero input](Spacetime/C30Crossing.lean#L102) already distinguishes $Z_3D$ from $DZ_3$. These finite identities leave waiting times and scattering limits open.

## 4. When does reversing the order require another route?

Honeycomb XXX uses **nonnegative weights** on a finite set. If $AB=BA$, a positive $A$ step followed by a positive $B$ step [forces a route in the opposite order](Spacetime/D30Closure.lean#L58) between the same endpoints. Can it go through the same middle site $y$?

A [local error bound](Spacetime/D30Closure.lean#L77) guarantees an alternative whenever

$$
|(AB-BA)_{xz}| < A_{xy}B_{yz}-B_{xy}A_{yz}.
$$

Through $y$ alone, the reverse route contributes too little. Some $v\ne y$ must satisfy $B_{xv}A_{vz}>0$. To see why strictness matters, take three distinct sites with only $A_{xy}=B_{yz}=1$ nonzero. Both sides equal one and no reverse route exists.

A [two-site example with a loop](Spacetime/D30Sharp.lean#L15) shows that even symmetric weights with nested supports can fail to [reroute at equality](Spacetime/D30Closure.lean#L51). The bound supplies neither uniqueness nor a global lattice. Its proof counts positive contributions. Complex amplitudes in the preceding examples can cancel.

## 5. When can two routes cancel forever?

Start two jobs on a Y-shaped graph with three leaves. One sits at the hub and the other on leaf A. A job can move into a neighboring vacancy. Both starting sites can be empty only when the jobs reach leaves B and C. Although the four physical sites form a tree, the six possible occupied pairs form a cycle. Going around it once interchanges the two jobs.

In the antisymmetric sector the interchange contributes a minus sign. Choose a basis in which only the closing edge changes sign. The [resulting matrix](Spacetime/I10Fork.lean#L29) is symmetric under transpose and commutes with a signed half-turn $J$ with $J^2=-I$. Its exponential has both properties too. They [force the entry between opposite configurations to vanish](Spacetime/I10Fork.lean#L38). This [all-time obstruction](Spacetime/I10Fork.lean#L66) holds even for unequal spoke rates. The [stronger identity](Spacetime/I10Fork.lean#L59) allows any diagonal repeated halfway around the cycle.

This distinction matters for D30 and for the next example. Paths can exist even when the transition amplitude is zero.

[The finite check](fork_check.py) reconstructs the two sectors by moving occupation labels. It checks the signs in the six-state reduction with three independent rate coefficients. Among 38 connected labeled graphs on four sites and six occupied starts per graph, exactly 72 of the 228 unit-rate cases permit clearance in the symmetric sector alone. Among trees all 24 fork starts qualify and none of the 72 path starts do. The enumeration and the passage from occupation moves to the matrix are separate from the Lean proof. The infinite lead and the later wave packet in Idle X remain outside it.

## 6. Can one local price predict a collective rearrangement?

In Gravity XXXVI, keep the alternating workers fixed. Cut the remaining slots at a spare vacancy. Place $m\ge2$ separated pairs, each followed by at least one hole. Compare the cost of a five-site launch with a second arrangement in which the two extra particles are apart. Write $\Delta$ for the latter price minus the launch price.

Assume the split and middle arrangements cost exactly as much as the launch. Require $\Delta\ge0$ and exclude a price-preserving eight-hop exchange of the two marked spins. If $\Delta=0$, [an explicit path](Spacetime/G36MovingPair.lean#L116) performs the forbidden exchange. Thus $\Delta>0$. [Grouping the load into a block](Spacetime/G36MovingPair.lean#L241) gives a cheaper configuration of equal length and load. [The saving is exactly](Spacetime/G36MovingPair.lean#L265)

$$
(m-1)\Delta.
$$

The local comparison replaces separate sign restrictions on the price table. A positive saving says nothing about how long it takes to reach the block. Deriving the two price equalities or excluding the path from an amplitude measurement would require further arguments.

**Two prices also predict exchange paths.** Keep the same price table and look at the 14-site ring with five fixed exterior sites. Measure just two of the twelve listed intermediate configurations. The assertion that each costs twice the launch price is [equivalent to the split and middle equalities](Spacetime/G36Choice.lean#L35). It [certifies 324 distinct ordered pairs of paths](Spacetime/G36Choice.lean#L44), each consisting of two legal six-hop routes that start from different marked configurations and meet at the same midpoint. Prices stay constant throughout. This is a lower bound on path pairs. Their signs and the resulting amplitude are separate questions.

Now allow prices of either sign. The same two tests [force at least one of three outcomes](Spacetime/G36Choice.lean#L56) for each separated configuration under consideration.

- The distant arrangement beats the isolated launch.
- The marked spins can exchange by eight price-preserving hops in the five-site window.
- A configuration of equal length and load is cheaper by $(m-1)\Delta$.

The eight-hop alternative concerns one launch. The [324 witnesses](Spacetime/G36Exchange.lean#L266) concern two launches on the specified ring. The two conclusions coexist.

## 7. What does one clock constrain?

Idle IX compares two normalized responses, one with the second amplitude scaled by $x>0$. Under the stated flux budget and both exact response equations, [the second amplitude vanishes](Spacetime/I09OneClock.lean#L95) for $x\ne1$. In the scalar error model, errors bounded by $e$ give [the stability estimate](Spacetime/I09OneClock.lean#L120) $|x-1|b\le e$ for nonnegative leakage $b$. The test loses sensitivity as $x$ approaches one. In the specified nonnegative integer contact model, leaving LL and HL unchanged [forces a change of $-8$ times HH](Spacetime/I09OneClock.lean#L215). These results assume the response equations or the contact model. The continuum scattering analysis remains on paper.

Idle X asks a different question. Suppose every available pair of contacts meets every other pair. If no contact belongs to every menu, [the possible pairs form a triangle](Spacetime/I10Continuations.lean#L78), even if the nonempty pool is infinite. In the model that routes two values by a permutation and keeps the common one in place, [a circuit around that triangle exchanges the two values](Spacetime/I10Continuations.lean#L175). The classification alone does not prescribe this model.

For a single operation in coordinates, [two exact symmetry tests are equivalent to a scalar identity matrix](Spacetime/I10Continuations.lean#L535) in the frame that identifies the continuing contact. One test uses an untouched witness. The other compares the two live jobs. Lean checks the algebraic conditions on the entries. Preparing the tests and implementing the operation remain separate tasks.

## 8. Which return readings are enough?

The controller in §2 could come back clean while every output was wrong. In the D31 echo model a particular intermediate reading is more informative. Write $U$ for one step of additive norm-preserving evolution. Let $S$ reverse the step, so $USUS=I$, and start with $Sx=x$. Then [Lean checks](Spacetime/D31Feedback.lean#L63)

$$
\|U^2x-x\|=\|Ux-SUx\|.
$$

When $S$ is also an isometry, finding $Ux$ within $\epsilon$ of any fixed point of $S$ gives [a return within $2\epsilon$](Spacetime/D31Feedback.lean#L68). This requires the reversal identity on the evolution. Observing an arbitrary reset register supplies no such identity.

**A smaller test for two marked endpoints.** Each candidate $p$ has nonnegative weight $w_p$ and nonnegative mass $r_p$. Only the original candidate $a$ may contain both marked endpoints $u,v$. The [original test](Spacetime/D31Feedback.lean#L198) uses two scalar moment equations and conservation of a table of coefficients. Only a weighted sum of the two marked rows is needed for the [error bound](Spacetime/D31Totals.lean#L39).

For $q>1$, assume each candidate's coefficients at a marked endpoint sum to $(q-1)r_p$ when that endpoint belongs to the candidate and to zero otherwise. Let $T$ be the sum over the two endpoints, weighted by $w_p$. Write $d=\sum_p w_p r_p-r_a$ and denote the extra unknown by $\ell$. Define the fourth and sixth residuals in the reduced model by $e_4=-8d-\ell$ and $e_6=-(80q+22)d-(17q+4)\ell$. Then

$$
(1-w_a)r_a\le
\frac{e_6-(17q+4)e_4}{56q+10}+2r_a-\frac{T}{q-1}.
$$

The first fraction eliminates $\ell$. The endpoint sum counts every candidate at most once except $a$. For normalized weights and $r_a>0$, a zero right side forces all weight onto $a$. No individual coefficient needs to be conserved. Producing these moment residuals from the microscopic evolution is a separate calculation in [D31](Manuscripts/D31/What_the_Next_Collision_Knows.pdf).

See the [manuscripts](Manuscripts/README.md) and [theorem map](claims.tsv) for scope. Run **python3 -B Spacetime/fork_check.py** from the repository root to reproduce the four-site counts.
