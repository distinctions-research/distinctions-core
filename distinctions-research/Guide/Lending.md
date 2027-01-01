# Can two busy neighbors lend to each other?

Two collisions take place side by side. At each collision two unknown quantum jobs must either trade places or continue straight. Every available register already holds part of a job. Can either collision use the other’s registers without spoiling the work?

**Both can borrow at once.** Each job has two four-level parts, A and B. To route its A parts, the left collision borrows the two B parts on the right. At the same time the right collision borrows the two B parts on the left. In the second stage they borrow the very A parts they just finished routing.

To see why the loans work, first ask which collisions need help.

## One miss determines the rule

Follow a straight path through the collisions. Call it a ray. Each ray carries one binary mark. The same reversible rule updates the two incoming marks at every collision, independently of the work. Exchanging the rays exchanges the outputs and leaves the trade decision unchanged. Suppose at least one pair can miss a trade.

Require every ray to trade within some finite number of encounters from every starting assignment. Can we arrange five misses in a row? If each mark has a partner that makes it miss, choose one, see which mark comes out, then choose the next partner. This gives a run of any length.

Those partners really can arrive in that order. Take the complete set of marks just before a row of crossings. Assign the desired bits to the distinct opposing rays. [Undo all earlier crossings](../distinctions-lean/Distinctions/Observer/EncounterLoanFront.lean#L109) to obtain a launch that presents exactly that word.

So [one mark always trades](../distinctions-lean/Distinctions/Observer/EncounterLoanMarks.lean#L78). Call it 1. Symmetry leaves only 00 as a possible miss. Its outputs must agree, and returning 00 would allow endless misses. Reversibility now forces the following [two choices](../distinctions-lean/Distinctions/Observer/EncounterLoanLaws.lean#L40).

| Incoming marks | Decision | Rule one | Rule two |
|---|---|---|---|
| 00 | Miss | 11 | 11 |
| 01 | Trade | 01 | 10 |
| 10 | Trade | 10 | 01 |
| 11 | Trade | 00 | 00 |

A miss gives both rays a guaranteed trade next time. **Any finite deadline implies a [deadline of two](../distinctions-lean/Distinctions/Observer/EncounterLoanMarks.lean#L139).** A rule that [conserves the number of ones](../distinctions-lean/Distinctions/Observer/EncounterLoanMarks.lean#L149) cannot satisfy these conditions. With a uniformly random complete launch, [three quarters](../distinctions-lean/Distinctions/Observer/EncounterLoanLaws.lean#L91) of the assignments trade at any specified crossing.

## How the loan disappears

The masses reflect. A job staying on its mass therefore trades rays. At 00 an extra swap must cancel that trade.

Consider just the A parts. Swapping them leaves the symmetric component alone and changes the sign of the antisymmetric component. For example, the sum of orders 01 and 10 stays fixed while their difference reverses. Changing the sign of the difference exchanges the two orders.

The two B lenders together have sixteen dimensions. [Sort their coordinates](../distinctions-lean/Distinctions/Observer/EncounterLoanSlots.lean#L72) into ten symmetric and six antisymmetric directions. Pair directions of the same kind. This [preserves inner products](../distinctions-lean/Distinctions/Observer/EncounterLoanUnitary.lean#L35) and gives eight pairs on which the same two-dimensional pulse sequence can act.

On each pair a [sequence of rotations](../distinctions-lean/Distinctions/Observer/EncounterLoanPulse.lean#L42) driven by the mark sum gives an operation $B$. It cancels to identity at sums one and two. At zero it gives $-iX$, with $X$ the Pauli interchange. A second operation $C$ gives $-iZ$ on antisymmetric work and identity otherwise. The diagonal Pauli matrix $Z$ changes the sign of the second coordinate.

Since $XZ=-ZX$, the [combined operation](../distinctions-lean/Distinctions/Observer/EncounterLoanPauli.lean#L54) $BCB^{-1}C^{-1}$ gives minus identity exactly on antisymmetric work at 00. Everywhere else it gives identity. That sign supplies the [extra swap](../distinctions-lean/Distinctions/Observer/EncounterLoanWork.lean#L47). Every lender coordinate comes back.

## What returns with the work?

The [reciprocal theorem](../distinctions-lean/Distinctions/Observer/EncounterLoanOverlap.lean#L45) composes both stages and reflection on the joint amplitude table. The equality holds for each value of an untouched reference index, so the loans also preserve correlations with outside systems.

The construction assumes joint control of both lenders and access to the active swap sectors. It supplies a schedule for a selected pair of crossings. Following one job to check whether it meets a new physical partner requires a [separate history test](Renewal.md).

[Continue to the second encounter](SecondEncounter.md)
