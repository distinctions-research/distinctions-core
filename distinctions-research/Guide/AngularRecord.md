# Who carries the angular record?

Two moving carriers trade jobs, separate and meet new partners. Each takes a spin pair and an angular register along for the ride. What happens if we slip in a register from an independent run?

In the experiment below, every measurement on the spin pair alone gives the same statistics as before. So does every measurement on the register alone. Yet the next trade puts two distinct jobs in the wrong order **one time in nine**. We can even use the errors to measure how much of the record each carrier lost.

[Compare the encounter models](SecondEncounter.md) · [Inspect the error calculation](../distinctions-lean/Distinctions/Observer/EncounterAngularScore.lean)

## A record that travels

The two spins have one ready state, the singlet $s$, and three failed directions, the triplets $t_1,t_2,t_3$. Start each angular register in a scalar state $o$ that stays fixed under rotations. Give it three more modes $v_1,v_2,v_3$ that rotate together as a vector.

At each meeting, exchange these states on each carrier separately.

$$
s\otimes o \longleftrightarrow
\frac{1}{\sqrt{3}}\sum_{j=1}^3 t_j\otimes v_j,
\qquad
t_j\otimes o \longleftrightarrow s\otimes v_j.
$$

The first exchange couples two scalars. In matrix coordinates the sum on the right is $I/\sqrt{3}$, unchanged by $X\mapsto RXR^T$ for any orthogonal rotation $R$. The second exchange couples two copies of the same vector action. Fix the remaining trace-free tensors. This explains why [the full unitary commutes with rotations](../distinctions-lean/Distinctions/Observer/EncounterAngularArm.lean).

On the [eight operating directions](../distinctions-lean/Distinctions/Observer/EncounterAngularCycle.lean), a singlet test would give opposite answers before and after conversion. Apply a signed quarter turn to the antisymmetric job component whenever the spin pair is ready, once on either side of the conversion. The pair contributes exactly one phase, $i$ or $-i$, even on superpositions. [Matching signs](../distinctions-lean/Distinctions/Observer/EncounterAngularPair.lean) multiply to $-1$, exchanging the jobs. Opposite signs give straight passage.

[Two conversions](../distinctions-lean/Distinctions/Observer/EncounterAngularHistory.lean) restore the local record after accounting for the job phases. The model supplies the initial scalar, both pulses and transport of the spin pair with its register. The partner can change.

## Why three modes fall short

Two failed pairs carry nine independent triplet amplitudes. Sending both pairs to singlets would fill two three-mode registers completely. Even a joint conversion must respect rotations.

Here is a way to test that possibility. On the output, projecting the first register onto the scalar line commutes with rotations. Exchanging the two identical registers does too. Those two operations fail to commute with each other.

On the input, [a finite set of rotations](../distinctions-lean/Distinctions/Observer/EncounterAngularAxes.lean) already forces every commuting operator to have symmetric matrix entries. The product of any two such operators also has symmetric entries, so they commute. An invertible transfer would [carry the conflicting operations back](../distinctions-lean/Distinctions/Observer/EncounterAngularBound.lean) to this input. That contradiction makes [four modes per carrier](../distinctions-lean/Distinctions/Observer/EncounterAngularTight.lean) sharp for the stated transfer test.

## Read the loss from two scores

Start the spins completely mixed. Replace one angular register after the first conversion. The [two reduced states](../distinctions-lean/Distinctions/Observer/EncounterAngularMarginals.lean) survive, but [a weight of $2/9$](../distinctions-lean/Distinctions/Observer/EncounterAngularWeight.lean) now lies outside the operating space. One missed quarter turn makes the order of two orthogonal jobs a fair coin toss. This gives the $1/9$ error.

For two independent carriers let $p,q$ be their respective outside weights. Test the same input ensembles on a trade and on a straight passage. Their error rates are

$$
T=(p+q)/2,\qquad S=T-pq.
$$

When both miss, the jobs go straight. That explains the difference $T-S$. With two independent replacements, $T=2/9$ and $S=14/81$. The [identification proof](../distinctions-lean/Distinctions/Observer/EncounterAngularReadout.lean) recovers the two weights as the roots of $x^2-2Tx+(T-S)=0$. Either carrier could own either root. The calculation uses the specified action on the trace-free tensors and independence between carriers.
