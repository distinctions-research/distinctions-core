# Why the disk drops out

Put a red card or a blue card in a box. A friend opens it and tells you the color. Now let a biased coin choose the card. Over many runs your friend can measure the bias, even though a single opening still has only two outcomes.

The possible biases fill a line segment from all blue to all red. Could another kind of box have a whole disk of possible preparations while still carrying only two perfectly distinguishable messages?

A disk passes the first test. Pick a diameter. Call one end yes and the other no. Project the state onto the diameter. The fraction of the way from no to yes gives the probability of yes. This is a perfectly good binary test. You can make one pointing in any direction.

![The interval, disk and square each admit a pair of opposite readings.](../Reader/shape.png)

The square illustrates a subtlety. Halfway along an edge sits a mixture of two corners. A rule that applies everywhere on the boundary must cover that mixture too.

The disk runs into trouble when we ask **where the answer goes**.

## Two boxes on a bench

A device takes the first box and a second, blank box. It puts the answer in the second box. For the two inputs at the ends of the chosen diameter the answer must be certain. We also insist that we can run the device backwards on the pair.

There is an easy way to meet part of that specification. Exchange the boxes. The original box is now blank, whichever input we used.

Try to do a little better. For just one of the devices, insist that the two certain inputs leave *different* states in the original box. Even a very poor statistical clue will do. Under the rules below, that small change is enough to exclude a disk.

**Two conclusions have different prices.** Reversible recording across the boundary forces the set of preparations to be a Euclidean ball in suitable coordinates. A disk is still in the running at this point. Add the residual clue and the rule for running a local operation beside a second memory. The only possible dimensions are now **one and three**.

These dimensions count independent coordinates of a single memory. The proof says nothing about the number of directions in physical space.

## A calculation you can see

On the recovered ball let $n$ point to the state that always says yes. Write $z$ for the state you prepare. A test has to respect random mixtures, so its probability is affine. A *sharp* test attains both zero and one. Its level sets are parallel planes, and the two extreme planes touch opposite poles of the ball. Its value is therefore

$$
p_n(z)=\frac{1+\langle n,z\rangle}{2}.
$$

Choose a surface point at 60 degrees to the axis. Its height is $\cos(60^\circ)=1/2$. Measured up from the bottom, that puts it three quarters of the way to the top. Turn the axis until the angle is 120 degrees and the probability falls to one quarter.

[Move the point](../index.html#diagram) · [Watch the axis turn](../Films/ball.mp4) · [Read the transcript](../Films/README.md) · [Check the formula in Lean](../distinctions-lean/Distinctions/Memory/RoundEffects.lean#L31)

The same calculation works on a disk. The restriction on dimension comes from the allowed motions of **two** memories.

## Which rules enter the result?

Here is a checklist for testing a proposed model. The [full definitions](../distinctions-lean/SYSTEMS_FOUNDATIONS.md#assumptions-to-inspect) specify the allowed operations.

- Preparations form compact convex normalized sets in finite-dimensional real spaces. The pair admits bilinear products, marginals and conditional tests. Products span the pair space, and the specified tests distinguish joint states.
- A binary test separates some pair perfectly. No permitted decoder separates three messages perfectly. The decoder class includes sequential experiments that read a pointer, restore it on one outcome, undo the gate and make another test.
- Every boundary state, **including any mixed one**, has a partner and an available reversible reader giving them distinct, certain pure pointer states on a pure blank. The retained branches satisfy the positivity and product rules. Countably many templates suffice for the blank, selected pointer and retaining operation. The gate and partner can vary freely within those rules.
- The allowed reversible gates form a closed group in forward and inverse coordinates. A wiring rule permits a particular circuit with a fresh memory even on correlated inputs.
- For the dimension conclusion, the spectator condition lets the finite local operations run on one member of a pair while leaving the other alone. The pair channels used for this form a closed monoid whose reversible elements are allowed gates. One available reader leaves distinct residuals on the two certain inputs.

## Where smooth motion comes from

A different reader may serve each boundary point. Asking how that choice changes as the point moves might be hopeless. Instead, freeze one successful experiment and vary the matrices in its formula.

At calibration, selecting the outcome and undoing the gate gives a rank-one filter $M$ of the form $Mv=e(v)x$, where $x$ is the selected input and $e(x)=1$. Write $u$ for normalization. The equation $u(Mv)v-Mv=0$ picks out the answer locally. At $v=x$ its derivative in the vector variable sends $h$ to $e(h)x+h-e(h)x=h$. That cancellation gives a locally unique [analytic branch](../distinctions-lean/Distinctions/Memory/BranchReader.lean#L22). Only the calibrated answers have to be physical.

For the global argument, a [two-pass formula](../distinctions-lean/Distinctions/Memory/BranchSelector.lean) gives the same value and derivative at calibration as this local branch. A circuit realizes that derivative. An analytic function stationary along all the resulting velocities can take at most countably many boundary values. From dimension two onward the boundary is connected, so it can have only one such value. Apply [this argument](../distinctions-lean/Distinctions/Memory/Coverage.lean#L97) to a quadratic form to get a common radius. Apply it to a function separating two putative orbits to rule out separate orbits. [Geometry](../distinctions-lean/Distinctions/Memory/Geometry.lean#L59) gives exact reachability in the closure and approximation by finite circuits.

## Why three?

For dimension at least two, move a boundary input a little, then read it with the original device. The residual clue makes this motion affect the purity of both outputs. Looking at how each output's velocity depends on its partner produces a nonzero linear assignment of infinitesimal rotations to directions, compatible with the symmetries of the ball.

Here is a short way to finish the disk case. Suppose one unit direction gave zero rotation. Symmetry carries that direction to every other unit direction, so every rotation in the assignment would vanish. That contradicts the construction. By linearity the assignment must be [one-to-one](../distinctions-lean/Distinctions/Dimension/Bracket.lean#L96).

A disk has two independent directions. But a rotation in a plane has only one free parameter, its signed speed. Every real two-by-two skew matrix has the form

$$
\begin{pmatrix}0&-a\\a&0\end{pmatrix}.
$$

There is no injective linear map from two dimensions into one. **That rules out the disk.**

The harder [commutator argument](../distinctions-lean/SYSTEMS_FOUNDATIONS.md#how-the-proof-selects-three) uses a plane of least rotation speed to find three orthogonal axes and excludes any additional directions. The one-dimensional case has no starting plane and survives separately.

[The dimension theorem](../distinctions-lean/Distinctions/Memory/Selection.lean#L41) is a necessity result. With at least two independent directions, [the representation theorem](../distinctions-lean/Distinctions/Memory/Selection.lean#L53) identifies the states and sharp probabilities with those of one complex qubit. A [two-qubit example](../distinctions-lean/Distinctions/Dimension/Example.lean) checks one device. Verifying every premise for a complete model in Lean remains open, as does deriving a general law for composing many memories.

[The full geometry argument](../distinctions-lean/MEMORY_GEOMETRY.md) · [The research papers](../Systems/README.md) · [The monograph](../Books/What_a_World_Must_Remember.md#why-a-memory-becomes-round)
