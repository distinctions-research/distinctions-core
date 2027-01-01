# What changed after the first reading?

A reader could remember the lamp at the beginning of the book and the unanswered gravity question at the end, yet miss a theorem in the middle. How much freedom does a two-message memory have in the shape of its state space? Under the stated rules for composing memories and reading them reversibly, the shape has to be a ball.

The [new opening](../README.md) puts that conclusion beside the assumptions and the proof. The monograph opens with three consequences, and the [impact map](../maps/IMPACT.md) explains which design decisions each result changes.

Three independent AI readers reviewed the original 73-page monograph and 26-page journey for mathematical reasoning, physics and accessibility. They received only the books, with no briefing on the project or its intended results. This was an internal editorial review. External expert review, independent replication of the experiments and an assessment of priority in the literature remain open.

## Corrections that affect an argument

| Where to look in the revised text | Why the original wording was insufficient | Resolution |
|---|---|---|
| Monograph 4, information from a sign | With reserve one and an initial correction fixed to plus, surviving once identifies the first polarity. The second sensor report alone then predicts the good port with probability three quarters. | Use an independent fair initial correction and average over it for the information comparison. Global sign reversal preserves the reserve path. The lifetime comparison is unchanged. |
| Monograph 6–7, reversible reader | Choosing the gate after seeing the unknown input could give the device the answer in advance. A fresh spectator and a closed family of lifts are different requirements. | Fix the device on a calibration pair before the unknown trial. Spell out the added closure requirement. Include the two-qubit model sketch and the surviving classical interval. |
| Monograph 8, grouped parties | Positivity on three separate effects does not imply positivity on a joint entangled effect across two wires. | Exhibit a negative joint test. Prove the separate grouped-table realizations by purifying the common marginal. They need not coexist. |
| Monograph 9–10, propagation | Matching each local marginal need not match a correlated environment. A derivative can peak at a cusp. | Require equality on the entire complement of the sender and the needed second derivative at the band crossing. |
| Monograph 11, repair | Two independent samples of a process need not realize the same path. A thermodynamic rate needs units. | Give the labelled jump rates, stationary weights and derivatives. State equality of unloaded probability laws. Distinguish probability flux, entropy per time and dissipated power. |
| Monograph 12–13, clocks | Two finite advances can disagree at cubic order in flat space. Protecting one bit cannot replace a separating family of fields. | Calculate the finite-step discrepancy, specify the infinitesimal test and show how the positive rest calibration fixes units. Compare [the correction in §34](Recoil/What_the_Clock_Gives_Back.pdf). |
| Monograph 13 and Journey 13, curvature | Instantaneous rest does not identify spacetime scalar curvature with intrinsic spatial curvature. The signed generator coefficient was ambiguous. | Use an ultrastatic comparison. Distinguish $c_R=-\alpha$ from the coefficient in the action. The shear factor depends on convention. An independently calibrated absolute slope gives a stronger test. |

## The record of discovery

After a command goes missing, how many states must a reversible machine keep? The journey now works through the count. It defines the timing and transplant controls and spells out how the games are scored.

Two distinctions matter later in the story. A reader can detect a shuffle without finding the new addresses. A broadcast to 201 readers poses a different problem from a sparse broadcast. The revised journey treats each question separately and explains the Bell score before using it in the memory argument. Episode 14 follows the loss of a perfect bit, the stronger bounded-error construction and the cost of building a physical test.

## A correction found while extending the book

The chapters added after the review exposed a second kind of problem. In a two-level receiver, a normalized input appeared to return with probability two. The update used an adjoint while the receiver blocks still had column normalization. [The corrected equations](RETURNS.md) and [the Lean counterexample](../distinctions-lean/Distinctions/Observer/Receiver.lean) keep that failure testable. The formal scope ends before the mixing limit and the finite-survival estimate.

[Small regression examples](check_review.py) · [Reading guide](README.md) · [Formal checks](../Guide/Formalization.md)
