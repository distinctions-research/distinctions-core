# Two books, two ways to begin

In the workshop, button four makes an ingredient. It takes three helpings to fill an order. The learner presses four twice and wanders off to do something else. No alarm sounds. Every command was legal.

On the replay, someone supplies the third four. The learner finishes the order unaided. How much of the job did it know all along?

## Follow the investigation

[How the Question Changed](How_the_Question_Changed.md) · [PDF, 33 pages](How_the_Question_Changed.pdf) · [The paired runs](../Studies/other/The_Third_Command.pdf)

The journey opens with that replay. Nine episodes follow the objections that changed the experiments. Dates come from papers, reports and corrections. Where investigations ran in parallel, the order follows the argument.

## Follow the mathematics

[What a World Must Remember](What_a_World_Must_Remember.md) · [PDF, 93 pages](What_a_World_Must_Remember.pdf) · [Try the opening puzzle](../Guide/Lamp.md)

The monograph begins with a room you can no longer see. A friend has described it accurately. Can you predict what will happen when you press a button? By Chapter 11 two machines have the same probability law for an entire recorded history, yet they react differently when you load them. The fifteen chapters trace which extra assumptions each experiment needs. End notes lead to the papers and formal proofs.

## After Chapter 15

[The clock nobody asked for](CLOCKS.md) opens with a machine doing the same job for 24 days. The proof shows why serving every possible stopping age can force an internal clock. [Change the stopping rule](Clock.html) in a local checkout to see how a finite number of phases changes the price of a mistake.

[What the next reader can demand](SUCCESSORS.md) gives the failed branches of a four-wire switch a second job. It asks how an obligation to a later reader changes the operation a present reader can perform. The exact result leaves a practical question open. How much can a small error buy?

[What a reliable handoff costs](REPAIR.md) derives a long wait from that error budget. Two different sets of tests lead to the same scaling. [What changes when one connection is reversed?](CONNECTIONS.md) follows the unused routes into a different experiment that forces equal thirds. It ends with a comparison of two and three frequency probes.

## Read across the two books

| Question | Journey | Monograph | Evidence to examine |
|---|---|---|---|
| Could the apparent learning advantage disappear if we waited? | 1 | 4 | [Learning studies](../Studies/README.md) |
| Which future action breaks a correct summary? | 2 | 1 | [Finite foundations](../maps/FOUNDATIONS.md) |
| What did the learner carry into the next task? | Prologue, 3–4 | 3–5 | [Experiments and controls](../Series/02-Addendum/README.md) |
| What can the last shared bit cost? Where does rank fail? | 5 | 2–3 | [Problem ledger](../maps/PROBLEMS.md) and [expected probe counts](../distinctions-lean/Distinctions/Fifty/Expected.lean) |
| How do reversible records constrain memory? | 6 | 5–8 | [Geometry](../distinctions-lean/MEMORY_GEOMETRY.md), [dimension](../distinctions-lean/Distinctions/Memory/Selection.lean) and [hidden order](../distinctions-lean/Distinctions/Blind/Selection.lean) |
| What could a detector miss? | 7 | 9–10 | [Access and measurement](../maps/MEASUREMENT.md) and [signal speed](../Interaction/README.md) |
| Can the cost of a measurement determine dynamics? | 8 | 11–13 | [The Cost of Measuring Geometry](Gravity/README.md) and [offline experiment](Gravity/Gravity_Cost_Lab.html) |

The comparison in Chapters 11–13 contains two different tests. One asks how the price of a record changes the coefficient of curvature. The other measures the inertia of a volume-preserving shear. In Chapter 13 the static generator coefficient is $c_R=-\alpha$. The shear inertia is $4\alpha$ in the chosen coordinates. The test of the receipt mechanism is the absolute slope $\alpha'=\rho\ell^2/11025$ with a shared conservative generator under the stated calibration. Establishing that connection in one autonomous physical system remains open.

## The revised ending

| Question | Pages in the monograph | Read the companion |
|---|---|---|
| Can an observer infer its instrument from a reflected signal? | Chapter 10, 57–62 | [How an Observer Builds a Standard](Standard/README.md) |
| What if two clock orders end at different times even in flat space? | Chapters 12–13, 69–81 | [What the Clock Gives Back](Recoil/README.md) |
| What does an internally timed test cost? | Chapter 14, 82–86 | [The Cost of Returning Ready](Ready/README.md) |
| Why can losing one site forbid one perfect bit but allow fifty reliable ones? | Chapter 14, 82–86 | [What One Bit Forces](Contact/README.md) |
| Can the system choose its own test and its own reference? | Chapter 15, 87–93 | [Return proofs and assumptions](RETURNS.md) |

[Journey, Episode 9](How_the_Question_Changed.pdf) follows the corrections and the change of question on pp. 31–33. The [review record](REVIEW.md) identifies the counterexamples and revisions. The [impact map](../maps/IMPACT.md) links the result to the decision it changes.

## How to check the argument

The [Lean index](../maps/lean/README.md) locates formal statements by name and module. Read the hypotheses with the statement. A chapter can combine a checked theorem, a manuscript argument and a proposed experiment.

From the repository root, run these small examples with Python 3.11 or later and assertions enabled.

```sh
python3 -B Books/check_examples.py
python3 -B Books/check_later.py
```

The first program covers examples from Chapters 1–9. The second checks selected identities from Chapters 10–13, including the effect of revealing just the parity of the hidden orders. Both use the standard library. With NumPy installed, run `python3 -B Books/check_review.py` for the new examples, including the incorrect receiver update and the corrected complex matrix test. They check finite examples and arithmetic. For the longer calculations, install NumPy, SciPy and SymPy, then run `python3 -B Books/Gravity/reproduce.py`. Node.js enables additional checks of the interactive lab.

## Make the reading copies

Install Pandoc, PyMuPDF and XeLaTeX with the packages in [design.tex](design.tex). The typefaces are Liberation Serif, Liberation Mono, Lato and Noto Serif Display. The build reads the two Markdown files and replaces figure markers with the corresponding TikZ drawings.

```sh
python3 -B Books/compose.py ../reading-copies
```

## A note on the writing

John Milnor begins *Morse Theory* with a torus and a height function. A reader can see a level change before learning the machinery that explains it. Here the lamp plays that role, and a concrete pair of alternatives reappears whenever the mathematics changes. John Watrous gives readers exercises and bibliographic remarks at the ends of chapters in *The Theory of Quantum Information*. Here a reader can try a small calculation in the text and use the closing notes to check its reach. The separate history keeps the failed predictions and changes of mind visible.

[Collection overview](../README.md) · [Reading guide](../Guide/README.md) · [Methods](../maps/METHODS.md)
