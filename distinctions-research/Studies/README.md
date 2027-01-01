# Learning studies

Three commands make the ingredients, one assembles the product and one ships it. A learner with a five-move deadline knows how each button works. It still fails twelve orders in a row.

In [The third command](other/The_Third_Command.pdf), two copies start from the same checkpoint. On move three the first copy makes the wrong ingredient. Give the second copy just that one move back and it finishes the job on its own. Episodes 5 and 6 of [How the Question Changed](../Books/How_the_Question_Changed.md#who-chooses-the-questions) trace the path from Triad’s first three jobs to the workshop.

The reports below describe particular runs in simulated worlds. **Triad** is a family of learners that can invent and reuse small programs. Some studies give many learners access to a common adviser, called the inventor, which ranks possible changes. To see how much the choice of comparison matters, put the next two results side by side.

## What survives a reset?

**Old rules against a fresh learner.** In [What survives when Triad forgets its weights?](sources/Triad_Learning_and_Credit.pdf), the old learner keeps its rules but loses its output weights. On two returning tasks it scores 79.34% after eight updates. A fresh learner scores 60.25%. By update 32 the early advantage has disappeared.

**A growing adviser against a linear one.** In [Growing and linear finished level](sources/Triad_Winner_Credit.pdf), the two advisers pick different edits. Over 640 paired histories the difference in success is 0.003 percentage points, with a 95% interval from −0.128 to +0.134. The first experiment asks whether the rules help a learner recover. The second asks whether a more complicated way of selecting rules earns its cost.

[When does search pay off?](../Series/02-Addendum/README.md) separates additional search during training from the effect of copying the rules themselves.

## Experiments with individual learners

| Report | Intervention or observation |
|---|---|
| [Inventing attributes](other/Inventing_Attributes.pdf) | Reconstruct a network from six buttons and a single light. |
| [What Triad learned to ask](other/Overnight_Triad.pdf) | Compare six ways of asking whether a step can contribute to a sale. |
| [What the last rule forgot](other/Recovering_Abstractions.pdf) | Remove an inactive definition at the same stage of 48 learning histories and follow each continuation. |
| [A memory for rules invented later](other/Scaling_Triad.pdf) | Initialize a newly invented detector from earlier observations. |
| [When Triad stops](other/When_Triad_Stops.pdf) | Clear one bit at the planner’s lookup and count how often it spends another turn searching. |
| [Thinking about thinking](other/Thinking_About_Thinking.pdf) | Reassign a repair in the one window where two copies disagree about using it. |

## Advice across learners

| Comparison | Evidence |
|---|---|
| More teaching experience | [Did the inventor learn to teach?](sources/Triad_Inventor_Agency.pdf) compares adviser checkpoints on fresh learners. |
| Online updates or a pooled fit | [Learning to invent distinctions](sources/Triad_Shared_Transfer.pdf) reports results on four unseen tasks. |
| Prediction error or action quality | [Better proposals, similar performance](sources/Triad_Inventor_Rerun.pdf) follows promising edits through to the actual choices. |
| Immediate or delayed scores | [Three readouts](sources/Triad_Three_Heads.pdf) reports two inconclusive tests at eight updates. |

## Playing against a changing rival

[Tidehold](sources/Tidehold.pdf) compares the shared inventor with local search over several credit horizons. In [the league](sources/Triad_League.pdf) a strategy that beats a named opponent becomes vulnerable to another set of players. [Counterplay](sources/Triad_Counterplay.pdf) then hides a change of opponent and measures how quickly the learner switches strategy.

[Collection guide](../Guide/README.md)
