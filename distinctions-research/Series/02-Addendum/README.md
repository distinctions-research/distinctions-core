# 02 · When does search pay off?

[Read the PDF](Distinctions_v4_Addendum.pdf) · [Source text](Distinctions_v4_Addendum.md) · [Calculation](check.py)

Widen a learner’s search while it learns an easier rule, then turn off the extra search before the target task. What happens if the learner waits until the target to start looking harder?

In the experiment with lesson $Y$ alone, the earlier search gave **94.50%** accuracy on the target. The same added allowance per step during the target gave **58.46%**. Transferring the earlier learner’s saved rules reproduced all but one of its 15,360 target decisions.

The budget matters. The experiment capped the extra search at 1,000 templates per eligible step. A learner that waited until the target tried more than three times as many extra templates in total. Raising its cap to 30,000 brought accuracy to 94.00%. Sections 1–4 report runs on the original training streams.

Sections 5–6 return to abstraction. Suppose that for some $m\geq1$, every destination has at most $m$ minimal detailed representatives. A failed abstraction has a witness involving at most $m+1$ destinations, and this many can be necessary. Follow [the order criterion](../../Lean/Distinctions/Observers.lean#L362), [the upper bound](../../Lean/Distinctions/Observers.lean#L480) and [the sharp example](../../Lean/Distinctions/Observers.lean#L599). Lean checks both directions of the criterion.

[Observers](../../Lean/Distinctions/Observers.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 2` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
