# 01 · What can a distinction do?

[Read the PDF](Distinctions_Manuscript_v4.pdf) · [Source text](Distinctions_Manuscript_v4.md) · [Calculation](audit/derive.py)

Imagine a sensor with a rewind button. Take two histories in which the last reading was zero. If the next command asks for the last reading, remembering one bit suffices. If the command moves the sensor back one position, the two histories may give different readings. Which histories is it safe to merge?

List a history’s answers to *every permitted continuation*. Equal rows give a summary that can be updated after a command. The reason fits in one line. Any future test of the updated histories was already a test of the original histories, prefixed by that command.

The [factorization test](../../Lean/Distinctions/Observers.lean#L26) checks a single answer. [Future stability](../../Lean/Distinctions/Observers.lean#L119) and [minimality](../../Lean/Distinctions/Observers.lean#L128) treat the entire row. The Lean files below also cover messages, coordinate restoration and order tests in §§1–6. The larger storage and utility tradeoffs are arguments in the manuscript.

For definitions, see the [terminology guide](TERMINOLOGY.md). Read the [experimental addendum](../02-Addendum/README.md) alongside §11.1. It separates the effects of extra search and retained rules.

[Observers](../../Lean/Distinctions/Observers.lean) · [Intervals](../../Lean/Distinctions/Intervals.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 1` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
