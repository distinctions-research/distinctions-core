# 03 · Minimal change and independence

[Read the PDF](Distinctions_Boolean_Intervals.pdf) · [Source text](Distinctions_Boolean_Intervals.md) · [Calculation](blocks.py)

The first light on a display copies switch $u$. The second shows $u\oplus w$, the XOR of two switches. It lights up when exactly one switch is on. Start with both switches off. Make the second display bit light up with the fewest possible switch changes.

| Switch you flip | Display afterwards |
|---|---|
| $w$ | 01 |
| $u$ | 11 |

Both edits are minimal. Someone editing the display directly would keep only 01. The display bits nevertheless look independent under fair random inputs. Try fixing $w=0$ and flipping $u$. The two display bits now agree every time.

For an onto map between full Boolean cubes, the [Lean equivalence](../../Lean/Distinctions/Intervals.lean#L1004) tests pairwise independence after **every** choice of fixed coordinates, with the rest uniform. This is equivalent to preserving all minimal edits. The common structural condition is that each input affects at most one output.

The formal proofs for §§1–3.1 include two-destination tests, interval images, disjoint dependence, a sufficient test using literals and product factorization. For necessity of the literal tests, probabilistic stability, dimension bounds and simultaneous sharpness across starts, consult the paper.

[Intervals](../../Lean/Distinctions/Intervals.lean) · [Observers](../../Lean/Distinctions/Observers.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 3` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
