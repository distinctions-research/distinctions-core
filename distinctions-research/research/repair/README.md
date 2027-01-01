# Replay the repair experiments

From the repository root, use Python 3.12 with NumPy 2.3.5. The [shared environment](../../Guide/Verification.md#repeat-the-experiments) includes it.

~~~sh
python3 -B research/repair/check.py
~~~

The four checks print their results and stop on any failed assertion. The comparison against the saved CSV runs read-only. The scripts use small finite examples or floating point arithmetic. Follow the [three arguments](../../Guide/FirstFault.md) for exact statements and links into Lean.

| Script | What to look for |
|---|---|
| [verify_learning.py](verify_learning.py) | The corrected integer square root and tests on both sides of a dyadic transition. The old growth and bit-count tests alone let the bug through. |
| [probe_cost.py](probe_cost.py) | Compare 5,402 single-switch cases with direct recursion, then reproduce [the table](probe_cost.csv) through 65,536 departures. |
| [late_bit.py](late_bit.py) | Check 6,561 budget pairs and 1,970 combinations of calendar and launch through 13 visits. These test a particular strategy. The Lean proof also quantifies over competing deterministic strategies. |
| [coherent.py](coherent.py) | Check the product count, 401 horizons, 1,545 pairs of complex programs and 216 examples of reading the phase program. These examples include a construction beyond the formal lower bound. |

## Reading a row

The first possible switch is at departure two. The starting probe costs half an expected error. For each switch date add the ordinary errors to half the expected probe count. The table reports the **largest of those expectations**, with the earliest maximizing date in the event of a tie. The last column averages uniformly over dates. Neither statistic lets the date depend on the random probe draws.

For a direct check at 65,536 departures, the corrected row gives 79.49609375 ordinary errors and 886.515625 probes at its worst date, departure 16,447. Adding half the latter to the former gives 522.75390625. The old schedule reaches its own maximum at 32,769.

## Correction record

The schedule in *When Repair Has to Learn* takes the square root before rounding. The older verifier omitted that step. The original and corrected versions produced identical output for the six historical checks. The extra assertions in this copy test the actual lengths. The old rule remains in the comparison script under `legacy`.

For *What a Repair Teaches Its Neighbor*, the diagonal at 11 needs three original reset products in the matrix-unit reconstruction. The [corrected count](../../Guide/FirstFault.md#a-correction-to-the-product-count) fits the original error allowance. The fixed calendar calculation treats isolated common misses. Optimizing the calendar itself is a different experiment.
