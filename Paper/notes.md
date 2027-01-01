# Running the paper checks

Run these commands from the release root. The expected transcript is in [reference.txt](reference.txt).

```console
python3 replay.py
python3 replay.py --verbose
```

Both commands compute all examples and compare the twelve output lines to the reference. A mismatch or failed numerical check exits nonzero. The optional values go to standard error so the output on standard out stays byte-for-byte reproducible. There are no downloads or writes. A run here took a few seconds and under 100 MiB with NumPy 2.3.5 and SciPy 1.17.0.

## Reading the results

The cases below exercise the claims at finite size. The limits and general arguments in the paper require separate proofs.

- T4 encodes a coherent common flip into a pair of displays. It checks the two local branch maps and compares the surviving receipt pair with and without a hidden tag.
- T2 performs the individual slot transfers for sizes 3 through 24. It checks the cycle averages at sizes 3 through 12 and the certified affine port chart for both windings on 311 cells.
- T3 cross-checks the Fourier kernel on a six-by-six sheet, differentiates the two band zeros, tests the covariance degeneracy, and pinches a 16-dimensional Fock matrix to check the block formula. In the 512-by-512 test the cutoff means **at least 128 external honeycomb hops**. It does not use the internally rebuilt distance. The other receiver experiment uses a two-layer ideal linear patch. A finite tridiagonal chain independently checks each Bessel profile at the midpoint and return.
- T1 checks finite matrix effects with reversal by complex conjugation in dimensions 1 through 10. It enumerates all six report classes, both quarter-turns on 1,296 states and the obstruction to reducing the turns to 648 visible words.
- T5 uses the stated single-charge scaling at $n=2$, $N=16$, $\kappa=1$, $h=1/32$. The dimension is $240\times32=7680$ for one fixed old word in dressed coordinates. All table and charge positions enter. The script builds every incident record star and verifies the changes on each vacancy transfer. It propagates an undisturbed column alongside the unnormalised all-correct branch, projecting the latter at each of four half cycles. A final check counts tables where all fifteen mobile claimants have changed partners. A separate branch also performs a binary test of all recipients changing and a radius-two chart around the actual deviation at each of the last three audits. The small system does not test an asymptotic chart radius.

## Values for editors

| Quantity | Computed value |
|---|---:|
| Joint exterior success | 0.90990646313 |
| Upper bound on singleton success | 0.50118867933 |
| Midpoint upper bound for independent mode readings | 0.51031251160 |
| Partner success at the uninterrupted return | 0.99962025331 |
| Return time | 159.58308933 |
| T5 final vector error without inspections | 0.2198571226 |
| T5 four jointly passed inspections | 0.9850142548 |
| Four passed and every mobile recipient changed | 0.9181884328 |
| All four plus the three late radius-two and recipient checks | 0.2183705888 |
| Four passed with permanent links alone | 0.3164062500 |
| Four passed with mobile links frozen at the initial table | 0.9779653170 |

The published receiver bounds round upward. The two percentages for the calibrated return apply to alternative experiments at different times. No corrections to the quoted values are needed.


## Separate shuffled and fixed-rate runs

The shuffled row in §7 is the mean of [16 fixed draws](../Formation/Fixed/shuffled.txt). The twelve original verdicts above are unchanged. Use `python3 -B Formation/Fixed/shuffle.py` at the repository root for the additional row. See [the fixed-rate proof and replay instructions](../Formation/Fixed/README.md) for §8's closing observation.
