# The Price of a Perfect Return

[Read the twelve-page proof](fixed.pdf) · [TeX source](fixed.tex) · [Parent article, §6](../../Paper/main.pdf#page=14) · [Scan data](results.txt) · [Shuffle control](shuffled.txt)

What does it cost to keep checking the same piece of work as every mobile contact changes? The schedule matters. Here the reader checks a single parity at **every** half-cycle, spaced by $\pi/(6h)$, without learning the location of the charge.

Choose any fixed target confidence below one. First choose how long to allow for turnover in units of $N/\kappa$. Then choose a small positive work rate relative to vacancy motion. Both can stay fixed as the system grows. The same coherent job passes a number of checks proportional to $N$, together with final turnover, with at least the target probability for all sufficiently large even rings.

At any **one** choice of positive rates, the supremum of the joint probability over the final test date stays strictly below one in the size limit. This holds for the dressed uniform black wave and the central macroscopic sine packet of the note. The gap can depend on the rates. The argument does not specify its numerical value.

## A boundary you can test

For the centered sine wave on the middle half, its nearest edge is a quarter-ring from the vacancy. The free vacancy front moves at two table steps per unit of vacancy time. The probability of any failure tends to zero up to and including $\kappa T/N=1/8$. At any larger fixed scaled time its lower limit is positive.

![Failure probability drops with ring size through one eighth of the scaled time, but levels out in the numerical run at one quarter. Both axes use log spacing.](Threshold.png)

The proof uses two consequences of taking exactly the minimum time for a parity flip. Vanishing loss would force the wave to travel with the free table velocity on large scales. It would also prevent that wave from passing the missing contact. Once those predictions conflict, there has to be some loss. The threshold concerns the whole string of outcomes. A single check on an undisturbed run is a different experiment, treated in §11.

This is a proposed mathematical extension awaiting independent review. The [Lean companion](../../Literature/FixedRates.lean) checks finite port identities, the defect calculation and the integer coordinate change. The analytic estimates and numerical results here remain separate. Other test schedules and a different way of encoding the job on growing charts remain open.

## Reproduce the numbers

Run from the repository root. The scan needs Python 3, GCC with C++17 and OpenMP, and a writable temporary directory. The shuffled control uses NumPy and SciPy.

~~~sh
python3 -B Formation/Fixed/check.py
OPENBLAS_NUM_THREADS=1 python3 -B Formation/Fixed/shuffle.py
OMP_NUM_THREADS=4 python3 -B Formation/Fixed/check.py --full
~~~

The first command checks all stored rows through size 64. The full command also covers the uniform wave through 512 cells, the longer-clock examples, and the sine threshold through 1,024 cells. In a separate directory, run `tectonic -X compile fixed.tex` with the source and Threshold.png together to rebuild the paper.

### How the numerical check works

[scan.cpp](scan.cpp) is an independent implementation. Table amplitudes are written as $(-i)^k$ times real vectors, so evolution uses a real skew-symmetric generator $A$. This implementation uses sizes divisible by four to keep its gauge periodic. The norm bound is $\rho=2+3\lambda$ with $\lambda=h/\kappa$. For $B_j=(-i)^j T_j(i A/\rho)v$ the Chebyshev recurrence becomes

$$
B_0=v,\qquad B_1=Av/\rho,\qquad B_{j+1}=2AB_j/\rho+B_{j-1}.
$$

The coefficients are $J_0(\rho\tau)$ and $2J_j(\rho\tau)$ for $j>0$. The series tail bound in the code comes from taking absolute values in the Bessel series and then bounding the remaining factorial tail geometrically. It bounds truncation in exact arithmetic. Floating-point errors are checked separately against reference rows with tolerances. No projection is renormalized.

The finite table cut uses the exponential weight estimate in §10. The amplitude at either boundary through time $T$ is bounded by $\exp(-44)/(1+T)$ on the cut walk. Restoring the two missing boundary hops costs at most twice the time integral of this bound by Duhamel comparison, unless the full cycle is already used. The stored size-64 control also runs on the exact cycle. Values below numerical resolution, including displayed zeroes, have no significance.

[shuffle.py](shuffle.py) assigns a separate permutation to each table with PCG64 seeds 0 through 15, one seed per complete operator. This preserves the missing endpoints and destroys the one-bond edit rule between tables. It is a deliberately nonlocal control for the interpretation of the parity data.

See [the parent paper's checks](../../Paper/notes.md) for the original ordered and frozen comparisons.
