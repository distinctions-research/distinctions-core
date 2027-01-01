# Can work continue while the surface forms?

Open [While the Surface Forms](../Papers/pdf/Recursion_LXVIII_While_the_Surface_Forms.pdf), pp. 1–5 and 29–30, or try the [local experiment](Recursion_LXVIII.html) after downloading the folder.

## What the count means

A pair of neighboring comparisons changes together and returns to its previous values. On a disordered half-filled ring of even size $N$, at least $N/100$ disjoint pairs do this in **each scheduled two-interval test**, with joint probability tending to one. Different pairs can succeed at different dates. The pair counts do not measure independent jobs or the lifetime of one particular memory.

For this result the vacancy is initially at the reference position. The rate ratio is $h/\kappa=N^{-24/25}$, the duration is $\kappa T=N^{26/25}$ and external inspections take place every $\pi/6$ units of work time. The observer inspects occupations and permanent records, leaving the assignment table and mobile registers unread during formation. The dynamics use the same interaction between inspections. A different preparation at the same particle count can suppress formation.

The [proof during formation](During.md) uses the [dense gas estimate](Dense.md). The [later test](Count.md) uses a different interval and gives a different threshold. See [service and transport](Service.md), [what two snapshots can reveal](Blind.md), [a preparation that blocks formation](barrier.md), [short-time checks](hot.md) and extensions of the [commutator](commutator.md) and [time window](window.md) estimates.

## The single-excitation experiment

Page 24 studies a prepared coherent excitation with a smooth envelope. Read [the comparison](Sweep.md), [the two periods](dual.md) and [the repeated parity test](audit.md). The [uniform-source identity](../Renewal/UniformService.lean) uses a different preparation. It computes the squared error of the constant-amplitude approximation at any table. It does not establish a sustained return at fixed positive rates.

For the [fixed-rate analysis](Fixed/README.md), keep one dressed excitation and check only its receipt at every extremum. The threshold depends on the distance between the initial packet and the missing contact.

## Reproduce the finite checks

Use Python with assertions enabled, NumPy and SciPy. From the repository root run

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for test in force hot extras barrier count during
do
  python3 -B "Formation/$test.py"
done
~~~

The final script checks 2,442 tables and 19,371 eligible triples. It also compares three successive inspections in two small coherent examples. [Reference output](results.txt) includes script headings. Floating-point values can vary by platform. These tests cover selected finite cases. The limiting statements are written arguments.

## How far can an unfavorable start hold the system back?

The [contact supplement](Selection/README.md) sharpens the obstruction for the high-energy preparation. If any mobile bond duplicates a permanent bond, two steps from any site reach at most five sites of the starting color, including the starting site. A honeycomb needs seven. For the specified high-energy start the probability that **any** such radius-two neighborhood exists is exponentially small at each chosen observation time. The [energy estimate](barrier.md) is a written argument. [SelectedContacts](Selection/SelectedContacts.lean) proves the finite geometric implication.

Run the following from the repository root for the stored data, matrix controls and the full numerical series. The full run requires a C++17 compiler and the scientific Python environment in the [verification guide](../VERIFICATION.md).

~~~sh
python3 -B Formation/check_lxviii.py --catalog
python3 -B Formation/Selection/check.py --matrix
python3 -B Formation/check_lxviii.py --full
~~~

For more detail see the [numerical notes](numeric/Numerical.md). The full run recomputes 268 rows. The optional browser test uses Playwright and Chromium.
