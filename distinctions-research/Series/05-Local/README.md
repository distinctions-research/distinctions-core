# 05 · Local evidence and global computation

[Read the PDF](Distinctions_Local_to_Global.pdf) · [Source text](Distinctions_Local_to_Global.md) · [Interactive lab](Distinctions_Lab.html)

A technician offers to test any two of 202 lights on each of two machines. You can try all settings of 502 switches. The technician may relabel the switches **for each new pair of lights**. Under this rule the machines agree on every test.

Once the switches have owners, each light’s reader must compute the right value with help from one common message. The cheapest message has length one on the first machine and 101 on the second. With one bit and uniform inputs the best probability that every light is right on the second machine is $2^{-100}$.

Look for the set of 101 switches in the construction. Varying these inputs produces more distinguishable demands than the private observations can resolve. The sender must make up the difference.

The Lean files check the fan-out and finite displacement steps of §§2.1 and 4, given the requisite injections and balls. The extremal examples, sharp rates, stability and geometry are paper arguments. [The next study](../06-Thresholds/README.md) raises the number of lights inspected at once.

[Communication](../../Certified/Extensions/Communication.lean) · [Thresholds](../../Lean/Distinctions/Thresholds.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 5` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
