# 04 · Who needs to see which inputs?

[Read the PDF](Distinctions_Shared_Computation.pdf) · [Source text](Distinctions_Shared_Computation.md) · [Interactive lab](Distinctions_Atlas.html)

Suppose two people each hold one bit and want the other’s bit. A sender can broadcast a single bit, the XOR of the two values. Each person XORs it with their own bit. This little saving disappears if the sender must pay for a separate copy of the message to each person.

Now give each of 255 readers one output to compute and assign each input wire to at most one reader. In the paper’s opening example, both machines cost 254 bits under private billing. One has a nine-bit public solution. The other needs at least 120 public bits, even with nonlinear decoding.

To test a proposed message, [group all inputs that produce it](../../Certified/Extensions/Communication.lean#L26). For any reader, two inputs with the same private view in that group must demand the same answer. This is also sufficient.

The formal material in §§1 and 7 covers disjoint supports, compatibility and covers by such groups. The paper develops the resampling and Fourier estimates, assignment optima and entropy tradeoffs. [Paper 05](../05-Local/README.md) gives a smaller pair of machines with both prices known exactly.

[Intervals](../../Lean/Distinctions/Intervals.lean) · [Communication](../../Certified/Extensions/Communication.lean)

## Reproduce the calculations

Run `python3 -B tools/check_series.py --labs 4` from the repository root. [Requirements](../../Guide/Verification.md)

[All papers](../README.md) · [How the results fit together](../../maps/FOUNDATIONS.md)
