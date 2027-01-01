# From a Dark Pulse to Gravity

[Read the paper](../../Systems/From_a_Dark_Pulse_to_Gravity.pdf) · [TeX](paper.tex) · [Run the experiments](../README.md)

A flight with four legs produces two transverse shear readings. Rotate the flight into three settings. At each frequency the readings form two rows of three numbers. A combination of the three settings can erase both readings. Has the pulse stopped doing work?

The extra measurement needed here is the **total work** of the pulse. A channel omitted from the shear readings can still absorb energy.

## One patch on each shell

Momentum closure makes the cubic stress divergence free. The signed minors of the two shear rows supply combination weights. On the test axis, both the trace and a diagnostic that vanishes for a pure massive scalar remain nonzero on an open patch of each shell. The following Lean files separate three steps.

1. [Basis independence](../../distinctions-lean/Distinctions/Radiation/Basis.lean) treats the entire transverse quadratic form, including a degenerate screen.
2. [Shell witnesses](../../distinctions-lean/Distinctions/Radiation/Shell.lean) use a single flight duration. Finding one patch per mass suffices.
3. [Spectral exclusion](../../distinctions-lean/Distinctions/Radiation/Silence.lean) assumes full-support orbit measures and nonnegative measurable fees with specified zero conditions. Exact absence of total work then eliminates the tested scalar and massive spin-two weight.

Recovering a coefficient at **every** frequency asks more of the apparatus. The [fixed-square lower bound](../../distinctions-lean/Distinctions/Flight/Minimum.lean) shows that any three positive sizes share a blind frequency on the light cone.

## From a null measurement to a field law

Sections 4–14 propose a spectral classification and a causal comparison for separated sources. Sections 15–21 introduce repeatable curvature changes and regularity of a local response law. Sections 22–33 add a signed material model and metric assumptions. The argument still needs physically realizable filters, evidence for a complete null measurement, equal helicity weights and a nonlinear closure.

[Flight events](traffic.py), [frame calculations](frames.py) and [finite-force bounds](finite_force.py) provide finite checks. [What a Record Weighs](../record-weight/README.md) examines the additional step of treating a working archive as a source.
