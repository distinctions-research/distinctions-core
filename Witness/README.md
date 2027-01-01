# The last witness bit

Imagine a machine that either leaves a qubit alone or flips it. A second bank of bits records the action. Which part of that bank do you need to undo the flip?

Read [The Last Witness Bit](../Papers/pdf/The_Last_Witness_Bit.pdf) for the seven-page argument, or start with [When the Return Does the Work](Recursion_LXVII_When_the_Return_Does_the_Work.pdf) for the underlying model. Open [the experiment](Recursion_LXVII.html) locally.

[The Lean companion](../Literature/Witness.lean) proves the algebraic step for exact rational complex matrices. Under the purity and orthogonality hypotheses it derives a half-rank support projector, computes every proper partial trace and characterizes the centered matrix. The paper supplies the steps involving von Neumann entropy and the recovery task.

## What losing one bit costs

An independent witness of $n$ qubits has preparation cost $C=n-S(\sigma)$ bits, where $S$ is the von Neumann entropy in bits. There is no accessible side information. A fixed reader must distinguish idle from **every** single-site $X_i$ flip perfectly.

Pick any proper subset of the witness and choose a site outside it. The idle state and the state flipped at that site are perfectly distinguishable. Their equal mixture gains one bit of entropy while leaving the chosen subset unchanged. At $C=1$ the mixture therefore has maximum entropy. Every proper subset was already maximally mixed.

In the paper’s recovery experiment a reader has the logical qubit and tries to recover its Bell pair with an inaccessible reference. At equal probabilities of idle and flip, the best Bell-state overlap is **1 with the entire witness and 1/2 with any proper subset**. A missing site changes what can be recovered without changing the physical evolution. The decoder is an additional resource.

The entropy and channel arguments are written proofs. The [later Lean development](../Renewal/WitnessBit.md) checks finite matrix identities and a decoder bound under explicit algebraic hypotheses. The [source](witness.tex) includes the approximate bound and the [finite checks](check.py) test examples. The autonomous coupling flips both banks on a white-site arrival. The resulting record cannot diagnose an independent fault in the actuator.

## Two preparations in the longer paper

The all-location construction on pp. 14–16 correlates the registers with the injected excitation. The product preparation on p. 22 puts source registers in the $+1$ eigenspace of $X$. Only writable records outside the source enter the latter parity test. The [later estimate](../Renewal/Lean_to_Common_World_XXVIII.md) uses this second preparation.

## Run the checks

From the repository root, use a Python environment with NumPy and SciPy. Keep assertions enabled.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B Witness/check.py
python3 -B Witness/renewal.py
python3 -B Witness/controls.py
python3 -B Witness/echo_use.py
~~~

The first script tests 69,904 sign configurations, 480 proper subsets and 168 approximate bounds. It also computes balanced crossings for three ring sizes. Compare the [sample output](results.txt) to the displayed precision. The other scripts test the registered evolution, leakage estimates and the [separate switching argument](echo_use.md). They can take longer.

These are selected components of the research archives. The [Renewal guide](../Renewal/README.md) identifies the formal statements included here. Numerical checks cannot prove the limiting estimates.

## References from the note

The source links to [Knill, Laflamme and Viola](https://arxiv.org/abs/quant-ph/9908066) on noiseless subsystems, [Blume-Kohout and colleagues](https://doi.org/10.1103/PhysRevLett.100.030501) on preserved information, and [Gregoratti and Werner](https://arxiv.org/abs/quant-ph/0209025) on recovery with classical side information. The typeset release omits the draft footer. The TeX source preserves the original note.
