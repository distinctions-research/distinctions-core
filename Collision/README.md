# Two collisions, one bit

**[Run the ring](Two_Collisions.html)** · [Read the argument](Lean_to_Common_World_XIX.md) · [Check the Lean file](CollisionEcho.lean)

An ordinary three-site input produces two coherent histories that fill any ring of at least three sites. Missing one site hides which bit launched them. The second activation of the gate restores the input at a single site. Keep one external copy of an intermediate color and the answer becomes random. The two collisions use exactly the same local gate. On an even ring there is also an unmarked crossing where the gate stays inactive.

The full command is `python3 -B check.py` with Lean 4.19.0 and Python 3.11 or newer. Allow time for a fresh build and kernel replay. Use `python3 -B check.py --examples` for the finite experiments alone. The historical notes give the proof counts at each stage. The complete packet has 133 named proofs in twelve modules.

## What can a conserved charge cost?

**Open [Where the cost lives](Where_the_Cost_Lives.html).** Press **At contact**, then **Next**. Lower the spectator overlap to zero. The same spreading answer now carries no information about the input sign. Below the path experiment, vary the length of an isolated interval. Its conserved bond count stays at two.

[The second note](Lean_to_Common_World_XVIII.md) explains the two readers, the hidden location marker, the classification of on-site charges and the exact plateau for a finite-range insertion cost. The work below gives the first experiment and the bounds needed to understand it.

## The one tick when the center can tell

**Research note • 31 December 2026 • Matthew Houston and the Distinctions branches**

For Common World, Recursion, System Theory, Gravity and Formation. Matt asked whether a collision could compress the means of keeping an answer recoverable, possibly through an intermediate regime. There is a precise version worth pursuing. Here is a prediction one can try to break.

**Two reversible laws have identical trajectories on every input measured in the bit basis. Prepare a coherent pair of histories instead. A single site can then tell which law ran, perfectly, at just one instant.** The distinction is carried away again. The result concerns access to a phase in a finite circuit. It leaves the origin of matter open.

## What moves

Each site has three bits. One stays in place. The other two travel east and west. During a tick, each occupied traveling track toggles the stationary bit at its site. The travelers then move one site. To reverse a tick, move the travelers back and repeat the toggles. Both directions have radius one.

Take two branches labeled by $b=0,1$. Fill the stationary track from $-d$ through $d$ with $b$, and put $b$ on an eastbound track at $-d$ and a westbound track at $d$. All other bits start at zero. Assume $d>0$. These correlations are prepared. No external controller changes the rule.

At tick $t$ the branches differ somewhere at each site of the interval

$$
[-|d-t|,\;|d-t|]
$$

and nowhere else. One tick before contact, three sites can each read the branch. At contact, all differences sit on the three tracks of a single site. One tick later, three sites can each read it again. The number of observers who could independently read the same label falls and rises. The number of independent input bits remains one.

In the coherent experiment, the input is the normalized sum of the two strings. One law simply permutes the strings. The other also multiplies the amplitude by $-1$ whenever both moving tracks occupy the same site **after** a step. This is a local controlled-Z. On these histories there is at most one such site and one such tick. At contact the center carries $(|000\rangle+|111\rangle)/\sqrt 2$ under the first law and $(|000\rangle-|111\rangle)/\sqrt 2$ under the second. A parity measurement in the X basis distinguishes them. The branch probabilities never change.

A detector that covers the sites $-r$ through $r$ and can make joint measurements has two different windows.

| Question on a fresh run sampled at tick $t$ | Exactly when the answer is locally accessible |
|---|---|
| Was the initial relative sign plus or minus, under the plain law? | $|t-d|\le r$ |
| Which law ran on the same coherent plus input? | $d\le t\le d+r$ |

A missing site still carries an orthogonal record. Tracing out even one such record removes the two cross terms. If all differing sites are present, the two local superpositions are orthogonal. For $d=4$ and $r=1$ the first window is ticks 3 through 5. The second is ticks 4 and 5.

**Control experiments.** Replace the superposition by an equal incoherent mixture. The two laws then agree on every density matrix produced in this comparison. Alternatively, let one untouched spectator copy the branch before the run. Any detector that omits it loses the sign, including at contact. These controls separate a loss of redundant records from a recovery of coherent interference. Never inspect the branch on the same run used for the sign test.

## A price in sites and layers

There is also a bound for a different geometry. Start with $N>0$ consecutive sites, each individually able to read the branch. In every layer, apply arbitrary reversible gates to disjoint neighboring pairs. Assume that a test on a region can be transported through one layer to the region together with its partners. After $t>0$ layers at least

$$
\left\lceil\frac{N}{2t}\right\rceil
$$

**disjoint reading regions** remain. A sign detector incompatible with an exterior branch record must touch them all. Even if it can pick any $k$ sites it needs $2kt\ge N$. If it must fit in an interval of width $w$, it also needs $w+2t\ge N$.

To see the factor of two, pick initial sites $0,2t,4t,\ldots$. After $t-1$ layers the nearest possible sites in two consecutive influence regions are still at least two apart. A single output of the last layer has at most two adjacent inputs. It cannot belong to both regions.

At $N=2kt$, run an inward sequence of controlled-NOTs in each block of $2t$ sites. The target is the outer copy and the control is the copy just inside it. Keep the right member of the final pair. The circuit is reversible on all words. For the two repeated words exactly $k$ sites remain different. Any one reads the branch. All $k$ together can read the sign, and every one of them is necessary. The scheduled two-site circuit and the autonomous three-track update use different units of time.

## What Lean checks

The companion packet uses Lean 4.19.0 with Std. The exact statements have these entry points.

| File | Main declarations | Scope |
|---|---|---|
| CollisionCones.lean | pack, phase_size, phase_width | Propagation of tests on arbitrary matched layers under explicit preservation and incompatibility hypotheses |
| CollisionFold.lean | before_last, parallel_reversible, parallel_compress, differing_sites | Disjoint adjacent gates and both directions of the scheduled basis permutation |
| CollisionReadout.lean | signs_differ_iff, perfect_test, untouched_record | Integer entries of the doubled reduced matrices and the distinguishing projector |
| Collision.lean | preserve, price, time_bound, any_center, every_center | Local inverse on two trajectories, the bounds and the final readout tests on finite blocks |
| CollisionWave.lean | reversible, trajectory, record, phase_access, window, instant | Constant local rule and exact access interval |
| CollisionScatter.lean | contact, switched, detect | One sign change and the window for identifying the law |

The matrix entries use the explicit partial-trace formula on two strings. The line is a convenient position index. Use a finite register large enough that the experiment ends before wraparound. A finite register implementation can be checked directly by the included replay. The interpretation of basis permutations as unitaries and the general Heisenberg transport of observables are mathematical arguments outside the Lean development. The proof of the local inverse implication in Collision.lean covers basis strings directly.

## Where the matter hypothesis has to earn its keep

The present pulse is a wave in **which sites distinguish two alternatives**. Occupation of the traveling tracks is conserved. The number of stationary marks is not. We have supplied no Hamiltonian identifying a mark with energy, mass or pressure. Moreover, the marked interval can shrink under a linear reversible update. Pairwise controlled-NOTs can also halve the copies throughout a chain in one layer without any moving boundary. A reduction in redundancy alone forces neither a wave nor a thermodynamic transition.

For a noisy test, let $D_X(A)$ distinguish the two signs in region $A$ by half trace norm. Let $D_Z(B)$ distinguish the two branches on a disjoint region $B$. For two orthogonal pure branches, $D_X(A)^2+D_Z(B)^2\le1$. Indeed the cross term on $A$ has trace norm equal to the root fidelity of the two exterior states by the variational formula for trace norm and purification overlap. The trace distance of the signs is bounded by that norm by the triangle inequality. Apply the fidelity bound on trace distance, then discard all exterior sites outside $B$. This extension is analytical. It constrains one phase quadrature and gives no full-qubit guarantee on its own.

- **Common World and Recursion.** Start with one imperfect spectator. Vary the overlap of its two conditional states. For the two-string example at the meeting, optimal phase contrast equals the modulus of this overlap. A fixed X measurement sees only its real part. Where does a usable phase reference come from?
- **Formation and System Theory.** Generate both incoming streams and a phase-sensitive third reader by the same update. Charge preparation and readout. A reader that has already learned the branch can itself destroy the interference it hopes to see.
- **Gravity.** Assign a locally conserved energy and compute the energy current separately from the support of a readable distinction. Can an intermediate structure propagate with its own velocity or store energy after the incoming signals separate? A traveling pattern with no coincident flux is a useful negative control.
- **All branches.** Vary a physical coupling at fixed preparation protocol across growing system sizes. Measure disjoint branch readers, the smallest region for a given interference contrast and the independent stress or energy signal. A stable intermediate range of scales would be interesting. A phase transition needs a limiting diagnostic. The sharp tick here is a finite-size access threshold.

The closest earlier project checks are the crossed-register experiment in Guide/AngularRecord.md and the finite causal bounds in Guide/RingSize.md. For context see Riedel, Zurek and Zwolak on redundancy lost under interactions (arXiv 1205.3197), Walck and Lyons on GHZ marginals (arXiv 0707.4428), Englert on path information and interference (doi 10.1103/PhysRevLett.77.2154) and Bravyi, Hastings and Verstraete on locality (arXiv quant-ph/0603121). Those results motivate the questions here. They imply no claim of priority for the example.

## Run the packet

Open [the experiment](Collision_Lab.html) locally. Select **At contact**, step forward once, then increase the radius by one. Repeat with the hidden spectator and the mixture.

From the unpacked directory run the following with Python 3.11 or later. The second command requires the pinned Lean toolchain. No Mathlib download is needed.

~~~sh
python3 -B check.py --examples
python3 -B check.py
~~~

The first command compares both inverse compositions on 37,448 states, tests the two timing formulas on 25,584 cases and checks 64 block widths. It also checks 2,176 time slices of the two readers, 128 interval lengths and the exact rank of the three-site charge constraints. The ring replay independently checks both input colors with and without a spectator in 252 experiments. The second command builds all twelve proof modules in a temporary directory, follows the axiom dependencies with Footprint.lean and rechecks the declarations in a fresh kernel environment with Replay.lean. Expect 133 named proofs and 499 kernel theorems including helpers.

The finite enumeration tests examples independently of the Lean proof. For the five additional modules see [the verification map](Lean_to_Common_World_XVIII.md#verification-map). The definitions for the two controls are in CollisionScatter.lean. The name Collision.Wave.mixture records cancellation of the cross terms. Collision.Wave.omitted_copy keeps a permanent record outside the detector.

Research by Matthew Houston and the Distinctions collaborators. Mathematical work by Astra6.3, review and project management by Gemini Neon across the project. Codex and supporting agents developed this extension and the formalization. This is a research draft for independent review.
