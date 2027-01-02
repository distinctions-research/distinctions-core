# From one successful handoff to a whole network

A local test can succeed everywhere and still send a traveler back along the wrong arm. On the 38-site example in [D29, p. 24](D29/Who_Decides_Where_the_Job_Goes.pdf#page=24), all 228 directed edges pass the matching test. Every one of the 1,824 tested loops fails to return the claimant to its original arm. The [finite replay](D29/transfer.py) also tests a 512-site cubic grid, where all 24,576 loops return correctly.

## Which conditions make the routes agree?

**D28 · [What keeps a handoff alive](D28/What_Keeps_a_Handoff_Alive.pdf#page=3), pp. 3–6.** The cubic example clears a Bell overlap of one half by just $1/1592$ on the third return. [The calculation](D28/Three.md#bound-the-common-neighbor-count-before-using-the-table) explains why three competing assignments cannot all clear that threshold on the same ensemble of four-state tokens. The [original covering argument](D28/Three.md#diameter-frames-and-the-positive-test) uses diameter greater than eight. [Lean now proves the sharp cutoff](../CubicCover.md) of more than 16 vertices. There are two entry points, a direct assignment cap and a derivation from common-input Bell scores. Both require the weighted third-return test. A grid cover alone gives no lower bound on the size of a large ball in the network.

**D29 · [Who decides where the job goes?](D29/Who_Decides_Where_the_Job_Goes.pdf#page=22), pp. 22–25.** [The local theorem](../Spacetime/D29Obligation.lean#L248) gives either at most four arms with no triangle or a six-arm octahedral link. [The global argument](D29/Transfer.md#3-grid-theorem) uses four explicit conditions on the network and the work transported around its squares.

**D18 · [When junctions make space](D18/When_Junctions_Make_Space.pdf#page=7), pp. 7–17.** [Interference](D18/Interference.md) separates a growth bound from the extra conditions needed for cubic growth. [The robustness argument](D18/Robust.md) assumes a six-regular graph with three edge labels. The [finite field estimate](../Spacetime/D18Field.lean#L49) starts with a supplied scalar gap inequality.

## What can the next observer recover?

**G31 · [Can the wrong mass keep a promise?](G31/Can_the_Wrong_Mass_Keep_a_Promise.pdf#page=10), pp. 10–11.** [Section 6](G31/Rigidity.md#6-explicit-converse-and-operational-content) gives the two-receipt decoder. [Lean](../Spacetime/G31Receipts.lean#L51) starts from six relativistic mass-shell equations. The earlier sections ask when a recoverability demand could force the dispersions.

**G35 · [The returning phase](G35/The_Returning_Phase.pdf#page=8), pp. 8–9.** Read [Flux §§2 and 4](G35/Flux.md) for the conditional mean and the cost of changing a charge gap. Lean covers [finite flow](../Spacetime/G35Flow.lean#L30) and the [sharp path inequality](../Spacetime/G35Reserve.lean#L89). The physical reduction to a path and [the eventual comparison argument](G35/Tests.md) are separate.

## What does a successful return certify?

Start with the [finite calculations and proof links](../Arrivals.md). Each row points to the corresponding experiment or argument in the original report.

| Report | What to check |
|---|---|
| RH35 · [The signal that finishes the exchange](RH35/The_Signal_That_Finishes_the_Exchange.pdf#page=5), pp. 5–6 | Why the second contact must undo the first comparison. The gate calculation assumes a complete passage. |
| C30 · [No one counts the arrivals](C30/No_One_Counts_the_Arrivals.pdf#page=4), pp. 4–7 | Follow the two borrowed bits through the return. The finite sweep specifies which encounters occur. |
| D30 · [When the material has to return](D30/When_the_Material_Has_to_Return.pdf#page=12), pp. 12–14 | The local comparison forces another route under a strict error bound. Bounding an entire ball requires additional assumptions. |
| D31 · [What the next collision knows](D31/What_the_Next_Collision_Knows.pdf#page=24), p. 24 | In the square test, a sharp return of worker parity at time $t$ forces a full revival at $2t$. The argument uses the parity symmetry of the evolution. |
| G36 · [The moving pair](G36/The_Moving_Pair.pdf#page=3), pp. 3 and 9 | Under resonance, excluding an eight-hop exchange forces a strict energy saving for clustering. Turning a zero amplitude into a forbidden path requires the sign argument. |
| I09 · [One clock is enough](I09/One_Clock_Is_Enough.pdf#page=4), pp. 4–7 | The finite identities take the energy-shell equations as inputs. The report explains how scattering enters those equations. |
| I10 · [Who gets the work?](I10/Who_Gets_the_Work.pdf#page=4), pp. 4 and 6–7 | Pairwise overlap without a permanent contact forces three pairs on a triangle. In the [six-state fork model](../Spacetime/I10Fork.lean#L29), antisymmetric inputs cancel at the opposite configuration for all times. |

## What was checked

The twelve reports preserve the arguments of 2 January 2027. Their verification notes predate the Lean integration. Use the [current claim table](../claims.tsv) for the exact hypotheses and exclusions. The [source inventory](origins.tsv) gives each original archive, member path, SHA-256 digests and editorial changes. This selection omits the working correspondence.

The following checks reproduce finite examples from these manuscripts. Run them here with Python 3.10 or later and assertions enabled. The G31 and G35 scripts require NumPy. G31 also requires SciPy.

~~~sh
python3 -B D28/three.py
python3 -B D29/transfer.py
python3 -B G31/rigidity.py
python3 -B G35/flux.py
python3 -B G35/tests.py
~~~
