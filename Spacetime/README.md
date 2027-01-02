# Finite models of transfer, observation and exchange

> **Research direction and AI disclosure**
>
> Matthew Houston, a software engineer who is not a mathematician, founded Distinctions, set its broad direction and takes responsibility for publication. ChatGPT Astra 6.3 challenged assumptions in his initial questions, formulated most technical questions and refined them as counterexamples emerged. It did nearly all the mathematics, Lean formalization and computational testing, and wrote most of the manuscripts. Gemini Neon reviewed the arguments. Claude proposed the shuffled control and supplied a hand proof of the sharp 16-site cutoff. [Full contributions](../ATTRIBUTION.md)

The project name records a research question. These are finite results with explicit hypotheses. Nothing in this build derives Lorentz symmetry, an observer-independent field equation or a continuum limit.

**[When do local turns force a cubic grid?](CubicCover.md)** If a finite connected simple graph passes two local tests everywhere and has more than 16 vertices, the ordinary cubic grid covers it. The four-dimensional binary cube shows why 16 is sharp. Follow [the proof](Spacetime/CubicCover.lean#L197) from a single turn to a map of the entire grid. The [formation test](TurnSearch.md) recovered all 16 lightly damaged tori and found no solutions in 16 attempts from random starts.

**[What does a successful return certify?](Arrivals.md)** A controller can reset perfectly while spoiling every output. A second example exposes a pitfall in reading geometry from quantum signals. Two paths can lead to a vacancy yet the transition amplitude can vanish for all time. The [twelve accompanying reports](Manuscripts/README.md) give the physical setups and the arguments outside Lean.

**[Two readings and a finite reserve](Recoil.md).** The first calculation cancels two unknown Doppler factors under relativistic mass shells. The second finds a strict fidelity ceiling at every finite reserve length. The third proves exact matching on every used edge of a finite flow under a conditional mean law and a second-moment test. Their hypotheses differ.

[What an encounter must remember](Encounters.md) follows one bit of order through a sequence of contacts and asks how a return rule can force a six-arm junction. For a precise lookup use the [theorem map](claims.tsv). Each row distinguishes a checked implication from its physical interpretation.

[Nine triples suffice in a six-mark example](FiniteTests.md) where a rank test needs at least twenty. The same guide gives the exact length of a local repair, an obstruction to transporting a parity mask unchanged, and the fourth-moment identity for unitary hops.

[What must the program remember?](SharedSites.md) connects a quantum memory bound with the number and frequency of contact offsets. It explains exactly when the connection applies. A two-dimensional program achieves 92.5% mean fidelity in a small example where a uniform guarantee of 90.825% is impossible.

For retry costs, start with [the five-worker retry theorem](#what-must-a-retry-cost). The two requests are individually simple. Their energy costs cannot both be made small by changing single-site offsets. [Four requests suffice](#what-can-acceptance-bits-reveal) for a separate problem about reading a hidden phase table.

## Reproduce the checks

From the repository root, the first command checks the module list, source inventory and proof locations without Lean. The second command independently enumerates the two exchange matrices on 65,536 states at three choices of rates and checks rational interpolation weights through 32. The worker scripts independently regenerate the energy bounds and determinant residues. The probe script checks the concrete lower-bound example. Use Python 3.11 or later with assertions enabled.

~~~sh
python3 -B Spacetime/check.py --source
python3 -B Spacetime/examples.py
python3 -B Spacetime/worker_check.py
python3 -B Spacetime/krylov_check.py
python3 -B Spacetime/probe_check.py
python3 -B Spacetime/cross_checks.py
python3 -B Spacetime/traffic_check.py
python3 -B Spacetime/finite_models.py
python3 -B Spacetime/gravity_check.py
python3 -B Spacetime/cubic_check.py
python3 -B Spacetime/Manuscripts/D28/three.py
python3 -B Spacetime/fork_check.py
python3 -B Spacetime/check_claims.py
python3 -B search.py Workers.Price.threshold_iff --kind proof --limit 1
~~~

For the full check, start at the repository root with Elan installed. This directory pins Lean and Mathlib 4.37.1 independently of the root build. Fetch the dependencies and their cache on first use.

~~~sh
cd Spacetime
lake exe cache get
python3 -B check.py
~~~

The checker builds [the import root](Spacetime.lean), audits all local theorems including generated and private declarations with [Audit.lean](Audit.lean), compares the named results against [the index](../proofs.tsv), and requires Lean's kernel checker to replay every module in this project. To limit memory use, the checker calls LeanChecker’s `replayFromImports` sequentially in batches of at most twelve. It verifies the compiled module inventory and the list completed in each batch. The permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. Mathlib is an imported dependency. The other Lean projects have [separate build instructions](../VERIFICATION.md).

## What must a retry cost?

Five workers carry two minus signs. A four-bit word with two ones determines which triples can move. This gives 60 configurations. A failed attempt must preserve the answer to one question. Would reversing the middle triple actually move a minus sign? [Workers.bit_iff_move](Spacetime/FiveWorkers.lean) checks the question against the move itself.

Consider two requests, $(1,3)\to(1,1)$ and $(3,1)\to(3,3)$. The inputs have unequal endpoint loads. Each sector has its own Hamiltonian with bottom energy $E_{ab}$. Adding any offset $c+f(a)+g(b)$ leaves the sum of the two required energy increases unchanged. [Workers.mixed_bounds](Spacetime/Workers.lean) proves

$$
0.006856328534563805 \le M = E_{11}-E_{13}+E_{33}-E_{31} \le 0.006856328534563809.
$$

**Without an outside payment, at least one request has zero probability of success on every input.** [Workers.one_blocked](Spacetime/FiveWorkers.lean) proves that its entire success operator vanishes. The following conditions apply on the whole input sector. They are written out in [Workers.Boundary](Spacetime/WorkerRetry.lean).

- The completed and unfinished branches together form an isometry. The success effect commutes with the input Hamiltonian.
- On failure the two answers remain perfectly distinguishable. Their output subspaces are orthogonal.
- Every input obeys the energy inequality. Completion pays at least the target floor. Failure retains at least the calibrated incoming floor.

The proof needs no ground-state preparation or common finishing time. The bit and the Hamiltonian together force the success effect to be scalar. [Pin](Spacetime/Pin.lean) isolates a coordinate using fourth moments. [Cyclic](Spacetime/Cyclic.lean) propagates its eigenvalue to all 60 basis vectors. [Mirror](Spacetime/Mirror.lean) exchanges the two input sectors and supplies the obstruction at equal loads. For loads in $\{1,3\}$, [Workers.joint_iff](Spacetime/FiveWorkers.lean) proves that the joint commutant is scalar exactly at unequal loads. The [modular determinant test](Spacetime/Krylov.lean) is an independent route. The main proof has no rank or Python hypothesis.

### Allowing an outside payment

Let $p,q\in(0,1]$ be the success probabilities. An observation at a single basis input fixes each rate throughout its sector. Let $u,v$ be the allowed payments in the two energy inequalities. [Workers.Price.two_costs](Spacetime/WorkerPrice.lean) gives $pqM\le qu+pv$ for arbitrary finite outputs. With freely chosen output Hamiltonians on copies of the input space, [both_iff](Spacetime/WorkerPrice.lean) constructs a common calibration and both attempts whenever that inequality holds.

| Requirement | Least common payment cap per attempt | Lean statement in [WorkerPrice](Spacetime/WorkerPrice.lean) |
|---|---|---|
| Prescribed rates $p,q$ | $pqM/(p+q)$ | `Workers.Price.common_iff` |
| Both rates at least $r$, with $0<r\le1$ | $rM/2$ | `Workers.Price.threshold_iff` |

For certain success on both requests the cap is $M/2$. The construction chooses the output Hamiltonians at their floors. Whether a specific physical device attains that price is a separate question. [Workers.possible_iff](Spacetime/WorkerControls.lean) gives the single-request test and explicit always-return and always-complete examples. [Retry.Example.price_iff](Spacetime/Retry.lean) allows a different failure floor in two dimensions.

There is also a reachability restriction. [Forbidden](Spacetime/Forbidden.lean) excludes the successful pivot sequence $2,3,2$ and exhibits six inaccessible modes for the specified launches and equal channel weights. The invariant space has dimension 54. The proof leaves open whether these launches span it.

## What can acceptance bits reveal?

Take two distinct symmetric, loop-free tables on at least four labelled sites. An entry is an additive phase and zero means absence. Each site has at most two neighbours. An offer may update any existing edge, or add a new edge if both sites have room. Only the accept or refuse bit is observed.

**Four offers suffice in the worst case.** The word may depend on the two candidate tables. [PhaseProbe.four_probes](Spacetime/Probes.lean) assumes refusals leave the state unchanged. [PhaseProbe.Active.four](Spacetime/Refusals.lean) chooses a prefix accepted in both tables, so the same guarantee survives even two different arbitrary refusal updates. [PhaseProbe.Active.orthogonal](Spacetime/Refusals.lean) derives orthogonality under the stated readout and overlap conditions.

For sharpness, give the pair $(0,1)$ phase 1 or 2 modulo 3, and put phase 1 on a disjoint triangle on sites 2, 3 and 4. [PhaseProbe.Active.sharp](Spacetime/Refusals.lean) proves that three offers never suffice for any common legal, support-preserving refusal rule that determines each updated entry from its two rows and the offer. The [finite replay](probe_check.py) checks 65,640 nonempty ordered words of length at most three for each of two policies. The four offers $(0,1,2),(2,3,2),(0,2,1),(0,3,1)$ give receipts 1111 and 1110. The last coordinate is the increment.

## Other finite tests

| Question | Result and boundary |
|---|---|
| Can edge encounters identify their endpoints? | [Sockets.Net.reconstruct](Spacetime/Sockets.lean) recovers a connected loopless multigraph up to a unique vertex renaming from the relation of sharing exactly one endpoint. Edge labels and parallel copies are retained. Each graph needs at least five vertices. `Sockets.Four.sharp` gives a four-vertex counterexample. |
| How many productive contacts are necessary? | [ContactDistance.Rule.exact_distance](Spacetime/ContactDistance.lean) equates minimum cost including the final contact to current graph distance under the specified update rules. [TernaryDistance.Board.budget](Spacetime/TernaryDistance.lean) instantiates the rule with the ternary pivot. This is a statement about permitted moves. |
| How many positive tests reveal a nonzero moment? | For separating binary signatures on $D$ states, [LogSeparation.logarithmic](Spacetime/LogSeparation.lean) needs at most $\lfloor\log_2 D\rfloor$ tests. Boolean parity attains this. The escape result also requires a full-support probe. |
| Can changing local clocks remove a triangular discrepancy? | [TriangleGain.telescope](Spacetime/Triangles.lean) cancels clock factors. In the square example the two gains are $(1+2s)/(1-s)$ and $(1+s)^2/(1-s)$ for $0<s<1$. At $s=1/2$ these give $4$ and $9/2$. `Cohort.memory` needs at least $2^m$ classical records for exact answers on its full challenge family below the given margin. |
| How much freedom does a coherent refusal have? | [Coherent.law_iff](Spacetime/Coherent.lean) classifies four-state unitaries whose cube is the identity, preserving the cancellation sectors, respecting port exchange and taking sign reversal to the adjoint. The cancellation sector is fixed. Real nonidentity gates come in two orientations, both with aligned-pair flip probability $3/4$. Repeated many-body transport remains open. |
| What do productive ternary contacts certify? | [ReturnHome.Birth.four_iff_rankTwo](Spacetime/Birth.lean) detects independence of two ternary differences using four productive contacts. Every directed three-contact word also succeeds on some dependent input when the coordinate set is nonempty. This test has a different observation rule from the phase-table offers above. |
| When do two relay branches agree? | [ReturnHome.Triangle.shared](Spacetime/Triangle.lean) gives a common potential under mixed reversal and nonvanishing. [ReturnHome.Polarization.grid_law](Spacetime/Triangle.lean) derives the stated shear and parallelogram identities from bidirectional grid conditions, reversal, dilation and nonzero field constants. Extending those identities to a universal physical cone needs further arguments. |
| Which local calculations are imported? | [LoopContact](Spacetime/LoopContact.lean) checks encounter words. [SupportBlocks](Spacetime/SupportBlocks.lean) proves a sharp editing cost for the specified blocks. [Front](Spacetime/Front.lean) gives a $1/5$ ceiling for the unit shear test. [Slides](Spacetime/Slides.lean) checks slide connectivity in four finite classes of sizes 336, 96, 120 and 24. |

## Further results

| Question | Declaration and result | Scope |
|---|---|---|
| Can a finite bath attain the one-bit deficit? | [Formation.Bath.guarded_deficit](Spacetime/BathObstruction.lean) uses the mod-12 obstruction to prove a strict deficit greater than one bit. | Exact guarded write, injectivity, common four-name equivariance and an input-independent preparation. The asymptotic construction is separate. |
| Can a single fixed probe distinguish the two wirings? | [ExchangeResponse.FixedProbe.moments](Spacetime/FixedProbe.lean) gives equal first and second power traces. The normalized third trace for R minus S is $-9Js^2/2048$. [Private slots](Spacetime/PrivateSlots.lean) remain in the powers before tracing. | The remote wiring is S. The two single-layer strengths are arbitrary. Nonzero joint exchange $J$ and contact strength $s$ rule out a commuting isometry transferring the entire bank. The cubic difference vanishes at $J=0$. |
| When do two matrix increments agree? | [Payload.difference_iff](Spacetime/Payload.lean) identifies Hermitian increments from four exact transfers using their difference as a common probe. Equal increments admit an explicit swap. With two individual probes, `mutual_uniform` and `closed_uniform` force one increment across all 52 contexts in the respective routing tables. | Within each group of four trials the two background blocks stay fixed. Access to the trials is a premise. The tables [Mutual](Spacetime/MutualContexts.lean) and [Closed](Spacetime/ClosedContexts.lean) have distinct wiring. |
| Do two event records give a distance? | [TwoCuts.Equilibrium.line_distance](Spacetime/TwoCuts.lean) recovers separation from equilibrium flux averages at arbitrary positive rates with mixed occupancy. Two endpoint examples with distances 2 and 4 defeat a total decoder for those statistics. | Exclude the pair of extreme ends for recovery. Convergence from a finite recording still needs a mixing estimate. |
| How much can three-body order constrain a gate? | [OrderTest.unitary_classification](Spacetime/OrderTest.lean) classifies the two-sign unitaries giving agreement up to one phase. The outputs must preserve both signs or flip both as specified by the routing rule. A factor of $-1$ is possible. | One marked packet, binary routing basis, and the two prescribed encounter orders. |
| How close can subthreshold phases get? | [ExchangeLocality.minimax_closed_form](Spacetime/Locality.lean) gives optimal worst-node error $1/\binom{2m}{m}$ in units of $\pi$ at $m=2^d$ for degree below $m$. | Nodes $\ell(\ell+1)$ for $0\le\ell\le m$, integer targets of parity $\ell$, free constant term. Physical locality and transfer fidelity require separate arguments. |
| When do the two recoil paths cancel? | [Recoil.weight_pos_iff](Spacetime/Recoil.lean) gives positive weight exactly at rank at least two. The same file proves an energy floor given common branching labels and a lower bound per excitation. | The pairing amplitude and the branching input have to be supplied by the dynamical model. |
| Can a loop distinction outlive its carriers? | [LoopBit.Example.carried_bit](Spacetime/LoopBit.lean) transfers a ternary test to disjoint slots. In a parallel triple, an active move changing $r$ through helper $s$ changes the permission with third offset $t$ exactly when $s\ne t$. | A suitable direction exists. The move $(1,0,0)\to(2,0,0)$ preserves all pair permissions. The protected distinction is existence of a consistent potential. |
| Does state preservation suffice for an idle spectator? | [SpectatorTest.no_positive_lift](Spacetime/SpectatorTest.lean) uses six product preparations and a Bell state to exclude an additive positive extension of qubit transpose. | Whole-system transpose preserves states. A concrete positive two-qubit implementation of the registration interface remains open. |

## Record addresses and relays

- [RecordAddress](Spacetime/RecordAddress.lean) gives the optimal signed score for each cut with a fixed classical address map. Under sparse second moment hypotheses the squared mean score is at most $2(d+1)k/μ$ for $μ>0$. Here $d$ counts messages, $k$ bounds the number of correlated centers per row and $μ$ is the reference count. A cut with no launch scores zero. Conditioning on a successful launch requires renormalization. [ExchangeCube](Spacetime/ExchangeCube.lean) includes the supplied signed and charge-conserving gate calculations. The signed law assumes sector conservation. Neither module proves the unknown-age quantum threshold.
- [PathCharge](Spacetime/PathCharge.lean) proves that an alternating sum completely classifies sign words under equal-pair flips and end insertion or deletion. On odd words reversal preserves this sum. The count of possible insertion positions is for a given staggered word after cutting the old center. It does not establish a turnover time or a probability of identifying an anonymous pair.
- [RelayDial](Spacetime/RelayDial.lean) propagates marks deterministically while counters have room. A fixed involution cannot keep a newly marked receiver lit on its second identical application. [RelayTrigger](Spacetime/RelayTrigger.lean) supplies a different construction with random selectors. [RelayPrice](Spacetime/RelayPrice.lean) checks a cyclic instance and proves the sharp worst-case loss $2/q$ for symmetric kernels with certain transmission and $q≥2$ active states per register. The speed of a stochastic process remains separate.
- [OneLag](Spacetime/OneLag.lean) derives triangle reversal from a continuous family of actual arrival differences, controlled endpoint errors and strict recovery below a stipulated loss floor at one positive lag. See [Triangles](Spacetime/Triangles.lean) for the additional radial hypotheses. A separate diagonal certificate gives the two scalar loss bounds. The physical channel reduction remains open here.
- [MirrorLabels](Spacetime/MirrorLabels.lean) checks the mirror convention and the minimum classical state count given single-link readout. This uses fixed staggering and mirrored occupations. It does not establish quantum dimension bounds.

## More finite limits

- [OneReturn.testD](Spacetime/OneReturn.lean) assumes the two work coefficient identities, a unit rate eigenvector, regular branches with the prescribed dispersion and current bound, and an approach to the edge with current ratio tending to $2/3$. A click floor at least $4(1-\varepsilon)/9$ for $0\le\varepsilon<1$ puts the sharp supremum $c^2$ of squared directional phase derivatives in $1-\sqrt{\varepsilon}\le 3c^2/4\le1+\sqrt{\varepsilon}$. The proof supplies neither the coefficient identities from chronological dynamics nor a real-space causal cone.
- [Crossover.near_shift](Spacetime/Crossover.lean) bounds the fraction of exceptions to one translation by $2\varepsilon/\theta$ for positive crossover fraction $\theta$ and a mixed rate at least $1/2-\varepsilon$. Saturation forces a translation. The proof only needs a finite additive group and the staggered singleton model. The four-site example checks sharpness.
- [AssemblyCost](Spacetime/AssemblyCost.lean) works after a cycle and seed pair have been fixed. With $h=n+1$, two ports have sharp worst-case sorting work $2(h-1)^2$ for the specified adjacent slides. A lossless readout with a choice of time needs at least $(h!(h-1)!)^2$ joint time and archive states. The reversible concentration estimate charges the number of possible observation times, and the example attains the time factor. Geometry counts remain inputs.
- [C09Charge](Spacetime/C09Charge.lean) complements the earlier path classification. [C13Renew](Spacetime/C13Renew.lean) checks individual decoder, variance, rate and drift implications. The cost of preserving every history need only be charged when that information must survive. A rule that prevents a demand from forming or forgets which equal request arrived first changes the set of targets.

## Where the sources came from

[The provenance table](sources.tsv) maps 250 original Lean files onto 242 modules by byte digest before adaptation. Identical originals share a module. Imports, headers and conflicting names were adapted to build together. The [Bridge](Spacetime/Bridge.lean) proof of noMirror cancels the scalar two with its inverse. The later Triangle and Rolling namespaces use the suffix 14 to avoid collisions. For example, the C06 scattering calculation is in [Scattering](Spacetime/Scattering.lean), separate from the recoil argument above. [ReturnHome](Spacetime/ReturnHome.lean) repeats 27 names from the earlier project.

Another 79 modules were written for this integration. Their names appear in `ORIGINAL` in [check.py](check.py). These files contain 901 of the 4,608 named theorems and lemmas, including private helpers. Two of the 321 modules contain checks only. Counts describe build contents and imply no claim of priority. The table records file origins. The scope of each proof is its Lean statement, even when the corresponding manuscript makes further claims.
