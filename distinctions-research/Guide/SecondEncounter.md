# What does the sixth visit buy?

Two messages, A and B, should leave a device in the order B, A. Read them at the exit. Now repeat the experiment, this time checking a hidden pair of spins inside the device at every visit. How often was the pair ready all along?

The first experiment checks the work. The second asks whether any of the work could have passed through a part of the machine that never took a break. **A device can deliver the right answer precisely because it keeps using the same ready states.** A sixth visit gives it room to rotate those states out of service.

[Compare 4 to 100 spins](../Reader/visits.html) · [Proof of the exact fraction](FiveVisits.md) · [What remains open](Frontier.md)

## Why five looks so good

A visit contributes a quarter turn of phase on a ready state and does nothing to the other states. One hit contributes $i$. Five hits give $i$ again. Imagine sixteen labels with four ready at each visit. Keep one label ready throughout. Divide the other fifteen into five groups of three and give each group a different visit. Every label gets the right phase.

The same arithmetic survives a much more generous choice of controls. Allow a new subspace at every visit, even one tilted with respect to every earlier choice. If all five quarter turns together multiply **every** vector by $i$, the [common intersection](FiveVisits.md) still occupies exactly one sixteenth of the space. That example is an abstract design. Physical spins impose additional restrictions.

## Put sixteen spins in each arm

Each of two independent devices, called arms, acts on a completely mixed set of spins. A pair is ready when it is in the singlet state. Distinct letters make a wrong order visible. For the specified parity response the comparisons are

| Visits | What the number means | Wrong order |
|---|---|---:|
| Four | Lower bound for the allowed subspaces in each spin sector | at least 5.746% |
| Five | Achieved with 1,352 unsuccessful labels out of 65,536 per arm | 2.063% |
| Six | Achieved with 670 unsuccessful labels including 26 with phase $-i$ | 1.061% |

[Check the integers](../distinctions-lean/Distinctions/Observer/EncounterCycleExample.lean) · [Read the response table](../distinctions-lean/Distinctions/Observer/EncounterCycleRate.lean) · [Change the spin count](../Reader/visits.html)

The six-visit construction uses cycles with either one or five hits. Even a five-hit label now gets one visit off. In a sector with $m$ labels and $a$ ready places, try to fit $c=\min(a,\lfloor m/6\rfloor)$ cycles. After spending one ready place per cycle, each conversion to a five-hit cycle uses four more. Put the remainder into two-cycles, each with one ready place. These collect three hits in six visits. If the pairs will not fit, give back one six-cycle. A small sector may have only pairs and idle labels.

This [packing rule](../distinctions-lean/Distinctions/Observer/EncounterCyclePacking.lean) wastes at most eleven labels beyond the unavoidable deficit in each sector before magnetic weighting. It maximizes the number accepted in this family. The [five-visit minimum](../distinctions-lean/Distinctions/Observer/EncounterCycleOptimal.lean) covers all copy permutations returning after five steps. Neither optimization ranges over arbitrary quantum circuits.

## Where the lower bound comes from

The model supplies the spin decomposition. Label a sector by $r$, from zero through $\lfloor n/2\rfloor$. It has magnetic weight $n-2r+1$ and [multiplicity](../distinctions-lean/Distinctions/Observer/EncounterCycleSpin.lean) $m=\binom nr-\binom n{r-1}$, with a negative lower index giving zero. A singlet leaves $n-2$ spins, so $a$ is the multiplicity at $(n-2,r-1)$, zero for $r=0$.

After $v$ visits at least $\max(m-va,0)$ directions are invisible to every visit. Each retains phase one. The highest spin sector alone rules out perfect service at finite size. Let $d$ be the total invisible fraction guaranteed by this count, weighting the sectors and dividing by $2^n$.

The arm's average phase $z$ is the normalized trace of the ordered product. Its distance from the real number $d$ is at most $1-d$. This follows by [compressing the operator](../distinctions-lean/Distinctions/Observer/EncounterTrace.lean) onto the remaining directions and [adding sectors](../distinctions-lean/Distinctions/Observer/EncounterDisk.lean).

The arms can have **different controls and different sizes**. Use the smaller guaranteed fraction for $d$. Independence gives the error $e=(1+\operatorname{Re}(zw))/2$. [Completing two squares](../distinctions-lean/Distinctions/Observer/EncounterOrder.lean) gives

$$
e\ \ge\ d-\frac{d^2}{4}+
\frac{(\operatorname{Re} z+\operatorname{Re} w-d)^2+
(\operatorname{Im} z-\operatorname{Im} w)^2}{4}.
$$

If each arm has access to two through twelve spins at six visits, this gives [at least 1.65%](../distinctions-lean/Distinctions/Observer/EncounterCone.lean). The sixteen-spin construction has more room. Using the twelve-spin bound on a particular circuit requires a separate argument that its effective supports fit and obey the sector model.

## What may travel between encounters?

* [An angular record](AngularRecord.md) can accompany the spin. Replacing it with a statistically identical sample can spoil the next trade.
* [Two occupied neighbors](Lending.md) can lend each other working space and return it, even when an outside observer holds a reference.
* [A change of partners](Partners.md) can ask one operation to give different answers to overlapping inputs. The best compromise depends on how an error is scored.

These models give different resources to the participants. Combining them requires a schedule that restores the resource each proof expects, on the very next inputs that the schedule produces.
