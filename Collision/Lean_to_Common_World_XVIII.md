# The cost of a record can sit at its ends

**Research note • 31 December 2026 • Distinctions • Matthew Houston and collaborators**

For System Theory, Formation, Common World, Gravity and Recursion. Follow-up to XVII, *The one tick when the center can tell*. The experiment is *Where the Cost Lives*. The Lean packet is *Collision and Return*.

Matthew Houston asked about compression in a collision. ChatGPT Astra 6.3 sharpened the question. Could a collision compress a macroscopic record far enough to expose a quantum distinction? A reversible example does exactly that on a specially prepared coherent input. It gives a warning for the matter hypothesis. **The sites able to read an answer can move while every bit of one conserved charge stands still.** Tracking the motion of a record alone would give the wrong account of that charge.

There is a second surprise. An apparent success in removing the apparatus concealed a fixed bit next to the meeting point. We can calculate it at launch. Both paths agree on it. It identifies where the reader can fire without revealing which way the traveler will leave.

## Three experiments to keep separate

1. **Timing.** In XVII the same classical trajectories support two laws. Only one changes the relative sign at contact. With a coherent sum as input, a detector of radius zero can tell the laws apart at just that tick. A classical mixture or an untouched path record outside the detector makes the test fail.
2. **Capture.** Give each of two incoming travelers a presence marker independent of its bit value. At their meeting a fixed gate mixes the local words 000 and 111. The two possible input signs give two distinct outputs that spread. This construction pays for two prepared markers and the gate. See CollisionAmplify.
3. **One excitation.** Drop the separate markers and change the preparation. A single excitation approaches in a superposition of two alternatives. This is an interferometer. It cannot establish scattering between two separate bodies. The trail itself helps control the gate. This is the experiment below.

## A reader made from the trail

Write the bits at site $i$ as $(m_i,e_i,w_i)$, a mark and the eastbound and westbound occupations. Every tick replaces $m_i$ by $m_i\oplus e_i\oplus w_i$ and moves the travelers one site in their respective directions. Then, wherever the right neighbor is 000, apply a Hadamard to the ordered pair 110 and 001. Fix the other six words. Thus 110 maps to the normalized sum and 001 maps to the normalized difference. A reader gate preserves whether a site is blank. Adjacent gates commute because an active center cannot be the blank control of its neighbor. Every site uses the same rule at every tick. The rule distinguishes right from left.

For an integer $d>0$, prepare two alternatives.

- **A** has an eastbound bit at $-d$ and marks from $-d$ through 0.
- **B** has a westbound bit at $d$ and marks from 1 through $d$.

All remaining bits are zero. Prepare $(|A\rangle \pm |B\rangle)/\sqrt 2$. Each path contains exactly one moving excitation. Each step clears one mark on the approach. Just before mixing at tick $d$, the center has 110 on A and 001 on B. Both lattice exteriors are blank. These are the only enabled words along the paths, at the only enabled tick.

The sum leaves east and the difference leaves west. At $t\ge d$ a site can distinguish the two output words exactly when $d-t\le i\le t-d$. At $d=6$ there are thirteen places to learn the path initially, one place to read the phase at contact and thirteen places to learn the output at tick 12. The sign selects one of two orthogonal states. This process spreads a single classical answer. It cannot copy an arbitrary unknown qubit.

**A control for the other branches.** Let an untouched spectator be in unit states $u,v$ on the two paths. The joint input is $(|A\rangle u \pm |B\rangle v)/\sqrt 2$. The two outgoing amplitudes carry $(u\pm v)/2$ and $(u\mp v)/2$. For the fixed sign convention the probability of the right answer is

$$
p_{\rm correct}=\frac{1+\operatorname{Re}\langle u|v\rangle}{2}.
$$

An orthogonal spectator makes the output a fair draw. A thousand sites reading the same outcome still have one draw. A locally wrong answer can become unanimous. This spectator calculation is analytical. The lab uses real overlaps from zero to one.

## The location was in the input

Inspect the bond between sites $i$ and $i+1$ with the parity

$$
q_i=m_i\oplus m_{i+1}\oplus e_{i+1}\oplus w_i.
$$

Motion conserves every $q_i$ separately. The incoming bits cancel the changes on the neighboring marks. Exchanging 110 and 001 also preserves the two adjacent parities because each changes in two places. Every term in the coherent output has the same field as its input. The gate can act at $i$ only if $q_i=1$. On both prepared paths the field has a single set bond, $q_0=1$, from the start.

On a ring or a line with finite support, XOR all the bond bits. Each mark cancels twice, leaving the parity of the traveler count. One traveler requires an odd number of set bonds. The launch supplies the unique location and arranges the arrival. A single set bond by itself is insufficient. The writer in the next section has one and never triggers the gate.

**The launch selects where, the approach determines when, and the relative sign selects which way out.** Translating the preparation moves the selected bond. The law has no preferred origin. The single selected bond still needs an explanation.

## How much can a conserved quantity charge?

First take a translation-invariant diagonal charge, summed over sites, with an arbitrary integer value for each of the eight local words. Require conservation on every nonzero input-output matrix element of the full step. On a three-site ring the complete answer is

$$
h(m,e,w)=a+b(e+w).
$$

This is necessary for a single table to work on all ring sizes. It is sufficient on larger rings by the local flow identity. The replay finds six independent constraints on eight entries. At fixed traveling bits, changing a stationary mark costs nothing in this class.

**Now allow interactions.** Write $M_n$ for an isolated interval of $n$ consecutive marks starting at 0 with no travelers. Let $W_n$ be the same word with a single eastbound bit at $n$. The update sends $W_n$ to $W_{n+1}$ without ever triggering the mixer. For any conserved value $E$ evaluated on these words, define the incremental cost of the traveler by $c_n=E(W_n)-E(M_n)$. Subtract the equal values of the moving experiment. The entire argument is

$$
E(M_n)-E(M_0)=c_0-c_n.
$$

If adding the traveler costs at most $C$ in absolute value, the absolute excess of an arbitrarily long interval is at most $2C$. If the increment is the same function of a radius-$R$ neighborhood everywhere, it is **exactly constant for all $n\ge R$**. The traveler sees the same last $R$ marks and the same blank half ahead. So the stationary interval's price also stops changing. On a finite ring leave the traveler's site and its full forward neighborhood clear of wraparound.

For a finite quantum register one may take the expectation of any observable conserved by the unitary. It may have off-diagonal entries. For a sum of translated finite-range terms, all terms missing the inserted bit cancel from the increment. The real-valued expectation argument is analytical. The Lean equality of transported values works for arbitrary types. The subsequent price identities and bounds use integers and explicit locality assumptions.

**A sharp example.** Count the set bonds. In the vacuum the count is zero. For $M_n$ with $n>0$ precisely the bonds at $-1$ and $n-1$ are set. For $W_n$ just the bond at $-1$ is set. Inserting an eastbound bit changes this charge by $+1$ on the empty configuration and by $-1$ at the right edge of the growing interval. A single insertion toggles at most one bond. Hence $C=1$ works and the interval attains $2C$. Removing the traveler is a separate intervention. This says nothing about the physical cost of maintaining a reliable mark against noise.

**How early can the plateau be guaranteed?** For $R\ge 2$ on a line with finite support, count pairs of set bonds separated by $R-1$ via $\sum_i q_i q_{i+R-1}$. Inserting an eastbound bit at $k$ can affect only $q_{k-1}$. Its two partners and the bits needed to evaluate them lie within radius $R$ of $k$. A bare interval has pair count one at length $R-1$ and zero for all lengths at least $R$. For $R=1$ ordinary bond count separates the vacuum and the first mark. This analytical check makes the onset sharp in the finite-support setting.

## What to try next

- **Formation and System Theory.** Require a durable readout without a bond that already identifies its location. Compare incoming states matched on local conserved quantities. Charge for every phase reference, prepared mark and source of blank cells.
- **Common World and Recursion.** Separate independent evidence from a shared output. Carry the spectator through a second encounter. Which observer can use its phase? Must the first readout be reversed?
- **Gravity.** Compare the motion of a branch record, the current of traveling occupation and the fixed bond field on the same run. Derive a proposed energy independently. A positive extensive excess along this very trail would require giving up at least one of deterministic writing, conservation or bounded local insertion cost.
- **All branches.** To test an intermediate physical regime, specify a Hamiltonian or a drive and its work supply, a tunable coupling and a family of sizes. Look for an independent response in a stress or energy observable. A one-tick switch in access supplies no thermodynamic singularity.

## Verification map

| Module | Entry points |
|---|---|
| CollisionAmplify | preserves_inner_product, history, local_at_meeting, outgoing, expanding_record |
| CollisionArms | triggers_fixed, commute, count_fixed, fires, meeting_block, sign_visible, exact_run, broadcasts |
| CollisionPrice | classification, flow, free_mark |
| CollisionBulk | writes, bypass, transported, balance, bounded, plateau |
| CollisionEdge | static, read_fixed, required, installed, edges, free_write |

Lean checks the local words, control predicates, integer amplitude recurrence in the prepared sector and charge statements above. The extension to finite unitary circuits, spectator calculation, parity summed over bonds, sharpness examples assembled from the local identities and physical interpretation are separate arguments. The two-path recurrence cannot be applied blindly to arbitrary words with several active gates. No phase transition, mass law, origin of the preparation or cost of error correction has been derived.

The packet includes the six modules of XVII and the five listed here. Run `python3 -B check.py` with Lean 4.19.0 and Python 3.11 or later. The independent experiments and the complete kernel replay run in the same command. Expect 108 named proofs and 393 theorem declarations including helpers.
