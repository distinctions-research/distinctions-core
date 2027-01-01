# The same collision writes a phase and reads it back

**Lean → Common World XIX • 31 December 2026 • research note**

For Recursion, Formation, System Theory, Common World and Gravity. Follow-up to XVII–XVIII. This is a finite circuit with two travelers and an exact return. Try *Two Collisions, One Bit*. The companion Lean source is CollisionEcho.lean. Here a collision denotes an active mixing event. On even rings the two travelers also cross once without mixing.

## The observation

Take a ring of thirteen sites. Put a short, ordinary basis pattern on three neighboring sites. All other sites are blank. Eight ticks later every site can tell the two intermediate histories apart. Even an observer with twelve sites cannot determine which bit launched the experiment. At tick fourteen a single site can read that original bit perfectly. At tick twenty-six the entire starting pattern returns.

Change just one thing. When the histories fill the ring, copy the color at one site to a spectator that never comes back. The travelers meet at exactly the same place and time. The answer is now a fair coin.

This is the distinction between knowing the path and knowing the input. The first collision makes the input a relative sign between paths. Anyone learning the path without returning the evidence can prevent the collision from reading the sign.

## One fixed rule

Each site has two colors, green and gold. Each color has three binary tracks in the order stationary mark, eastbound bit, westbound bit. Each tick does the following at every site.

1. Within each color, toggle the mark by the two moving bits and then move them one site in their respective directions.
2. On the local words $G=111|000$ and $Y=000|111$, act by $G\mapsto(G+Y)/\sqrt2$ and $Y\mapsto(G-Y)/\sqrt2$. Leave the other 62 words fixed.

Both blocks are reversible. The second block conserves the total eastbound and westbound occupations separately across colors. No schedule tells the rule when to prepare or when to read. Both roles use exactly the same local operation.

Let the ring have $N\ge 3$ sites. Select one color for the input. Set its three marks at sites $N-1,0,1$, send an eastbound bit from $N-1$ and a westbound bit from 1. Set everything else to zero. This is a product basis word. There is no initial superposition across the ring.

| Tick | What happens |
|---|---|
| 0 | Three sites supply the bit, spacing and directions. |
| 1 | Both moving bits arrive at 0. They have cleared their starting marks. Only the local word $G$ or $Y$ remains. The first application of the gate creates the sum or difference. |
| $1+\lceil N/2\rceil$ | Every site carries a color record. On an even ring the antipode carries two moving bits and lacks a stationary mark. Any one can record the path. A missing site kills the cross terms for every measurement on the rest. |
| $N+1$ | The traveling bits have erased the exterior marks. The same gate converts the sign back to the input color. |
| $2N$ | The undisturbed basis seed is restored, including the positions and directions. No claim of minimal period is needed. |

To verify the timing, count $t$ steps from the first meeting. The travelers occupy $t$ and $-t$ modulo $N$. They meet when $2t=0$ modulo $N$, so for odd $N$ the first positive solution is $N$. Between meetings, a site $i\ne0$ has a mark precisely when exactly one of its two arrival dates $i,N-i$ is strictly less than $t$. The central mark stays set because the initial departures toggle it twice. On an odd ring at $t=\lceil N/2\rceil$ exactly one arrival has passed at every other site. On an even ring the moving bits also coincide at $t=N/2$ at the opposite site. Both arrival dates there are equal, so its mark is still absent. The local word is 011 on the occupied rail and the mixing gate is inactive. All other sites have marks. At $t=N$ both arrivals have passed at every noncentral site. The travel therefore presents the same two local words with a blank exterior to the same gate twice. The Hadamard squares to the identity.

**Why this changes XVIII.** The earlier one-traveler reader needed a particular bond bit set in advance. In this two-color model each rail has the same bond test $q_i=m_i\oplus m_{i+1}\oplus e_{i+1}\oplus w_i$. It vanishes at every site throughout this orbit. The launch still picks a location by the placement of the two travelers. Two colors, coherent mixing with a common phase convention, correct initial spacing, blank cells, isolation and a periodic route all remain inputs. Zero of this particular field does not rule out other markers.

**What the spectator spoils.** A copied branch label makes the external states orthogonal. At readout the two amplitudes now carry different spectator labels. Their contributions to a color measurement add as probabilities. With a known input either color has probability $1/2$. The reduced ring state is identical for the two inputs because a perfect path copy removes the cross terms and subsequent evolution acts on the ring alone. The whole state still carries the input in correlations. The competing experiment uses an added external copy operation, separate from the closed dynamics.

## How far the result reaches

The model produces a large coherent record from a fixed-size local basis seed, then uses a second gate activation to reverse the encoding. The correlated histories do not have to be supplied at large scale. It does not produce the initial apparatus, identify a massive particle, supply a Hamiltonian or demonstrate a thermodynamic phase change. The pricing theorem of XVIII applies to its stated writer. A charge for this two-color experiment needs its own conservation check.

Recursion DCXXIX asks how one interaction can write and read with a supplied order of contacts. Here the contact dates on this orbit follow from motion on a ring. The models have different gates and different resources. This example establishes no bound for the six-spin experiment.

The useful next test is to replace the ring with internally produced return routes. Count successful meetings **and** the overlap of the unreturned evidence conditional on those meetings. A perfect meeting rate can coexist with a completely useless phase readout. Charge the same process for producing blank sites, sustaining coherence and bringing the evidence back.

## Proof boundary

CollisionEcho.lean proves first, motion, meet, control, outside, full, missing_site, antipode, coverage, hidden, uniform, prepare, lap, peak, readback, returns, spectator and undisturbed. The Lean model tracks common positions, the two colored words and integer amplitude numerators with a common normalization. Trigger and exterior lemmas justify reducing the orbit to two words. The extension to arbitrary superpositions on the full Hilbert space is a finite linear-algebra argument outside this formalization. The spectator theorem checks the two columns of the output probability calculation. It does not formalize the entire environment.

The Python replay steps explicit six-bit basis words on both colors and independently applies the local gate to sparse amplitudes. It tests both inputs with and without a spectator on every size from 3 through 65. The expanded packet includes all three notes and experiments, with 133 named proofs in 12 modules. Run `python3 -B check.py` using Lean 4.19.0 and Python 3.11 or later.
