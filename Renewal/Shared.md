# When a repair clock repeats

A reader on the line can test a date by bringing together the two answers that should have met then. On a ring the same test will eventually confuse different dates, even if every public display remains accessible. The finite calculation identifies what the reader has lost and what it can still recover.

## Two moving reports from one reversible repair

Each cell $i$ holds two four-bit displays. Write $u_i,y_i$ for their parities in binary notation. The public reports and the difference of adjacent odd parities are

$$
A_i=y_{i-1}\oplus u_i,\quad B_i=u_i\oplus y_i,\quad
Z_i=y_{i-1}\oplus y_i=A_i\oplus B_i.
$$

The physical switch from *When a Repair Sets the Clock* makes some exchanges between answers of equal parity. These affect later word assignments. On public parities, the switch always acts like exchanging the two incoming reports. One tick repairs the even displays and then the odd ones.

[SharedStreams.lean](SharedStreams.lean) starts from this four-bit operation, proves reversibility and follows any sequence of forward and backward ticks. At net signed date $t$ the two reports at $i$ are $A_{i-t}$ and $B_{i+t}$ in initial coordinates. The proof labels a trajectory with $t$. The local rule has no date input.

## Wrong dates give uniform words on the open line

A reader testing $q$ pairs the current first report at $i+q$ with the second at $i-q$. Put $d=q-t$. Their XOR is

$$
W_i(q)= A_{i+d}\oplus A_{i-d}\oplus Z_{i-d}.
$$

At truth this gives $Z_i$. For a wrong date start with a queue of $2|d|$ consecutive $A$ bits at the lower indices. Each step uses the oldest bit $r$, the next higher bit $x$ and a fixed offset $z$. It emits $b=x\oplus r\oplus z$, discards $r$ and appends $x$. Given the initial queue and all offsets the reader can invert the sequence, because $x=b\oplus z\oplus r$.

[SharedTrial.lean](SharedTrial.lean) proves the correspondence for either sign of $d$ and the exact count. With the initial queue and offsets fixed, each set of $K$ acceptable output words of length $n$ has exactly $K$ preimages among the $2^n$ possible higher bits. The queue is a proof device. The trial itself uses only the displayed reports. The probabilistic interpretation $K/2^n$ requires conditional uniformity of the higher bits. The count assumes no independence between trial dates.

## Exact recurrence and the half-period ambiguity

On a ring of $N$ cells define $\chi=\bigoplus_{j=0}^{N-1}A_j$. It is conserved, since the first stream translates. It is also the XOR of all $2N$ public display bits. Each even display changes by the XOR of its two incident reports. After $m$ ticks its parity is

$$
u_i(m)=u_i(0)\oplus\bigoplus_{j=0}^{m-1} A_{i-j}
                  \oplus\bigoplus_{j=0}^{m-1} B_{i+j}.
$$

At $m=N$ the two sums cancel. Their joint XOR is the circuit sum of $Z$, which telescopes to zero. The odd displays then return too. Thus even a reader of the complete parity pattern cannot tell dates $0$ and $N$ apart. One initial pulse gives $N$ different phases before return, so the worst-case period is exactly $N$.

For $N=2d$, compare the two sums at $m=d$ with the spatial walk from cell $i$ to $i+d$. The $B$ terms cancel, while the $A$ terms fill a whole circuit. Consequently

$$
(u_i(d),y_i(d)) =
 (u_{i+d}(0)\oplus\chi,\ y_{i+d}(0)\oplus\chi).
$$

If $\chi=0$ the halfway display is precisely the translated starting display. If $\chi=1$ it is its complement. In the second case even an observer without a spatial origin can distinguish the pair by counting ones. Indeed the initial number is odd, while equality of that count with its complement would require exactly $N$ ones, an even number. This last counting observation is a written consequence. A reader using only a translation-invariant score on the trial word always ties at a half-period discrepancy, because the report differences discard the global complement.

[SharedCycle.lean](SharedCycle.lean) proves the circuit identity, conservation, return at every phase, the attaining pulse and the precise half-period translation criterion. The results concern the public parities. Hidden components of the four-bit words can carry other information. The model supplies an alternating line or ring and its two layers. It does not generate this geometry, supply a direction at equilibrium or certify an independent incident at every tick.

## Which proofs came with the papers?

The four files below preserve the supplied proofs, with diagnostic print commands removed. The three files above are the extensions.

| Source | Supplied finite result |
|---|---|
| *Where New Room Comes From* | [SharedReaders](SharedReaders.lean) relates the agreement score to Hamming distance and proves the exponent and entropy arithmetic. |
| *The Obligations That Survive Us* | [SharedEvidence](SharedEvidence.lean) forces a common change when local answers preserve parity on independent inputs. |
| *When the Evidence Goes to Work* | [SharedRepair](SharedRepair.lean) gives the unique binary update transporting a contrast, its inverse and the effect of a wrong bit. |
| *When a Repair Sets the Clock* | [SharedDate](SharedDate.lean) checks the nonlinear word switch, its parity projection and inversion of path differences from one endpoint. |

The stationary-source, entropy-rate, quantum and continuum arguments remain in the papers.
