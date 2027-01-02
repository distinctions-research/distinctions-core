# Can two readings recover what a moving source lost?

A sender releases energy. A receiver absorbs it. Both are moving, and neither keeps a velocity reading. One measured gap mixes the release with the motion. **Two oppositely directed signals can remove that ambiguity exactly.** In a calibrated model, a receiver can recover the release even when the two readings are very different.

Now ask the receiver to hand an unknown state to the next worker. Reading an energy gap and preserving a superposition across that gap make different demands. A finite reserve can impose a strict ceiling on the second task even when the first admits an exact answer.

These are separate models of what a handoff can preserve. The results below identify where the assumptions change. The [claim table](claims.tsv) gives the exact Lean names, inputs and exclusions.

## 1. Reconstruct the release

Start with two identically moving senders of calibrated mass $M>0$, two identically moving receivers of mass $N>0$, and the same release $0≤δ≤M$ in both directions. The two groups can have different velocities. The signal energy equals the magnitude of its momentum in the chosen units. Each incoming and outgoing body satisfies the relativistic mass shell $E^2-p^2=m^2$.

Call the two observed increases in receiver rest energy $u$ and $v$. First correct each reading for recoil with $A(z)=z+z^2/(2N)$. Then the sender's release is

$$
δ=M\left(1-\sqrt{1-\frac{2}{M}\sqrt{A(u)A(v)}}\right).
$$

**Why the motion disappears.** If the signal energies are $k,l$, the sender equations give $k(E-p)=l(E+p)=Mδ-δ^2/2$. Multiplying cancels the incoming momentum because $(E-p)(E+p)=M^2$. The receiver equations similarly give $A(u)A(v)=kl$. This leaves a quadratic in the release. The restriction to $δ≤M$ selects one root. Replacing $δ$ by $2M-δ$ leaves the corrected release unchanged.

For example, take $M=N=2$ and $δ=1$. One pair of corrected readings is $3$ and $3/16$. Their geometric mean is $3/4$, which the formula converts back to $1$. The two corrected readings differ by a factor of sixteen.

[From six shells to the decoder](Spacetime/G31Receipts.lean#L51) · [Branch ambiguity](Spacetime/G31Receipts.lean#L46)

**Limit.** The proof takes the mass shells, the common release, and the signal law as inputs. Opposite Doppler factors cancel after recoil correction. The proposed derivation of the mass shells from a recoverability requirement remains a [manuscript argument](Manuscripts/G31/Rigidity.md). No finite instrument for measuring exact real numbers is constructed here.

## 2. Hand the state to a new worker

Imagine that two logical alternatives have a different charge separation on the next carrier. A common shift affects both alternatives equally. A change in their separation can leave evidence of the alternative in the reserve.

In the finite model, write $x_j$ for the amplitude magnitude in cell $j$ of a charge interval, with $\sum x_j^2=1$ and $x_{n+1}=0$. Assume a fidelity score $F$ satisfies $2F≤1+\sum_{j=1}^n x_j x_{j+1}$. Then

$$
F≤\frac{1+\cos(π/(n+1))}{2}<1.
$$

| Occupied interval in cells | Ceiling |
|---|---|
| 1 | 1/2 |
| 2 | 3/4 |
| 3 | $(2+\sqrt{2})/4$ |
| 5 | $(2+\sqrt{3})/4$ |

**The constant is sharp for the path problem.** Weight site $j$ by $w_j=\sin(jπ/(n+1))$. Write $x_j=w_j z_j$ in the interior. The difference between the optimum quadratic form and the actual overlap becomes a sum of nonnegative multiples of $(z_j-z_{j+1})^2$. The sine profile has positive norm for every $n≥1$ and attains equality after normalization.

[Sum of squares](Spacetime/G35Reserve.lean#L27) · [All finite lengths](Spacetime/G35Reserve.lean#L55) · [Equality witness](Spacetime/G35Reserve.lean#L89) · [Conditional fidelity](Spacetime/G35Reserve.lean#L102) · [Strict ceiling](Spacetime/G35Reserve.lean#L110)

The physical proposal uses $n=1+\lfloor D/d\rfloor$ for reserve width $D$ and nonzero splitting mismatch $d$. The reduction from a charge-conserving quantum process to adjacent cells, including this cell count, and the physical construction attaining the ceiling remain outside the proof.

**Relation to conservation laws.** [Araki and Yanase (1960)](https://doi.org/10.1103/PhysRev.120.622) studied restrictions on exact measurements under additive conservation laws. [Tajima, Shiraishi and Saito (2020)](https://doi.org/10.1103/PhysRevResearch.2.043374) quantified the coherence cost of implementing unitary operations under conservation. The finite claim here concerns the largest adjacent overlap on a path of a specified length. The [G35 analysis](Manuscripts/G35/Flux.md) explains the separate reduction from charge transfer to that path. The bound above begins after this reduction.

## 3. Repeat the transfer

A single conditional mean can conceal a change. An input of zero can split into equal branches at $+1$ and $-1$. Both outputs move, even though the mean stays zero.

The conclusion changes if the weighted second moment cannot increase. Let $x_i$ be the incoming charge vector and $y_{ij}$ the successor in the same frame. The weights $w_{ij}≥0$ need not be normalized. Assume each row has weighted mean $x_i$ after accounting for its mass. Then

$$
\sum_{ij}w_{ij}\lVert y_{ij}-x_i\rVert^2
=\sum_{ij}w_{ij}\lVert y_{ij}\rVert^2-\sum_{ij}w_{ij}\lVert x_i\rVert^2.
$$

**Every positive-weight transition preserves the vector** if the right side is nonpositive. This holds in a real inner product space of arbitrary dimension for finite input and output index sets. It requires neither a uniform distribution nor stationarity of every observable. Zero-weight transitions are unconstrained.

[Row identity](Spacetime/G35Flow.lean#L17) · [Rigidity](Spacetime/G35Flow.lean#L30) · [Single receiver and intact fallback](Spacetime/G35Flow.lean#L47) · [Mean alone fails](Spacetime/G35Flow.lean#L51)

The argument begins after transporting charges into a common frame and establishing the conditional mean. The general quantum conservation argument, infinite histories and approximate recovery require separate analysis.

## 4. What can two observers miss?

Two observers can agree on every individual test they were given and still miss how one encounter prepares the next.

In a reduced twelve-state bond model, the signed contributions of two preparations cancel for **every nonnegative integer power** of one bond. Applying the left bond and then the right reveals a signed difference in squared output norm of $-4(4g^2+1)/3$ for every real $g$. Even at $g=0$ the magnitude is $4/3$. This observable is a squared norm, so its magnitude can exceed one.

[Cancellation](Spacetime/G28Order.lean#L45) · [Ordered test](Spacetime/G28Order.lean#L63) · [Uniform separation](Spacetime/G28Order.lean#L68)

The [independent check](gravity_check.py) reconstructs the thirty words with one A, one B and four Cs. It tests both individual bonds through power 29 at thirty distinct integer couplings, and the joint polynomial. These checks support the reduction. Lean works directly in the reduced basis. Neither check proves the late swap probabilities.

A second example uses a binary readout. The individual output distributions agree and the joint total variation distance is exactly $35/16128$. [The sharp witness](Spacetime/FourReadout.lean#L70) assumes the common-time channel law. This is a different experiment with a different contrast.

## 5. What remains to derive?

The gravity program asks whether the same interactions can supply the preparations, the conservation rules and the instruments assumed above. The results here constrain proposed mechanisms. They leave the emergence of a spacetime metric, a universal propagation speed, universal coupling and Einstein dynamics open.

For the other tests, including a fair walk, terminal losses and a clock with two levels, use the [theorem map](claims.tsv). For the other research branches see [what an encounter must remember](Encounters.md).
