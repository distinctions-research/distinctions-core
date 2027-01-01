# How much of the time can a closed receiver keep the result?

*When the Encounter Is Enough*, MLXIX–MLXX, Theorem 4 and converse.

A finite receiver treats a space of dimension $d$ as waiting, inside a total dimension $D$. Every state of the waiting space is a legal start. Waiting and completion are distinguishable. At least one launch must spend a time-averaged probability of **at least $d/D$ waiting**. A receiver needing every launch to have 99% availability therefore requires $D\ge100d$.

## The price of the waiting space

Let $P$ project onto the waiting space. Time averaging the mixed launch $P/d$ under a stationary Hamiltonian gives $R/d$, where $R$ keeps precisely the matrix elements of $P$ between states of the same energy. Degenerate energies matter. In an energy basis,

$$
\operatorname{Tr}(PR)
=\sum_{E_i=E_j}|P_{ij}|^2
\ge \frac{d^2}{D}
+\sum_{i\ne j,\ E_i=E_j}|P_{ij}|^2.
$$

The diagonal inequality is Cauchy–Schwarz and $\operatorname{Tr}P=d$. Each surviving off-diagonal raises the mixed waiting cost. If a basis of waiting launches all had lower waiting probability than $d/D$, the mixed input would too.

[WaitingRank.lean](WaitingRank.lean) proves the pinching identity, the strengthened bound and the existence of such a launch from the trace and mixed-input sums. Entries of the Hermitian matrix are supplied as integer pairs with common scale $Q$. Divide its trace numerator by $dQ^2$. The bound needs only Hermiticity and the specified trace. Idempotence and positivity are needed for interpreting the matrix as an actual projection.

## Which spectral blocks can interfere?

In the register eigenbasis, the order Hamiltonians have form $H+s|B\rangle\langle B|$ for different $s$. Assume $B$ cyclic for the symmetric order generator $H$. An eigenvector orthogonal to $B$ would be orthogonal to each $H^kB$, by its own equation, contradicting cyclicity. Two eigenvectors $u,v$ of different blocks at the same energy would therefore give

$$
(s-t)\langle B,u\rangle\langle B,v\rangle=0
$$

with both overlap factors nonzero. [WaitingBlocks.lean](WaitingBlocks.lean) proves this separation in the real, integer-scaled weak eigenvector equations. It assumes the cyclicity test. It does not construct the fields that make the order generator cyclic.

## One gate, two gates and the cost of uneven weights

For a register of $L$ values with uniform endpoint spectral weights $1/L$, a launch at zero gives the time-averaged probability of register value $r$ as

$$
\sum_j |\langle r|j\rangle|^2/L=1/L.
$$

The waiting weight at zero is also $1/L$ for arbitrary normalized block populations. At $D=Ld$ this meets the waiting bound. Uneven endpoint weights $p_j$ cost exactly $\sum_j(p_j-1/L)^2$ in additional waiting probability for a launch at zero.

An authorized crossing applies its gate. The reverse crossing applies its inverse. Induction proves the payload at value $r$ equals the ordered product of the first $r$ gates even after any number of reversals. Subsequent identity gates leave the result in place. For $k$ programmed gates the fraction at values $r\ge k$ is $(L-k)/L$ when $k\le L$. Two operations thus give $1-2/L$ and require $L\ge3$ for positive availability.

[WaitingService.lean](WaitingService.lean) checks the ordered payload invariant for reversible maps, the probability sums after clearing denominators, the exact variance penalty and its equality condition. These proofs take the spectral decomposition, uniform endpoint construction and disappearance of cross terms in the infinite time average as analytical inputs. They do not establish a mixing rate, a first-use date or an internal detector of that date.
