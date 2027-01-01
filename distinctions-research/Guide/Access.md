# Borrow a register and give it back

A sender gets two turns with a memory. A receiver gets one turn in between. The sender wants to change what happens to the receiver, and the old work in the memory must come back exactly. How much room does that leave for the message?

Call the store dimension $D$. Let $d$ be the dimension of the span of all the old states that can arrive. A four-dimensional store with two possible old basis states can do the job. Allow a third independent old state and the same store fails.

## Why the receiver only gets one visit

The sender keeps its binary value throughout. On branch $a$, the first visit applies $L_a$ to the store and the last applies $F_a^{-1}$. The receiver acts jointly with the store by a single unitary $V$. The intended actions $U_0,U_1$ on the receiver differ by more than an overall phase.

Undo the final visit on paper. With the old subspace embedded by $B$, the requirement on vectors $x,c$ is

$$
V(L_a Bx\otimes c)=F_a Bx\otimes U_a c.
$$

Compare a branch-zero input with a branch-one input. Unitarity gives

$$
\langle L_0 Bx,L_1 By\rangle\langle c,d'\rangle
=\langle F_0 Bx,F_1 By\rangle\langle U_0 c,U_1 d'\rangle .
$$

If the first coefficient were nonzero, varying the receiver vectors would force its two actions to be proportional. So the two possible writes occupy orthogonal spaces of dimension $d$. [Necessity](../distinctions-lean/Distinctions/Observer/RenewalAccess.lean) holds for every product representation with this inner product.

The [converse](../distinctions-lean/Distinctions/Observer/RenewalAccessGate.lean) builds a qubit receiver when $2d\le D$. Move the old space to an orthogonal copy on branch one. Reflect the store about the old space on the receiver’s one component. Undo the move. On the copy, the reflection supplies the minus sign. The receiver gets a controlled sign and every old vector comes back.

Give the receiver two turns instead. Add the occupied bit to the receiver, add the sender to the occupied bit, add the occupied bit to the receiver again, then undo the sender’s addition. The two copies of the original bit cancel. A temporary swap also works if the sender can relinquish its value. [Both basis permutations](../distinctions-lean/Distinctions/Observer/RenewalVisitOrder.lean) use the whole intermediary.

## Why sixty places can fail in a space of sixty-four

Now two packets may come back in either order. A launch stores a bit. The receiver sees the parity of the bit and the exchange, and must return the old job in the correct order. There are $m$ possible settings per packet and $h$ helper states. Swapping equal packets changes nothing. Each unordered pair of different settings contributes just one direction that changes sign when swapped.

The [exact bound](../distinctions-lean/Distinctions/Observer/BorrowPacket.lean) is $d\le h m(m-1)/2$. The [two sign spaces](../distinctions-lean/Distinctions/Observer/BorrowSector.lean) must each fit the whole old space. [A unitary launch](../distinctions-lean/Distinctions/Observer/BorrowLaunch.lean) implements the orthogonal writes.

Take three bits per packet and one helper state. A legal word separates rare marks by at least three positions and meets the five-site duty in each full window. Accept every legal pair and include its reverse order. That gives 30 old basis states. Two copies fit in 64 places. But eight settings give only 28 unordered pairs.

[Width three works](../distinctions-lean/Distinctions/Observer/BorrowThreshold.lean) if both orders must already be legal at launch. The larger set requires width four. There, the construction fits separately in every total-weight sector. It addresses an isolated exchange. [Nearby requests](Frontier.md) can compete for the same space.

## Three ways to inspect the old work

**Omit a contact.** A writer visits twice. Compare with the same missing middle operation in the absence of the writer. On the sixteen-dimensional legal space, assume the two visits and unitary transport in [the block model](../distinctions-lean/Distinctions/Observer/WriterOmissionContact.lean). The return is a product of reflections with negative projectors of ranks two and six. Its trace is at most eight, so the squared normalized trace is at most $1/4$. Equality forces return after four visits and rules out return after two. The [least covering radius](../distinctions-lean/Distinctions/Observer/WriterOmissionAngle.lean) after a common phase shift is then $3\pi/4$. The cost of a continuous physical path still needs a separate argument.

**Hide the port.** In a four-spin singlet model with the specified Pauli action, each of four possible ports changes the outgoing work differently. [Perfect recovery](../distinctions-lean/Distinctions/Observer/RefillAddress.lean) requires and admits an address of dimension four. With equally likely ports hidden, the [channel](../distinctions-lean/Distinctions/Observer/RefillGeometry.lean) loses the off-diagonal terms in three coordinates. The best [process fidelity](../distinctions-lean/Distinctions/Observer/RefillFidelity.lean) is $1/2$. Reporting which of two fixed pairs contains the port raises it to [$(1+1/\sqrt3)/2$](../distinctions-lean/Distinctions/Observer/RefillReport.lean). The bit has that specific meaning.

**Count distinct ranks.** Suppose a trade requires a particular two-spin state, the singlet. If $d$ distinct ranks have to trade among $N$ ranks, [the allowed spin space](../distinctions-lean/Distinctions/Observer/MotionRankHistory.lean) has dimension $4^{N-d}$ under the stated intervening motions. Its weight in the completely mixed state is $4^{-d}$. Demanding the same rank twice costs just once.

In the [static crossing plane](../distinctions-lean/Distinctions/Observer/MotionRank.lean), at least $\lfloor 2n/3\rfloor$ of any $n$ consecutive ranks eventually need the relation. Here both axes use laboratory order and a rank is a sum. The [moving example](Renewal.md) reverses one axis so that a sum counts strokes instead. The static result scans a whole diagonal. There is [no universal finite search radius](../distinctions-lean/Distinctions/Observer/MotionRankWindow.lean) for finding its first compulsory turn.

[Compare the duties](Frontier.md) · [Run the tests](Verification.md)
