# When the last cell is full

A courier offers to carry a new bit in a register that already holds your half of an entangled pair. You can send a test bit to see whether it arrives. You can also ask for your register back and check whether it still passes the original test with the other half.

The courier has a convincing sales pitch. Double the size of the register, then the new message takes up a smaller fraction of it. There is a catch. **The extra space arrives occupied too.** A perfectly legible bit drives the chance of passing the old test down to at most one quarter, however large the register.

## Two trials on one device

Use the same unitary interaction between an incoming qubit and a register of dimension $d$ in both trials. Only the register goes to the recipient.

| Trial | Preparation | What counts as success |
|---|---|---|
| Read the bit | An equally likely zero or one meets a maximally mixed register. | A binary measurement on the register guesses the bit. |
| Recover the pair | A maximally mixed qubit meets a register maximally entangled with a reference. | A decoder acts on the register. A projection of the result and the untouched reference onto their original state succeeds. |

The decoder gets no copy of the incoming bit. The second trial measures entanglement fidelity. The reader and the decoder are alternative uses of the output.

Require the first trial to succeed with probability at least $p$. For $1/2\le p\le1$, the [largest recovery probability](../distinctions-lean/Distinctions/Observer/TransferBell.lean#L74) over finite devices is

$$
F_{\max}(p)=\frac{(1+\sqrt{2-2p})^2}{4}.
$$

For instance, the courier can get seven bits out of eight right and still pass nine out of sixteen pair tests. A single rotation of the states $01$ and $10$ does it. Leave $00$ and $11$ alone and set the cosine of the angle to $1/2$. The recovery operation simply hands the register back. The [same construction](../distinctions-lean/Distinctions/Observer/TransferEven.lean#L119) works in every positive even dimension by leaving the remaining factor untouched.

Why can’t a more ingenious decoder do better? The [best binary decision](../distinctions-lean/Distinctions/Observer/TransferDecision.lean#L66) divides the output space into two orthogonal subspaces. Each can carry only so much of the old pair. The proof [bounds the trace by the available rank](../distinctions-lean/Distinctions/Observer/TransferRank.lean#L54) and charges the wrong guesses in the opposite subspace. The [channel inequality](../distinctions-lean/Distinctions/Observer/TransferBound.lean#L95) already holds for two trace-preserving channels whose outputs on the identity add to twice the identity.

An odd-dimensional register cannot split evenly. Its [error is at least](../distinctions-lean/Distinctions/Observer/TransferDecision.lean#L94) $1/(2d)$. For $d=3$ that rules out the seven-in-eight offer altogether. Finding the best recovery at each feasible accuracy in a fixed odd dimension remains open here.

## What if we change partners instead?

Four clients occupy four fixed slots. In one arrangement the pairs are AB and CD. In another they are BC and DA. A control qubit in an equal superposition selects the arrangement. Each pair runs a two-qubit unitary whose first output gives the parity of its inputs in the chosen bases. Keep the resulting work in place. How much interference can we recover on the control by adjusting one relative phase?

Follow an old edge, then a new edge, until you get back to the start. The four clients here make one loop. A pair that stays together would make a loop of its own. If there are $n$ old pairs in $c$ loops, the [best control fidelity](../distinctions-lean/Distinctions/Observer/PartnerChangeOptimum.lean#L79) satisfies

$$
2F_{\max}-1=2^{c-n}.
$$

For AB and CD changing to BC and DA, that gives **half the coherence** and **three quarters fidelity**. The distinction matters when several loops are involved. The coherence factors multiply.

The [parity condition](../distinctions-lean/Distinctions/Observer/PartnerChangeParity.lean#L63) puts equal weight in two sectors of the normalized gate state. The proof [contracts the old and new states](../distinctions-lean/Distinctions/Observer/PartnerChangeLayout.lean#L106) one loop at a time. Controlled flips attain the bound. The theorem takes the alternating loops as input. Allowing arbitrary wire rerouting or undoing the conditional work changes the question.

## What can two survivors prove?

Consider two bodies, each with two arms. Each body could have been bound or unbound before an exchange. Call a previously bound body a **parent**. Select the outgoing pairs in which both bodies are bound. With equal incoming flux per mode, how often can the survivors establish that exactly one of them was a parent?

In the ideal balanced exchange model, each body supplies two logical spins. The four possible local labels are the three symmetric spin states, called the triplet, and the antisymmetric state, called the singlet. The [four incoming alternatives](../distinctions-lean/Distinctions/Observer/FormationExchangeCensus.lean) sum to the identity on a space of dimension sixteen. The [single-parent effect](../distinctions-lean/Distinctions/Observer/FormationExchangeSector.lean#L118) assigns those dimensions three weights.

| Sector | Dimensions | Weight for one parent |
|---|---:|---:|
| Antisymmetric combinations of two triplets | 3 | 1 |
| One triplet and one singlet | 6 | 1/2 |
| Remaining combinations | 7 | 0 |

So six units of weight out of sixteen come from a single parent. A [joint test](../distinctions-lean/Distinctions/Observer/FormationYield.lean#L27) certifies three of the six. On that outcome the two possible parents give [identical compressed states](../distinctions-lean/Distinctions/Observer/FormationExchangeCensus.lean#L117). We have learned how many, without learning which.

Separate the readers. Give them the same basis and let them compare labels. Matching labels **rule out** a single parent on one quarter of all trials. Different labels keep every true case, along with just as many false ones. This [simple comparison](../distinctions-lean/Distinctions/Observer/FormationYield.lean#L40) attains the [largest possible error-free exclusion rate](../distinctions-lean/Distinctions/Observer/FormationYield.lean#L57) among tests with both answers built from sums of positive product effects.

Why can’t they certify a positive case? Transpose the matrix indices of just the second body. This operation leaves every positive product effect positive. It turns each of the two exchange terms subtracted in the [single-parent formula](../distinctions-lean/Distinctions/Observer/FormationExchange.lean#L104) into a positive rank-one matrix. That puts a [ceiling of one half](../distinctions-lean/Distinctions/Observer/FormationRead.lean#L55) on the probability of a single parent given any nonempty local report.

## What a shared pair buys

Supply a maximally entangled pair of local dimension $K$. Write $y$ for the fraction of all trials the readers flag and $z$ for the fraction they both flag and get right. Set $k=\min(K,3)$. If both answers of the enlarged test stay positive under partial transpose (PPT), then

$$
z\le\min\left(y,\ \frac{y}{2}+\frac{3(k-1)}{64},\ \frac38\right).
$$

The first bound counts reports. The last counts true cases. Shared entanglement changes the middle one. In the [matrix proof](../distinctions-lean/Distinctions/Observer/FormationConfidence.lean#L98), transposing one lab crosses the labels of the auxiliary pair. The two orders of each unequal pair of labels [contribute a bounded amount together](../distinctions-lean/Distinctions/Observer/ResourceBound.lean). The rank-three joint sector caps the total advantage.

| Resource | Largest $y$ with no false reports | Smallest $y$ that catches every true case |
|---|---:|---:|
| No shared pair | 0 | 3/4 |
| Bell pair | 3/32 | 21/32 |
| Maximally entangled qutrit pair | 3/16 | 9/16 |

![Correct reports out of 32 trials. With a Bell pair, three reports can be certain and 21 reports can catch all twelve cases. A maximally entangled qutrit pair changes these counts to six and 18.](../Reader/formation.svg)

**What attains the numbers?** For a Bell pair, select one of the three coordinate planes in the triplet space using half the projector onto each plane. Each coordinate belongs to two planes. Transfer the retained two-dimensional state and test the antisymmetric line in that plane. To catch every true case, also accept a second letter outside the plane and both mixed sectors. Randomizing between rules fills the intervals.

There are two ways to check this answer. The [counting proof](../distinctions-lean/Distinctions/Observer/FormationCurve.lean#L222) assumes those selection, transfer and comparison operations. The [matrix proof](../distinctions-lean/Distinctions/Observer/FormationOptimum.lean#L35) gives the exact optimum over **all enlarged PPT tests**, with explicit matrices for every finite $K$ and every $y$ from zero to one.

Here is the trick behind the second proof. Write $\Phi$ for the projector onto the shared pair. Given a desired four-spin effect $E$, build

$$
T=E\otimes\Phi+\tfrac12 I\otimes(I-\Phi).
$$

The second term amounts to tossing a fair coin on a subspace the supplied pair never visits. It leaves the observed frequencies unchanged. Yet it affects the positivity test because partial transpose changes $\Phi$ into a swap divided by $K$. Splitting the swap into its two eigenspaces gives [two inequalities on the matter effect](../distinctions-lean/Distinctions/Observer/FormationPPT.lean#L61). Mixing the unaided and joint effects meets both.

A reader who must answer every time can also get credit for a correct “no.” The [best accuracy](../distinctions-lean/Distinctions/Observer/FormationOptimum.lean#L52) is $5/8+3(k-1)/32$. With no assistance, always saying “no” already scores $5/8$. A Bell pair raises the optimum to $23/32$. A qutrit pair reaches the joint reader’s $13/16$.

A PPT matrix alone does not supply a circuit using local operations and classical messages. The assisted circuit and the approximation from physical scattering to ideal exchange are [open proof obligations](../maps/PROBLEMS.md#open-proof-obligations-for-the-observer-models). The [error bound](../distinctions-lean/Distinctions/Observer/FormationConfidence.lean#L136) controls joint frequencies. Conditional confidence divides by $y$, so rare reports need particular care.
