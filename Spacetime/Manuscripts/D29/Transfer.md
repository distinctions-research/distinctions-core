# How a return can fix the destination

D29 · Graph supplement · 2 January 2027

A mobile star uses a race of actual occupied swaps. The race might stop or leave the winner sensitive to arrival order. The point of the construction is that the *same* four-particle binding can enforce two different constraints. It can reject an excess claimant and it can discover that a particular participant has gone somewhere else. The latter is a way of checking passage without an assigned destination.

This is a sufficient marked mechanism with costed local tasks. The graph theorem below does not need the microscopic details of how the tasks are triggered. It also applies to other realizations. No frame, prescribed crossing correspondence, a priori degree, unique square or race determinism is assumed.

## 1. The carried material

Let $G$ be a finite simple connected bipartite contact graph, $N(x)$ the physical neighbors of $x$. The active center is $x$. An offered adjacent displacement $x\to a$ uses the leaves
$$
 U=N(x)\setminus\{a\},\qquad V=N(a)\setminus\{x\}.
$$
With each $u\in U,v\in V$ still available, a physical edge $uv$ can exchange their contents and spend them for this displacement. Each such event has positive rate. When exactly one unused leaf remains on each shore, say $h,k$, enable completion by the three swaps $a\leftrightarrow k$, then $x\leftrightarrow a$, then $h\leftrightarrow x$. During the competition to launch completion the remaining cross-edge, if any, still runs. Only one of the two alternatives wins. If no move remains and completion has not launched, the pending job stalls.

The following condition is necessary and sufficient for certain completion where all enabled moves have finite positive rates and each chosen move eventually runs.

**R.** Every maximal matching of the graph of crossing edges leaves exactly one leaf on each side.

Indeed every maximal matching can run to exhaustion with positive probability, even a perfect matching in competition with completion. If R holds, a completion with an extra edge available would allow a perfect matching. This is impossible. Thus the possible outcomes are exactly the maximal matchings. They need not yet be identical.

The original center occupant goes to the new center. The graph of the actual permutation on the other old star occupants is
$$
 F_{xa}:N(x)\to N(a),\qquad h\mapsto x,\quad a\mapsto k,\quad u\mapsto v\text{ on a crossed pair}.
$$
It is bijective. Any outcome can occur in reverse with inverse mapping. All words of specified possible race outcomes are required to remain possible when successive stages re-open the races. For instance use fresh local rate competition on statuses independent of work. No rerandomization of occupied work is involved.

## 2. Where a claimant comes from

The link $L_x$ joins neighbors $a,b$ of $x$ when some $z\ne x$ also meets them both. This says only that a walk $x,a,z,b,x$ with four distinct sites can occur. In an issued square define
$$
 C_x(a,b)=N_{L_x}(a)\cap N_{L_x}(b).
$$
A candidate $c$ is a neighbor of $x$ that could cross with $a$ and could cross with $b$. Existence of the two encounters suffices. The two witnesses for these crossings may coincide with each other or with $z$. Excluding those cases would silently drop precisely the ambiguities of interest.

Use the following three further properties.

- **Birth.** At least one triangle in some $L_x$ can issue a claim. This is global nonvacuity, not one triangle per site.
- **Capacity.** For each linked pair $a,b$ there are at most two distinct candidates in $C_x(a,b)$.
- **Return.** For every issued $x,a,z,b,x$, every $c\in C_x(a,b)$ and every possible sequence of reopened races, the actual occupant of $c$ ends at $c$.

Return has no prescribed seat at $a,z,b$. Only $c$ must get its own participant back. Other carriers need not even be observed. Sections 4–5 give physical implementations and constraints.

## 3. Grid theorem

**Theorem.** R, Birth, Capacity and Return force degree six, unique transverse squares, deterministic star transport and a locally bijective map from the cubic grid onto $G$. Conversely ordinary even cubic tori with all sides at least six satisfy the four conditions.

An edge satisfying R has equally many incident arms at each end. Connectivity gives common degree $q\ge2$. Every race matches $q-2$ leaves, so every arm has degree at least $q-2$ in its link. Two adjacent link vertices have at least $2(q-2)-q=q-4$ common neighbors. By Capacity and Birth this gives $q\le6$.

**The key implication.** Fix a link triangle $a,b,c$ at $x$ and a square through $a,b$. In
$$
 F_{bx}F_{zb}F_{az}F_{xa}(c)=c
$$
freeze the final three races. Their composition is injective. Changing only the first race therefore cannot change the image of $c$. Since every possible crossing edge belongs to some maximal matching, the supported row for $c$ has exactly one edge. It must always be used, even though a priori the race could leave $c$ unmatched in some outcomes. This argument used no determinism of the other races.

When $q\ge5$ every link edge lies in a triangle, by the lower bound $q-4$. Consequently every row supporting a crossing is fixed. All crossing edges form a matching, leaving a single isolated leaf on each shore. Thus every link degree is exactly $q-2$, and its complement is a perfect matching. In particular $q$ is even.

For $q=3$ a triangle would pin two crossed rows at an arm, with only one crossing available. For $q=4$ the triangle pins both available rows at each of its three arms, leaving no supported edge from that arm to the fourth. The fourth link vertex would have degree zero, contradicting degree at least two. Smaller degrees forbid Birth. This leaves $q=6$ and the octahedral link.

A pair of sites with at least three common neighbors would produce two crossing edges in one supported row. Thus each transverse pair has exactly one square. At this point, each $F_{xa}$ is determined everywhere. It sends the arm toward $a$ to the unique arm opposite the reverse at $a$, its opposite to the reverse, and every other arm across its square.

**Transport of a frame.** Care is needed here. Return on just two claimed arms per square might at first seem weaker than flat transport on all six. For a square $x,a,z,b,x$, its claimants $c,d$ are opposite at $x$. The two sequential maps along $x,a,z$ and $x,b,z$ agree on $c,d$. Let $p=F_{xa}(c)$ and $r=F_{xb}(c)$. Neither is the forward or reverse direction of the remaining in-plane step in the following precise sense. They differ from $x,z$ by injection and uniqueness of crossed rows. If $p$ were opposite $z$ in $L_a$, then $F_{az}(p)=a$. Agreement would imply $F_{bz}(r)=a$. The latter is impossible, because $F_{bz}(x)=a$ and $r\ne x$. Thus $p$ and $z$ are transverse. The same holds on the other side. This proves that $F_{xa}$ sends adjacent transverse arms $b,c$ to adjacent transverse arms at $a$. Their induced transverse graphs are four-cycles, hence the bijection preserves opposites as well.

Both orders agree on the in-plane directions too. For example the direction toward $a$ ends opposite to the return toward $b$ by either order. Reversal inverts the frame map. Label just one initial frame by three signed pairs of axes. On the transported frames, following distinct axes commutes and opposite steps invert. Therefore the orbit of that frame is an image of $\mathbb Z^3$. Forget the frame to obtain a map to $G$, onto by connectedness and locally bijective by the frame construction. This permits short periodic directions and global holonomy. It excludes an expanding sequence because every ball is the image of a grid ball and thus has at most cubic volume, whereas uniform edge expansion implies geometric growth until half-volume. A grid cover still needs a noncollapse test to infer three macroscopic dimensions.

The converse on the stated tori follows by listing the six signed coordinate steps. Four transverse leaves match their translates, the reverse and forward leaves are isolated, and square transports of all six agree. The candidate counts are two. Every arm participates.

## 4. Replacing an external destination check by binding

One implementation uses a portable four-particle packet with an auxiliary four-flavor degree of freedom on each participant. The work register travels in the *same* swaps. Its content is arbitrary. Distinguishing the packet spin from work is a supplied resource. No identity label on a moving spin is read.

Admit four singly occupied pockets to a common vacant fermionic orbital in fixed order, then split back. Allow only the current hop at each stage, with no other outlet. At step $j$ the old spins already occupy the antisymmetric $(j-1)$-particle sector. Adding a new spin is exterior multiplication. Its squared magnitude as an operator on this input is $j$ times the projection onto the $j$-particle antisymmetric subspace. This follows by writing the $j$ possible removed letters of a determinant as an orthonormal sum. The bright part eventually enters, the other part cannot advance. Thus the total completion effect is the rank-one determinant projector $P=|\Omega\rangle\langle\Omega|$ onto $\wedge^4\mathbb C^4$. Splitting reverses the bright isometry. Four independent hot spins give initial success $1/256$. Subsequent exact reassembly leaves the pure packet independent of all other spins, even if they have changed.

If three participants stay in the pockets and one is replaced by a different occupied spin, reassembly has exact probability $1/16$. Indeed the removed leg of the determinant is maximally entangled with a four-dimensional subspace of the other three. Replacing it by an independent arbitrary spin yields that overlap. More strongly the contraction between the original and final determinant after a swap of the fourth leg with an external spin is $I/4$ on that spin. The identity extends to arbitrary correlations with all further material. Permuting any retained legs changes at most the sign of the amplitude.

- **Return.** Exchange one pocket's spin into $c$, parking the displaced spin. Keep the three other pockets aside. The chosen four displacements now use ordinary races on the occupied graph, carrying the inserted participant with the work. Exchange the spin at the original $c$ back into the parked pocket and attempt reassembly. The marked place identifies the original claim, never a target along the route. If the participant returned, success is certain. Otherwise it is exactly $1/16$. Other graph spins can be arbitrarily correlated. This uses one component that actually travels, rather than two simultaneous copies of an unknown job.
- **Capacity.** At a linked pair, let two distinct actual common claimants $c,d$ receive the two remaining participants after $a,b$ receive the first two. Let another common claimant $e$ receive a transfer from $c$ (if $e=c$, no change). Pull the four original offered slots back into the pockets and require the same reassembly. If $e=d$, the internal permutation is harmless. If $e$ is a third distinct claimant, success is $1/16$. The two initiating seats, two issued transfers and the final possible replacement are task inputs. The law does not read or count a list of all alternatives. Any specified subset of three distinct claimants need only have positive probability of occurring in the three offers. Allow a trial to finish early if fewer distinct claimants were nominated.

Under both tests, all old occupations can be retained. For exact work accounting, insert and recover the pocket spin by exchanging only the auxiliary degree of freedom. During transport the same edge swaps carry both spin and work. For the additional transfer between two neighbors of $x$, three swaps with $x$ implement a transposition while restoring its center occupant. These assays do require temporary local marks, pockets, enabled stages, and an irreversible completion mechanism. The existence of a four-state token by itself does not impose either task.

## 5. From possible claims to actual losses

Here is a sufficient scheduling assumption and an explicit finite realization. It distinguishes exposure from scoring.

Have the active center repeatedly offer ordinary displacements and the two packet challenges. A positive probability of each adjacent displacement suffices. To propose a square, use a four-step neighboring walk, checking the four distinct visited sites and closure by temporary statuses. At each proposed $c$ obtain the witnesses independently by walks of length two from $c$ to the marked $a,b$ avoiding $x$. Restore temporary excursions before the active races. Permit visits to $z$ and reuse of the same intermediary, and test distinctness only of the requested arms. A failed *proposal* simply clears its marks. At proposals one may use a local competing cancellation transition to guarantee release even at a site with no enabled extension. Every finite eligible proposal then still has positive probability. Actual commitments have no such cancellation. These operations can be carried out with a bounded number of status roles and no direction table. For instance a probe can move as a status while carrying no spin. If the probe swaps occupied matter instead, retrace those swaps before making the commitment. During a loop the status at $c$ stays in place and cannot block or privilege any swap.

On any fixed finite connected graph, if a bad race is possible one can reach a first unsafe edge by a path of safe races from the current center. If all races are safe then each displacement is possible and one can reach any bad packet trial. The probability of following each specified finite history has a positive lower bound independent of work when the rate choices are autonomous and spin-insensitive outside binding. A bad packet trial then fails reassembly with probability $15/16$, even conditional on previous successes. Finiteness gives a common number of proposal opportunities $m$ and a uniform positive failure probability $\delta$ over all possible active sites within this graph. Thus continued service beyond $jm$ opportunities has probability at most $(1-\delta)^j$. An infinite run of canceled proposals without actual service has probability zero. There is no uniform-in-volume assertion about $\delta$.

If all four graph properties hold, each committed race and each reassembly succeeds with certainty, conditional on the initial packet. The active center performs infinitely many displacements and issues claims infinitely often on a fixed finite graph with the specified positive rates. A graph without a link triangle could still move indefinitely. It delivers none of the stated claims. Birth as the requirement that even one such transaction actually occur is essential. The physical packet alone does not make a triangular transaction necessary.

## 6. Adversaries and replay

Run `python3 transfer.py` in this folder. The program enumerates maximal matching outcomes and the induced transfers directly from adjacency. The denominator for loop counts includes only loops whose four directed races are all safe. No grid axes or supplied frame enter the transfer routine.

| Network | Unsafe directed races | Common claimants per linked pair | Moved claims on safe loops |
|---|---:|---:|---:|
| Cubic torus of side eight | 0 / 3072 | 2 | 0 / 24576 |
| Twisted 38-site graph | 0 / 228 | 2 | 1824 / 1824 |
| Product expander example | 672 / 672 | 2 or 4 | No safe loops |
| Glued expander example | 1116 / 1116 | 1 | No safe loops |
| Square torus of side eight | 0 / 256 | 0 | No claim can issue |
| Four-dimensional torus of side six | 0 / 10368 | 4 | 0 / 248832 |

For the twisted control join left $i$ to right $19+((i+s)\bmod19)$ for $s=0,1,2,4,7,12$. Along the square $0,19,7,26,0$ the claimant at $21$ travels to $17,19,0,20$. Every edge race is perfect in isolation. A regulator that probes only after each complete square finds the wrong fourth participant on every such trial. Reusing the same determinant, success over $n$ such trials has probability $16^{-n}$ given the initial packet. The product and glued examples use the D28 constructions. The failure of the product extends to the whole D28 family, because a base displacement has only three crossing pairs and a cube displacement has five. In the glued family each cross support is a two-by-two complete bipartite graph, leaving three isolated arms rather than one.

The full checks certify the conditional combinatorial mechanism. They do not derive the issue task, the bath, or the observer's preference for a particular old job.

## 7. A finite gap before taking the survival limit

The injectivity argument admits a finite version. Suppose R, Birth and Capacity hold and the charge $c$ is tested on a fixed oriented square. Keep all four races independent of the transported spins and of each other's matching choices. Write $Z=F_{xa}(c)$ and let $B$ denote the composition of the other three maps. Then
$$
 \Pr[B(Z)=c]\le \max_t\Pr[Z=t],
 \qquad
 \Pr[\text{rebind}]\le\tfrac1{16}+\tfrac{15}{16}\max_t\Pr[Z=t].
$$
Conditioning on $B$ gives the first inequality since $B$ is injective. Suppose every crossing rate is in $[l,h]$ for $0<l\le h$. Already $q\le6$ is known from R and Capacity. If the supported row of $c$ has two possible crossing edges, either can win first with probability at least $l/(25h)$. If that row has a single edge but a second row can use its far endpoint, then either competing edge can win first with at least the same probability. One choice gives $Z$ equal to the designated far endpoint and the other prevents that value. At the beginning of these races the central lock is disabled since $q\ge3$. Therefore a reassembly probability strictly above
$$
                         1-\frac{3l}{80h}
$$
on *each specified* claimant loop forces the fixed-row property of section 3. Every remaining step of the proof goes through. Once the edge maps are deterministic a wrongly transported claimant would give reassembly probability exactly $1/16$, again forbidden. At equal rates the sufficient threshold is $77/80$. This finite test does not require a nearly unit score averaged over all sites. A single exceptional site can occupy vanishing mass in that average.

## 8. Relation to alternative implementations

The graph proof uses Capacity only to obtain the upper bound $q\le6$. Any independent argument for $q\le6$ can replace this condition, including a four-particle stock consumed once per lateral crossing of a successful star move. For such a realization a fifth crossing must remain able to *commit* before the physical stock check. For example a positive-rate latch can start the transfer, after which a missing constituent blocks completion. If resource depletion disables a fifth contact without a prior commitment, a perfect matching of five may never get the chance to block the last relay, violating the premise used to infer R. The packet implementation in section 4 puts no cutoff on the number of lateral exchanges.

In a realization with orthogonal states for offered arm addresses, the final claimant can instead be required to release on its original waiting contact, after the very same four displacements. A moved address is then fatal with probability one. Replace $1/16$ by zero in the conditional test formula and use threshold $1-l/(25h)$. The physical address still needs an occupied record of the waiting contact and a reason it must be served. No assumption on other arm tests is needed.
