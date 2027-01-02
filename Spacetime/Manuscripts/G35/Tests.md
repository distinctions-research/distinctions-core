# One eventual comparison can force a symmetry

Gravity XXXV · 2 January 2027 · Conditional necessity and sharp finite tests

The origin of a useful protected qubit and the symmetry entailed by actually using it are different questions. Here one old qubit exists. The **successor** is only a finite physical state space with an uncontrolled law. We give it no tensor decomposition, decoder, aligned axes, reflection or conserved qubit. A single final comparison, applied whenever the physical return occurs, can certify an exact dynamical symmetry at every intermediate cut. It can do this even if nobody measures the intermediate cuts.

## 1. What counts as an attempt

At a recurrent cut let the still involved system have dimension D. Count all active addresses, ages, material, controls and occupied records needed to make the law stationary here. Include an escaping wave until its last possible feedback. The old qubit Q has a two-state reference, outside the interaction. Write the initial encoding as Kraus maps $V_j:Q\to\mathbb C^D$ with $\sum_j V_j^\dagger V_j=I$. This allows independent mixed, occupied partners. A full-rank occupied input supplies every vector in its support by linearity. A low-rank preparation tests only its explored part.

A single unchanged instrument continues with amplitudes $K_a:\mathbb C^D\to\mathbb C^D$ or returns to the actual comparison with amplitudes $L_b:\mathbb C^D\to Q'$, where the comparison identifies the output qubit with Q. Resolve any unexamined output into Kraus indices. Include any physical decoding in L. Require
$$
             \sum_a K_a^\dagger K_a+\sum_b L_b^\dagger L_b=I.
$$
Indices can represent inaccessible environments. They need no classical observer. Successful replacement, waiting and fallback can all occur inside K. Treat a fresh occupied input at every step as an additional resource if one is used. A finite returning pool belongs inside D.

A stopping event has to be physical. Paths which can still interfere must be summed *inside* the instrument. Never resolve a coherent sum into fictitious recorded histories. Different exit lengths below are exclusive events or orthogonal modes. A single final closed echo with no such stopping structure has to be modeled as one contact or with its actual extra machinery.

For a word w write $T_{wj}=K_wV_j$ including the empty word. Suppose arrival is almost sure on the initial Bell input. The terminal loss $\epsilon$ counts all exits, including the wrong ones. It is one minus the Bell overlap between the original reference and the physical output. Alternatively use a merger that accepts their designated Bell state and rejects its orthogonal complement. An absorbed failure, a dark sector, or never meeting is not a free herald of good behavior.

## 2. Exact return forces a matrix algebra

**Claim.** If $\epsilon=0$, the subspace S spanned by all columns of all $T_{wj}$ is isometric to $G\otimes Q$. In that representation every continuation acts on S as $B_a\otimes I_Q$. Every exit acts as $\ell_b\otimes I_Q$. In particular a common copy of every two-by-two unitary can be applied before or after any number of continuations with the same effect on the work. It may be nonlocal in the material. The order of actual arrivals, durations, geometry and recoil need not be fixed.

**Proof.** For any exit matrix M its Bell weight is $\|M\|_F^2/2$ before comparing, and its accepted weight is $|\mathrm{tr}\,M|^2/4$. Their difference is
$$
                  \tfrac12\left\|M-\tfrac{\mathrm{tr}\,M}{2} I\right\|_F^2.
$$
Thus every complete exit amplitude is scalar, including each suffix after each reachable prefix. Form the single future map
$$
           R\psi=\sum_{v,b}|v,b\rangle\otimes L_bK_v\psi.
$$
It is a contraction by the instrument equation. The positive deficit $I-R^\dagger R$ vanishes on every column of every $T_{wj}$. Indeed, the missing probability starting from a fixed prefix is bounded by the total missing probability, which is zero. Positivity extends this to the entire span. Hence R is an isometry on S. This proof works with a countably infinite exit list.

Every $RT_{wj}$ is $|g_{wj}\rangle\otimes I_Q$, so in particular
$$
                   T_{ui}^\dagger T_{wj}=\langle g_{ui}|g_{wj}\rangle I_Q .
$$
These cross terms are essential. Two independently correctable routes could require incompatible decoders on their overlap. Here they share one actual future. Set $G=\mathrm{span}\{g_{wj}\}$. Then $RS=G\otimes Q$, and continuation appends a letter to each prefix. The assignment $g_{wj}\mapsto g_{awj}$, with a denoting the last contact in multiplication order, respects linear dependencies because multiplication by $K_a$ is linear. The exit maps are given by the empty-suffix rows of R. This proves the claim.

Without the reference one can instead use the four original inputs $\pm X,\pm Z$ in separate trials and their corresponding output tests. Zero wrong probability implies each complete amplitude preserves both Z rays and both X rays. It must be scalar, including the possibility zero. These trials require genuinely complementary input preparations. Two unrelated classical labels would not suffice.

**Interpretation.** No new information about Q can remain in any permanently escaped records, even their joint phases. This follows also by keeping a coherent copy of the Kraus indices in the proof. A participant that will interact again might still be carrying part of Q. Blindness of a local probe during that interval needs a locality argument, or requires admitting the probe itself among the continuations that must pass. This is one distinction from G34's stronger in-collision privacy. Nothing here requires the physical generator to be reflection symmetric off S. The symmetry is forced on the reachable part of the actual continuation law.

If a completely independent replacement drawn from a full support can randomly apply any of a collection of operations and every possible return must pass, all their Kraus letters share the same protected matrix algebra. If their action on S has only scalar commuting operators, perfect service is impossible. A known error that can subsequently be undone from a record does not contradict this conclusion. Count the record in S.

## 3. A sharp finite horizon

Count n continuations **before** the exit. It suffices to check zero unnormalized terminal error through
$$
                                  n=D-1.
$$
Almost-sure arrival is a separate check. For one input ray s from the four above, span $K_wV_j|s\rangle$ up to length n. Starting from dimension at least one, this sequence grows strictly at each step until stable. A single plateau makes it invariant forever. At $D-1$ it has stabilized. If $\langle s^\perp|L_b$ annihilates the inspected vectors it annihilates the whole orbit. Apply this to each input ray. Equivalently an aggregate zero Bell loss through that length certifies the same fact. This is an algebraic horizon for exact probabilities, not a statistical guarantee from finitely many successful trials. Arrival can be tested by checking for a nonzero invariant subspace inside all exit kernels on S, or by computing the surviving weight of the finite continuation channel. For the first check, a positive surviving weight yields a nonzero stationary positive state by Cesàro averaging. Its support is such an invariant subspace. Conversely a dark invariant subspace is norm preserving under continuation, and its projection cannot decrease in expectation, so a reachable overlap gives positive survival.

**Sharp counterexample.** Set $q=D-1$, $0<r<1$. Split the material space as one state and q other states, writing vectors as $(x,v_0,\ldots,v_{q-1})$. Use just one continuation and one exit
$$
 K(x,v)=(rx,v_1,\ldots,v_{q-1},r^q e^{i\phi}v_0),\qquad
 L(x,v)=(\sqrt{1-r^2}\,x,\sqrt{1-r^{2q}}\,v_0).
$$
They satisfy the instrument equation exactly. The first logical input occupies the single state. The other occupies the normalized vector $(1,r,\ldots,r^{q-1})$ in the remaining space. Then
$$
           LK^nV=\sqrt{1-r^2}\,r^n\,
             \mathrm{diag}(1,e^{i\phi\lfloor n/q\rfloor}).
$$
All exit times and probabilities are blind to the sign. The first q exit opportunities pass perfectly. At $n=q$, $\phi=\pi$ reverses the answer on either X input. The total eventual Bell loss in that case is $r^{2q}/(1+r^{2q})$. Choosing $r^{2q}=1/2$ makes it one third at **every** D. This example is an abstract autonomous instrument with orthogonal exit modes. It is not a closed finite reservoir derivation. No interference from earlier exits is allowed back in.

## 4. What imperfect return controls

Let $\epsilon$ be the eventual Bell loss. For each prefix depth choose a probability $\mu_n$ on the depths inspected, with total one. Stack the weighted prefix maps horizontally as
$$
          M=[\sqrt{\mu_{|w|}}\,T_{wj}]_{w,j}.
$$
Do not weight again by word probabilities. The Kraus amplitudes already supply them. For each fixed depth the total defect after all suffixes is at most $\epsilon$, since this counts only actual exits after that depth. Consequently
$$
 RM=A\otimes I_2+B,\qquad
 \|B\|_F^2\le2\epsilon,\quad \|A\|_F^2\le1,
$$
where A takes half the trace of each two-by-two block in RM. In particular
$$
        \|M^\dagger M-A^\dagger A\otimes I_2\|
           \le 2\sqrt{2\epsilon}+2\epsilon
$$
in operator norm by expansion. The result holds for arbitrary mixtures of prefix depths without a factor growing with depth. It also holds for any subcollection of columns kept in whole logical pairs. If only four challenge errors are known, the mean wrong bit probability $e$ obeys $e\le\epsilon\le 2e$. Expand each exit matrix in the Pauli basis. X and Z errors see the Y coefficient twice between them and the other two nonidentity coefficients once each.

For an explicit approximately invariant factor, choose m prefix pairs whose corresponding columns in A have smallest singular value $s>\sqrt{2\epsilon}$. Restrict M and A to these pairs. Put $P=(A^\dagger A)^{-1/2}$ and $F=M(P\otimes I_2)$. Then RF differs in norm by at most $a=\sqrt{2\epsilon}/s<1$ from the isometry $AP\otimes I_2$. Since R preserves norms on S, F has singular values in $[1-a,1+a]$, and its polar isometry J obeys $\|F-J\|\le a$. For any fitted m-dimensional continuation C one has
$$
 \|K_aJ-J(C\otimes I_2)\|
    \le \|K_aF-F(C\otimes I_2)\|+a(1+\|C\|).
$$
Here the index on K denotes the chosen letter. The first term tests whether the selected columns actually carry their successors. It must be checked, not dropped. A very rare occupied sector can have arbitrary behavior even at tiny aggregate loss. No dimension-free worst-case protection on that sector follows.

## 5. A fully occupied start can pin the original slot

Here the cut is physically the same each time. Write the *original* material coordinates as $\mathbb C^h\otimes Q$, with every state of the other material represented by the initial support. Thus $V_j=\sqrt{p_j}|j\rangle\otimes I_Q$ in a suitable material basis, all $p_j>0$. Exact service now fixes the protected factor in the original coordinates. Apply the cross terms in section 2 to the empty prefix and a single step. Every block $\langle i|K_a|j\rangle$ must be scalar. Hence
$$
                   K_a=B_a\otimes I_Q,\qquad L_b=\ell_b\otimes I_Q .
$$
No continuation can have moved the old job away from its fixed physical slot at a cut. The final exit can do so. A moving cut, an initially restricted age, a guaranteed approach direction, a selected subspace, or a record still correlated with the initial state can change the conclusion. High entropy in a few local marginals is far weaker than full support of the whole remaining assembly. The argument also leaves open temporary swaps inside a single unresolved contact.

**Quantitative version with arbitrary occupations.** Let the initial state including the Bell half be $\rho=\tau\otimes I_2/2$, even for a singular material density $\tau$. Form
$$
 \rho_n=\sum_{|w|=n}K_w\rho K_w^\dagger,\qquad W_n=\mathrm{tr}\,\rho_n.
$$
Let $F_n$ be the reference Bell overlap of the *original slot* conditional on still continuing after n steps, before decoding. If $\rho_n\le\kappa_n\rho$, then
$$
                    W_n(1-F_n)\ \le\ (1+\sqrt{\kappa_n})^2\epsilon.                 \tag{1}
$$
This is an all-time bound without an independent error assumption. For tracial material $\tau=I_h/h$ take $\kappa_n=\|\sum_{|w|=n} K_w K_w^\dagger\|$. If $\sum_a K_aK_a^\dagger\le I$ then $\kappa_n\le1$ by iteration. Compression into a rare subset can increase the factor. Even a cold start is constrained whenever the full physical support recurs at a cut.

**Proof.** For a rectangular map M between spaces each with a designated qubit, let $[P,M]$ mean its output Pauli times M minus M times the input Pauli. Expand each two-by-two block in the Pauli basis, in an input material basis diagonalizing $\tau$. For $P=X,Y,Z$, the sum
$$
           \frac18\sum_P\|[P,M]\sqrt\rho\|_F^2
$$
is exactly the unnormalized Bell loss of M, because each nonidentity coefficient anticommutes with two Paulis. Use this identity for $M=K_w,R,RK_w$. Summed over the words of length n, the losses of $RK_w$ count only exits at or after depth n. Their sum is at most $\epsilon$. Now
$$
                  R[P,K_w]=[P,RK_w]-[P,R]K_w.
$$
On the right the word-summed squared norms of the last terms weighted on the input by $\sqrt\rho$ involve $\rho_n$, hence are bounded by $\kappa_n$ times the corresponding squared norms for R weighted by $\sqrt\rho$. On the left R preserves norms, since each $K_w\sqrt\rho$ lands inside $\mathrm{supp}\,\rho$ by domination, and the latter is closed under the three Paulis and contained in S. Take the triangle inequality over all words and Paulis to get (1).

A version without domination uses $\rho_n\le\kappa_n\rho+Y$ for any $Y\ge0$. Extend R from S to an isometry on the full space by adding spare output rows in the proof. The physical maps on the explored sector stay unchanged. Using $\|[P,R]\|\le2$ gives
$$
  \sqrt{W_n(1-F_n)}\le\sqrt\epsilon+\sqrt{\kappa_n\epsilon+\tfrac32\mathrm{tr}\,Y}.
$$
For example take the positive part of $\rho_n-\kappa_n\rho$ for Y. Exact relocation with small loss therefore needs a physical distinction between the reached state and the occupied start.

At exactly zero loss there is a stronger support test. Write $P_0=\mathrm{supp}(\tau)\otimes I_Q$ for the initial support projector. The cross terms with an empty prefix give
$P_0K_w P_0=B_w\otimes I_Q$
on that support for every word. The entire component landing back there retains the original-slot qubit, so
$$
             W_n(1-F_n)\le\mathrm{tr}[(I-P_0)\rho_n].
$$
If a fully displaced job has $F_n=1/4$, at least three quarters of its continuing weight has to be outside the starting support. The projector is on the whole material space and can depend on correlations. No observer needs to measure it.

A genuine clean relocation to another slot, leaving the old one independent of its reference on that cut, gives $F_n=1/4$ if the reference is still maximally mixed. For tracial material in the subunital case the eventual Bell loss is then at least $3W_n/16$. This applies to the entire indicated continuing ensemble. For a subset of physically recorded words, the same argument works by restricting both word sums.

**The three-quarter cost is sharp.** One Bell bond and no orthogonal age marker suffice for an abstract control. In material order B,C,A start with
$$
               T_0|\psi\rangle=|\Phi^+\rangle_{BC}|\psi\rangle_A,
       \qquad T_1=\mathrm{SWAP}_{AB}T_0 .
$$
Then $T_0^\dagger T_1=I_2/2$ by direct contraction. A common exit isometry J exists with
$$
                  JT_j|\psi\rangle=|g_j\rangle|\psi\rangle,
                  \qquad \langle g_0|g_1\rangle=1/2.
$$
Indeed take $g_0=(1,0)$, $g_1=(1/2,\sqrt3/2)$. The input and output Gram matrices agree, and the isometry extends using two more material output states. The unchanged instrument has
$K=r\,\mathrm{SWAP}_{AB}$ and exit amplitude $\sqrt{1-r^2}J$ for $0<r<1$, with its output material resolved as Kraus indices. Arrival is geometric and all arrivals pass. Every odd continuing cut places the job entirely on B with A maximally mixed and independent of the reference. The probability still in the old support $T_0T_0^\dagger$ on that cut is exactly $1/4$. The two supports overlap in this probabilistic sense even though their intersection as linear spaces is zero.

Both B and C were locally tracial at launch. Their **joint** occupied state supplies the distinction needed to evade full-support pinning. The common decoder does not need to identify which slot held the job. A separate device given just the two possible exit records with equal priors could distinguish them with success only $(2+\sqrt3)/4$, obtained by projecting onto the signs of the difference of their rank-one projectors. This control supplies the Bell bond, an exit mode and a common isometry. It does not explain their assembly, or protect an independent unknown job previously held by B.

**Inverting the example forces the bond.** Suppose A and B are physical qubits, C includes everything else still active, and some continuing word acts on the starting support as
$$
                 K_w=\alpha I+\beta\,\mathrm{SWAP}_{AB},\qquad \beta\ne0,
$$
leaving C untouched. This includes a bare swap with nonzero amplitude or any nontrivial partial exchange. Let the independent starting material state $\tau_{BC}$ be unspecified, and choose an orthonormal support basis $s_i$. Apply the exact cross terms of section 2 to the empty prefix and that word, subtract the identity term and divide by $\beta$. Inserting the swap matrix gives
$$
                   \mathrm{tr}_C |s_j\rangle\langle s_i|
                       =\delta_{ij} I_B/2 .
$$
Indeed the left side must be scalar on the two-dimensional slot and its trace is $\delta_{ij}$. The vectors $\sqrt{2}\langle b|s_i\rangle_C$ for all b and i are therefore orthonormal. Relabel them by $|b\rangle_{C_1}|i\rangle_{C_2}$ on their span, using only an isometry on C. In these coordinates
$$
                 \tau_{BC}=|\Phi^+\rangle\langle\Phi^+|_{BC_1}\otimes\tau_{C_2}.
$$
Thus the Bell bond is **necessary** for this kind of continuing exchange. It can be delocalized in C. The rank of the occupied state is at most $\lfloor\dim(C)/2\rfloor$, so the entropy deficit from tracial BC is at least two bits. Equivalently, a partial exchange cannot exploit a merely classically randomized or uncorrelated B in this setting. Conversely, the common exit above works with arbitrary extra material tensored onto the bond and with powers of a fixed unitary partial swap in place of the full swap, since these preserve the same two-copy span and act only on the material factor there. The requirement is conditional on the continuing exchange leaving C untouched. A simultaneous change to an age or motion record can evade it. The argument determines what has to be present at this start, without deriving how it was formed.

**Sharp universal coefficient.** The factor four at $\kappa_1=1$ cannot be lowered uniformly. Use h initially tracial ages $0,\ldots,h-1$. At age zero exit with $U_0$, and otherwise shift $j\to j-1$ with $U_{j-1}^\dagger U_j$, where $U_j=\exp[i(-1)^j\theta Z]$. This one stationary instrument has eventual unitary $U_j$ for initial age j. Thus $\epsilon=\sin^2\theta$ and $W_1(1-F_1)=(1-1/h)\sin^2(2\theta)$. Their ratio approaches four for large h and small nonzero angle. The age and exit modes are physical resources in this control.

## 6. Waiting converts this into a spectral test

Take one genuinely uncontrolled interval between interactions governed by a fixed finite Hamiltonian H, with $\hbar=1$. Include in it *all* correlated clocks used by the later test. Let the input be an arbitrary channel $\mathcal V$ from the old qubit, independent of the duration. At the end the same physical tests of X and Z must work, including any subsequent fixed channel. An extra label of the duration is excluded. This is an assumption about a real interval, not a claim that the previous instrument has this Hamiltonian. The test needs all attempts, with a loss rule for misses. It cannot condition on a narrow window of successful arrivals and call the wait uncontrolled.

If the four mean errors vanish over an open interval with positive density, every occupied energy has multiplicity at least two. For instance, for each ray s and each Kraus preparation V, its wrong-effect square root annihilates $e^{-iHt}V|s\rangle$. Finite Fourier independence implies it annihilates each $P_E V|s\rangle$ separately. The two correct-effect labels have orthogonal supports. Thus both Z and X off-diagonals of $V_i^\dagger P_E V_j$ vanish for all i,j, so these matrices are scalar. This gives the same protected multiplicity on the explored energy spaces. A common future channel followed by a Bell comparison gives the same conclusion. A single special dwell time could instead hide an exact echo.

Here is a finite-window quantitative test independent of D. Let $\Delta>0$, and let w be the total probability in simple eigenvectors whose energies are separated by at least $\Delta$ from *every other* eigenvector, on $\mathcal V(I_2/2)$. Degenerate levels do not count. Write e for the mean wrong bit probability of the four challenges under uniformly unknown $t\in[0,T]$. For any integer $m\ge1$ and $0<\alpha<1$, put $b=(1-\alpha)T\Delta/(4m)$. Then
$$
 \boxed{\frac{2-\sqrt2}{4}\,w\ \le\ \frac e\alpha
              +\frac{3\sqrt m}{2(2m-1)b^{2m-1}}.}
$$
For eventual Bell loss under one common decoding channel, **replace the left side by $w/2$** and e by the uniform Bell loss. This is stronger when a common physical merger really exists.

To prove it, convolve the uniform distribution on the centered middle interval of length $\alpha T$ with the normalized even density proportional to
$$
                         \mathrm{sinc}^{2m}(t\Delta/(2m)),
                 \qquad\mathrm{sinc}(x)=\sin(x)/x .
$$
Its Fourier transform vanishes for frequency differences of magnitude at least $\Delta$, because sinc is the transform of a uniform interval and the convolution of $2m$ such intervals has that support and vanishes at the endpoints. Hence under this *comparison distribution* each isolated level contributes just a preparation probability and a fixed state, separated from everything else. For one level its input effect can be written $u(I+\vec v\cdot\vec\sigma)$, with $|\vec v|\le1$. Its average correct contribution is at most $u[1/2+(|v_X|+|v_Z|)/4]\le u(2+\sqrt2)/4$, even when the question basis is supplied. The remaining sector can be fully correct. For the Bell version, the isolated part gives separable states across the reference and decoded job, each with overlap at most half its weight.

The comparison density is bounded by $1/(\alpha T)$. Outside the physical interval its mass is at most the tail of normalized $\mathrm{sinc}^{2m}x$ beyond $|x|=b$. The unnormalized tail is at most $2/[(2m-1)b^{2m-1}]$, and the integral is at least $4/(3\sqrt m)$ by integrating on $|x|\le1/\sqrt m$, where $(1-x^2/6)^{2m}\ge2/3$. Bounding outside errors by one completes the proof. The comparison outside the interval is mathematical, using the continuation of the same unitary function. It adds no physical trials or negative-time operations.

At $T\Delta=100$, $\alpha=1/2$, $m=6$, and mean error 0.001, w must be below 0.015 for the bit tests or 0.0043 for Bell. For a fixed resolved spectrum take $T\to\infty$ with $\alpha\to1$ slowly and m growing proportionally to $(1-\alpha)T\Delta/8$. The limiting constants are sharp. A two-state simple spectrum along the Bloch axis $(X+Z)/\sqrt2$ can answer either bit question by its energy sign with mean error $(2-\sqrt2)/4$. The same fully dephased qubit has Bell loss 1/2.

This argument requires neither a specified spatial geometry nor a common propagation speed. It establishes a need for unresolved or degenerate **joint** sectors when actual service is demonstrated. It cannot assign their origin to the bare receiver, infer any rest-energy versus inertia law, or guarantee that the system ever forms or returns. A recurring, occupied observer can itself serve as the additional phase reference.

## Replay

Run `python3 tests.py` with Python 3 and NumPy. It checks the sharp horizon family, an occupied disordered example in scrambled coordinates, the weighted error bounds, and the waiting estimates. The examples exercise the algebra. They do not certify a microscopic force law.
