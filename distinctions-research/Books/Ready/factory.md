# A finite observer assembled during its first experiment

Technical supplement · Finite Systems · 29 December 2026

An observer can replace every cell of its working register as it measures a phase. How many of the retired cells can be returned ready for another experiment? There is a sharp change in the answer when a little evidence about each path escapes the repair operation.

The construction below separates an optimal dimension calculation, an explicit streaming repair, and a local implementation. The optimal dimension allows an arbitrary reversible decoder. The streaming construction attains the logarithmic storage threshold. The local implementation also pays for its controls and takes longer. The apparatus is a travelling configuration of identical cells. Its rule, the initial seed and the supply of ordered cells are assumptions.

## 1. The service and its reservoir

One finite line contains the following resources.

* Each site has a possible signal qubit, a possible hidden partner, and finitely many work tracks. Initially both members of every new pair are ready. Sites share a local rule.
* A moving head and a packet of work cells carry the construction. Their initial state specifies a size, a return tolerance, a program, and numerical constants used for steering. There are no separately prepared coherent probes.
* An allowed local encounter applies an unknown but repeated phase $e^{i\theta}$ on one of two alternatives. During that encounter a mark can leak to the partner. Only the signal enters the repair procedure. The partners are inside the reservoir. They remain inaccessible to the forward repair, and their physical capacity is charged separately.

Split an occupied rail in the real basis and pass the second arm through the encounter. The signal and partner become

\[
 |\Psi_\theta\rangle=\frac{|0\rangle |e_0\rangle+
 e^{i\theta}|1\rangle |e_1\rangle}{\sqrt 2},
 \quad \langle e_0|e_1\rangle=\nu\in[0,1].
\]

One explicit implementation starts the partner in $|0\rangle$ and applies a real rotation controlled by the second arm with cosine $\nu$. A fixed phase of the overlap can instead be absorbed into $\theta$. Independent fresh partners and the same encounter give the accessible input

\[
 \rho_\theta^{\otimes N},\qquad
 \rho_\theta=\tfrac12\begin{pmatrix}1&\nu e^{-i\theta}\\
 \nu e^{i\theta}&1\end{pmatrix},
 \qquad q=(1-\nu)/2.
\]

A real rotation through $-\pi/4$ converts each arm pair to signs. A minus has probability $p=(1-\nu\cos\theta)/2$. There is no need to write $N$ independent sign records. The streaming device will produce their total in a single register with the ideal binomial law before overflow. It can operate the next switch according to the majority. When $\nu\cos\theta\ne0$ the error probability is at most

\[
 (2\sqrt{p(1-p)})^N\le e^{-N\nu^2\cos^2\theta/2}.
\]

This follows by the exponential moment bound at the midpoint of the two frequencies. A tie can be charged as an error. The phase is relative to the repeated local arm convention. It need not be known to the head. This experiment reads a cosine and has a conjugation ambiguity.

The word **clean** means that on the successful sector all returned accessible cells are in a specified pure configuration. Let $D$ be the dimension allowed for everything else accessible, including any discarded accessible waste. For the optimal dimension calculation the decoder is a fixed isometry independent of $\theta$. It has no further uses of the unknown phase and no access to the partners. A terminal effect tests the clean configuration. We demand probability at least $1-\epsilon$ uniformly. A failed run can leave arbitrarily dirty cells. No new reservoir is supplied on failure.

## 2. Exact price of returning the cells

**Theorem 1.** Put

\[
 T_N=\frac1{2\pi}\int_0^{2\pi}\rho_\theta^{\otimes N}\,d\theta,
 \qquad
 S_D=\sum_{j=1}^D\lambda_j^\downarrow(T_N).
\]

The best worst-phase success with retained dimension $D$ is exactly $S_D$. In the computational basis,

\[
 (T_N)_{xy}=2^{-N}{\boldsymbol 1}_{|x|=|y|}
 \nu^{d_{\rm H}(x,y)}.
\]

**Proof.** Pulling back the clean projection through an isometry gives an effect of trace at most $D$. Its uniform average cannot exceed $S_D$ by diagonalization. The twirl commutes with total Hamming weight. Choose the leading eigenvectors within individual weight blocks, breaking ties accordingly. Their projection commutes with the unknown phase rotation and thus has success $S_D$ at every phase. Extend an orthonormal basis change to map these vectors to clean cells and $D$ labels. Additional failure space is permitted. The matrix formula follows by integrating the phase on each entry. ∎

The pullback proof permits arbitrary rearrangement, coherent coding, internal feedback and a decoder that knows $\nu$. It charges every accessible record of the feedback. The theorem optimizes the return test alone. Extra readout requirements may cost more.

There is a useful service guarantee even for the smaller code. Write $P$ for the successful projection on the input. If $S_D\ge1-\epsilon$, the normalized projected state is within trace distance $\sqrt\epsilon$ of the original for every phase. Indeed project a purification. Its inner product with the resulting normalized vector is $\sqrt{S_D}$ and partial trace cannot increase trace distance. Thus on success a binary experiment chosen *after* compression, even a collective one, can be answered to additive probability error $\sqrt\epsilon$. Transport its effect $E$ as $PEP$ into the retained space. A single clean output bit suffices for the isometry $v\mapsto\sqrt{PEP}\,v\otimes|1\rangle+\sqrt{P-PEP}\,v\otimes|0\rangle$ there. This guarantees one test with no promised recovery after it. It does not retain the missing partners or arbitrary past classical outcomes. This argument establishes logical availability. The local cost of executing a general requested test is extra.

At $\nu=1$ there is one nonzero eigenvalue $2^{-N}\binom Nk$ per weight $k$. Exact return needs $N+1$ labels. At constant $0<\epsilon<1$, $\Theta_\epsilon(\sqrt N)$ labels suffice and are necessary by the central binomial estimate and the variance bound. For every $\nu<1$ full rank already forces $2^N$ labels at zero error. If $\nu=0$, $S_D=D/2^N$ for $D\le 2^N$.

**A finite robust threshold.** Let $B_\epsilon$ be the fewest Bernoulli$(q)$ words of length $N$ whose combined probability is at least $1-\epsilon$. Let $D_\epsilon$ be the minimum retained dimension in Theorem 1. Then

\[
 B_\epsilon\le D_\epsilon\le (N+1) B_\epsilon .
\]

The lower bound uses one phase and its product spectrum. For the upper bound project each of those product eigenvectors at phase zero onto the $N+1$ weights. Their span contains their entire phase orbits. This single code works for all phases.

For fixed $0<\epsilon<1$, along arbitrary sequences of visibilities,

\[
 \boxed{\log_2 D_\epsilon=O(\log N)
 \quad\Longleftrightarrow\quad Nq=O(1).}
\]

If $\mu=Nq$ is bounded, a constant upper cutoff on the number of rare letters suffices by Markov's inequality. Conversely, along any subsequence with $\mu\to\infty$, fewer than $\mu/2$ rare letters have probability at most $4/\mu$ by Chebyshev. Each word in the complement has probability at most $q^{\mu/2}$. Thus

\[
 \log_2 D_\epsilon\ge
 \tfrac\mu2\log_2(N/\mu)+\log_2(1-\epsilon-4/\mu).
\]

For $\mu\le\sqrt N$ use $\log_2(N/\mu)\ge\frac12\log_2 N$. For $\mu>\sqrt N$ use $q\le 1/2$. This proves the converse. For fixed $0<q\le1/2$ the exponential rate is the binary entropy $h_2(q)$ by concentration of the sum of single-letter surprisals and the preceding two-sided bound.

A mixed catalyst initially independent of the input and returned with exactly its original marginal cannot beat the entropy lower bound $\log_2 D\ge N h_2(q)$ for certain clean return. Entropy is invariant under the isometry, and subadditivity permits subtracting the catalyst entropy even if correlations are left. The finite-error rank formula above assumes a pure ready workspace. Arbitrarily large approximately returned mixed catalysts require an additional accounting rule.

## 3. A repair that retires each signal after one encounter

A direct algorithm gives the count and the reusable cells together. The internal register holds the number $k$ of minus labels, a lower-branch count $r$ and a list of lower-branch positions. These are coherent labels until read. At step $j$ add the incoming sign bit to $k$. Conditional on the resulting $k$ and old $r$, transform the incoming bit by

\[
 \begin{pmatrix}a&b\\-b&a\end{pmatrix},
 \qquad
 a^2=\frac{j-r-k}{j-2r},\qquad b^2=\frac{k-r}{j-2r},
 \qquad a,b\ge0.
\]

For output 1 append position $j$ to the list and increment $r$. Output 0 leaves both unchanged. At endpoints with only one valid input the formula puts it entirely in the upper output. Each transition is a real orthogonal basis change on the valid space. The count $k$ is unchanged by the rotation. Reading it yields the sign-count distribution, even though which sample contributed which sign has never been recorded.

**Why the lower events are rare.** After $n$ steps the allowed count interval for list length $r$ is $r\le k\le n-r$. Each list carries one copy of a symmetric spin space of length $m=n-2r$. An identical matrix $A$ acting on all input qubits acts on this summand as

\[
 (\det A)^r\,\mathrm{Sym}^{m}(A).
\]

To verify the decomposition, identify a symmetric length-$l$ vector with its coefficients on normalized uniform weight vectors. Including the next qubit, the length-$l+1$ uniform weight vector has amplitudes $\sqrt{(l+1-t)/(l+1)}$ and $\sqrt{t/(l+1)}$ according to the last bit at total weight $t$. These are the first row above with $l=j-1-2r$, $t=k-r$. The orthogonal row is obtained by adjoining the antisymmetric pair $|01\rangle-|10\rangle$ to a length-$l-1$ uniform vector and symmetrizing the first $l$ factors. At weight $t$ its two coefficients before normalization are $-\sqrt{t/l}$ and $\sqrt{(l+1-t)/l}$, so normalization is independent of $t$. The pair acquires the factor $\det A$ and symmetrization commutes with $A^{\otimes j}$ on the relevant factors. This proves the stated rule inductively.

At each total weight the list multiplicities sum to the binomial dimension. Subtracting at successive weights up to $n/2$ gives

\[
 g(n,r)=\binom nr-\binom n{r-1}.
\]

Use zero for a negative lower index. Diagonalize the signal in its own eigenbasis. The distribution of $r$ is unchanged by this common rotation, and every component with $i$ rare eigenletters has $r\le i$. Since $r$ never decreases, a first overflow at $r=K+1$ has probability at most $\Pr(\mathrm{Bin}(N,q)>K)$. The algorithm needs no eigenbasis information.

Applying the same decomposition to the twirl gives an efficient spectrum for Theorem 1. For $r=0,\ldots,\lfloor N/2\rfloor$, $m=N-2r$, and $t=0,\ldots,m$, include

\[
 [q(1-q)]^r 2^{-m}
 \sum_{l=0}^{\min(t,m-t)}\binom tl\binom{m-t}l\nu^{2l}
\]

with multiplicity $g(N,r)$. Use $0^0=1$. The uniform weight diagonal entry counts replacements of $l$ ones and $l$ zeros. The twirl removes the other entries within each list.

**A staircase at the transition.** If $Nq\to\lambda<\infty$ and $K$ satisfies
\[
 \Pr(\operatorname{Poisson}(\lambda)<K)<1-\epsilon<
 \Pr(\operatorname{Poisson}(\lambda)\le K),
\]
then the exact return optimum obeys
\[
 \boxed{\log_2 D_\epsilon=(K+\tfrac12)\log_2 N+O(1).}
\]
Indeed the total mass at fixed lower count $r$ is
\[
 g(N,r)[q(1-q)]^r\sum_{i=0}^{N-2r}q^i(1-q)^{N-2r-i}
 \longrightarrow e^{-\lambda}\lambda^r/r!.
\]
Use the spin rule in the eigenbasis to take the trace. For $r=K$ each twirl eigenvalue is at most $q^K2^{-m}\binom mt=O(N^{-K-1/2})$, by putting $\nu=1$ in the inner sum and using the central binomial bound. For $r>K$ use $q^r=O(N^{-K-1})$. The required fixed excess over the mass at $r<K$ proves the lower bound by counting eigenvalues. For the upper bound retain $r\le K$ and $|k-N/2|\le C\sqrt N$ in the original arm basis. Here $k$ denotes weight in that basis, with $k=t+r$. Its unconditioned distribution is fair binomial, so a large fixed $C$ suffices. The number of lists through $K$ is $\binom NK$ and each contributes $O(\sqrt N)$ positions in this window. This statement concerns the return test. It does not charge a full exact sign-count display. At equality with a Poisson cumulative probability, the finite formula still applies and the strict-gap argument need not.

**Erasing the processed signal reversibly.** Store the list $i_1<\dots<i_r$ through the integer

\[
 L=\sum_{a=1}^r\binom{i_a-1}{a},\qquad 0\le L<\binom jr .
\]

The bound follows by induction using Pascal's rule. At a fixed new $r>0$, appending the current site is equivalent to $L\ge\binom{j-1}r$. Hence the outgoing bit can be cleared by a reversible comparison with the updated registers. On overflow set a separate halt index to $j$, retain the previous list and clear the bit using that index. Generate the remaining samples on the same timetable, bypassing only their compression on this branch. The unused inputs then remain as waste in the failed sector. A prior halt index is strictly smaller than $j$, so these transitions are injective. Valid subspaces may be extended by reversible gates, for instance by toggling between the two halt labels conditional on the fresh lower bit before clearing it.

For $K\le N/2$, the retained data require at most

\[
 \lceil\log_2\binom NK\rceil+O(\log N)
\]

bits. For constant $K$ one can equally store the positions themselves, avoiding large-integer arithmetic. The overflow probability also bounds the change in classical count statistics if failure is declared separately. One can compare the ideal unrestricted circuit and the truncated one by projecting on the first forbidden event, since later branches never merge distinct lists. No prescription for what happens to unsuccessful hardware has been hidden in the successful-sector bound.

## 4. Assembling the rotating instrument from a fixed rule

Here is one local realization in the logarithmic regime. It deliberately spends many steps to keep the rule and storage simple. We assume fresh product cells, a nearest-neighbour line, and one localized packet whose state describes the experiment. The hardware alphabet is independent of $N$. It permits conditional reversible bit operations, a real rotation $R(\beta)$ through $\beta=2\pi(\sqrt2-1)$ and its inverse, and the local encounter. A controlled real rotation means a fixed small transition matrix conditioned on an adjacent bit. There is no supplied family of $j$-dependent gates.

Fix a constant overflow cutoff $K$ and an additional implementation error $0<\xi<1$. Use a bounded number depending on $K$ of registers of width $w=O(\log(N/\xi))$. The head first expands the marked initial packet into these registers, by moving delimiters through the requisite number of initially empty sites, and initializes its counters. The packet includes its own width delimiters and steering constants. Its size including the work area is $O_K(w)$ cells. The positions of the $K$ possible lower events replace the compressed integer above. Reversible comparison, conditional copying into a blank list slot and the test of whether the last position equals $j$ implement the list update. A scan through all possible $(j,k,r)$ values controls the real rotations. Inactive controls still take the same time. At the end of a step the signal slot is blank on success. Slide the entire packet one site onto fresh support by adjacent swaps from the leading end backwards. After one packet width every original packet site has been replaced. A corruption of a blank site or a logical error in the packet is outside this replacement guarantee.

### A uniform finite steering program

To see that the hidden cost of the rotation table is small, put $\delta=\xi/(10N)$. For each active target angle in a plane it suffices to approximate its unit vector within $\delta$. The operator norm distance of real rotations equals this vector distance. There are at most three intended rotations per sample including preparation and recombination. Synthesis before and after the encounter uses the same rule.

For $\alpha=\sqrt2-1$ there are coprime $p,d$ with $100/\delta\le d\le 300/\delta$ and $|\alpha-p/d|<1/d^2$. Indeed take the fractions $0/1,1/2,2/5,\ldots$ whose numerators and denominators obey $a_{l+1}=2a_l+a_{l-1}$. Their adjacent determinant has magnitude one, and the fixed point of $x\mapsto1/(2+x)$ lies strictly between consecutive terms. The first crossing of $100/\delta$ suffices. The $d$ candidate powers of $R(\beta)$ then come within $3\pi/d$ of every direction.

For clarity, a reversible integer search can implement this synthesis with the stated workspace.

1. Put $a=\tan(\beta/2)$ and $b=\sin\beta$. The three shears $x\gets x-ay$, $y\gets y+bx$, $x\gets x-ay$ compose to $R(\beta)$. The packet holds these two constants rounded on a grid of spacing $1/Q$, with $Q$ a power of two. Start at integer vector $(Q,0)$ and round each shear increment, using a fixed tie convention. Subtracting that same increment undoes the shear exactly.
2. At a starting vector of length at most $2Q$, the normalized one-step error is at most $100/Q$. To check this, $|a|<4$, $|b|<1$, so the successive individual errors from constant rounding and integer rounding are bounded by $2/Q,7/Q,8/Q$ on that scale. The last two shears amplify the first error by at most a factor ten and the last amplifies the second by at most five. Relative to the exact rotation the step errors therefore add under iteration. Take $Q\ge 2000d/\delta$. This also justifies the starting norm bound by induction. A fixed number of guard bits suffices even on intermediate vectors.
3. For each target use the first candidate passing a distance test at $\delta/2$. Compute the target coordinates to accuracy $\delta/50$ by integer square roots of scaled rational numbers. A scan through the possible integer roots, testing the two inequalities that define the floor, suffices. Signed integer products can use a double-width temporary register, filled by controlled additions and cleared by their inverses. Thus all work registers have width $O(w)$. The grid errors above leave a strict margin for existence and for the final $\delta$ bound. A first-hit label initially empty can be updated by transposing the empty label and the current index only on a passing test. Before visiting an index, that index is never stored. Undo the search after application.
4. Sweep the candidate exponents with a counter, applying the fixed rotation while that counter is below the chosen exponent. For each classical target the application is also controlled by equality to the data labels. The target labels stay fixed during this entire scan, so the error per multiplexed rotation is the maximum over labels. At one-dimensional endpoints implement the exact identity or signed permutation to avoid leakage into nonexistent labels. The constants for the two fixed splitters can be generated by the same search.

All loops in this prescription can use fixed lengths determined by the size and precision. In particular the expensive search to steer the signal never needs a path through the machine selected by the sign. There are polynomially many elementary operations in $N/\xi$ for fixed $K$. The bounds count the two rounded constants as part of the seed. They depend on an available reference coupling and the requested accuracy, and contain no samples of the unknown phase.

The telescoping bound for a product of norm-one gates gives joint vector error below $\xi$ on all initially valid inputs. Equivalently, in a comparison with the ideal circuit at every step one needs the local error estimate only on the ideal trajectory. The probability of failing clean return is at most the binomial tail plus $\xi$. At fixed target error and bounded $Nq$, choose a fixed $K$ first and a fixed small $\xi$ second.

### The autonomous schedule

For specificity, the elementary local rule may be implemented as a reversible scan head with a finite internal state. Store separate data and schedule tracks. A head state denotes a particular scan and direction. It advances one cell while its scan delimiter is absent. At the delimiter it changes to a new scan state. Use distinct entry and exit markers for a sweep, so the predecessor of a state at the entry differs from an interior predecessor. Gate names and the finitely many track names are part of the state. Arithmetic is performed by such sweeps. A bit used as a distant control can be copied by XOR into a spare head bit, transported, used as a control, and cleared by repeating the trip before that bit is changed. Moving a target next to another target and undoing the swaps has the usual linear overhead.

For a scheduled loop use a separate counter from zero to its endpoint. The body-entry state at zero has a predecessor in the entering scan, whereas a positive value comes from the increment scan. An increment can sweep low to high, flipping digits up to and including the first zero. On an inverse sweep the first one among the changed digits identifies that transition. These cases use separate sweep states and are locally invertible. At the endpoint, exit by a distinct state and undo or subtract the known final counter. A fixed nesting depth of sweeps, counted loops and reversals suffices for the preceding algorithms. Larger circuit sizes are generated by the counters. Data conditionals are controlled unitary actions on tracks. They do not control the schedule. All boundary and program marks are charged in the packet. Equivalently, these are local transition templates for a machine whose schedule configuration has one legal predecessor and one legal successor except at its two ends. The finite alphabet includes the fixed scan program. This is a construction at the level of a reversible machine, with no specific minimal alphabet claimed.

A deterministic completed schedule cannot repeat an earlier complete schedule configuration before stopping. The packet has room for $O(\log T)$ additional schedule bits if the number of microscopic moves is $T$. A direct spatial expansion into $T$ separately programmed gates is unnecessary.

## 5. Static dynamics and the read window

For each allowed adjacent rewrite of the schedule put the hopping term $g\,|\mathrm{next}\rangle\langle\mathrm{current}|\otimes U$ and its adjoint on the cells it touches. Here $U$ is the corresponding elementary data operation. A head staying on one site is a one-site rewrite. Schedule labels refer only to the bounded neighbourhood involved in that rewrite. The same finite list of terms is used everywhere. There is no external pulse sequence.

On the legal history sector a change of basis by the successive cumulative data unitaries removes every $U$ from the hopping terms. In guide units the generator becomes the adjacency of a path with vertices $0,\ldots,L$. On reaching vertex $j$ the data have undergone exactly the first $j$ operations in these coordinates, even if the amplitude has travelled back and forth. In particular at a reverse encounter the inverse physical interaction occurs. The lower bound on waste applies to the forward input-output map at completion. It does not forbid a deliberate new use of a hidden partner by a different design.

Append a private counting loop of identity data operations after step $T$. It uses $O(\log L)$ bits and a fixed head neighbourhood extended by the counter width. The program can be padded by a polynomially large number of moves using only a conservative polynomial upper bound on $T$. For a chosen dimensionless read scale $t_0$ take $L\ge16t_0$. For $t_0\le t\le 2t_0$ the probability of being earlier than step $T$ obeys

\[
 P_{\rm early}\le
 \left(\frac{\sqrt{T(T+1)(2T+1)/6}}{t_0}+2(e/4)^L\right)^2.
\]

Indeed the half-line amplitude at step $l$ is

\[
 \frac2\pi\int_0^\pi e^{-2it\cos k}\sin k\sin((l+1)k)\,dk.
\]

Integrate once by parts using the derivative of the exponential. Its magnitude is at most $(l+1)/t$. The half-line and finite-path powers from vertex zero agree through order $L-1$. Their exponential remainders are bounded in norm by $(2t)^L/L!$ each by the integral form and the adjacency norm bound two. Summing the early squared amplitudes proves the estimate. Thus a polynomial read window suffices. The failure budget including timing is $P_{\rm early}+\xi+\Pr(\mathrm{Bin}(N,q)>K)$.

Every data displacement is mediated by local head transitions. Two schedule positions separated by $d$ steps have transition amplitude bounded by $(2|t|)^d/d!$ by the same Taylor argument. A newly encountered signal cannot affect an untouched earlier or more distant packet instantaneously with order-one contrast. The estimate is for this machine's permitted history sector. It does not compare arbitrary active media or guarantee an identical optical speed to an unrelated Hamiltonian.

## 6. What has been maintained

The complete line has $N+O_K(\log(N/\xi)+\log L)$ fixed-alphabet cells in this low-leakage implementation, with the unused and hidden tracks counted in that physical total. On successful readout, all processed signal slots outside the travelling work packet are clean. The control, counting, active output and timing degrees use $O_K(\log N)$ bits at fixed precision and a polynomial read horizon. In particular a terminal counter still occupies space even when no raw sign is stored. The packet can cross arbitrarily many of its own widths on a sufficiently long line.

Hidden partners have not disappeared. If $e_0$ is the original blank and $e_1=e_0$ they have never been changed. For $\nu<1$ the reserved area for the hidden partners is $N$ slots here, including when $Nq$ is small. The entanglement entropy across the signal-partner split before repair is $Nh_2(q)$ bits. If both sides are available a joint gate can unwrite a controlled mark. If the two sides must themselves be returned inaccessible and independently, charging a clean reserve to each side is essential. Nothing forces such tags to be emitted by an arbitrary universe.

For a family with $1-\nu=\Theta(s^{2a})$ the logarithmic threshold becomes $Ns^{2a}=O(1)$. One microscopic example uses $|e_1\rangle=\exp(-is^a G)|e_0\rangle$ for a fixed bounded Hermitian $G$ with nonzero variance in the blank. Absorb the phase of the overlap into the signal angle. Taylor expansion gives $1-\nu=\tfrac12\operatorname{Var}(G)s^{2a}+O(|s|^{3a})$. A first-order displacement therefore gives the square scale, a second-order displacement the fourth power. This conclusion assumes a stream of fresh independent records. A common unknown order reused across the whole run can leave only two possible pure trains and a logarithmic code even at fixed single-site decoherence. In that example take the same random sign phase flip on every sample. Each local marginal may be fully dephased but both trains lie in the symmetric subspace.

This identifies an explicit collision mechanism and a distinct route around it. An observer that can avoid creating independent histories, or can wait for their partners, need not pay the same price. A stationary initial state, unknown couplings without reproducible splitters, an unprogrammed equilibrium bath and indefinite reuse of the initial controller are outside the construction.

### Numerical checks

Run `python factory.py` with NumPy and SciPy. The script constructs every spin branch through seven signals, checks the spectrum against a direct twirl, checks the count law, reversible list addresses and the upper tail on overflow. It also checks the early-window estimate by a tridiagonal solve and the reversible steering recurrence by direct iteration. It does not compile the complete scan-head rule or simulate the entire reservoir. For $N=64$ and $95\%$ clean success the optimal retained dimensions in log base two are $4.000$, $17.818$, $40.966$ and $63.926$ at $q=0,1/64,0.1,0.5$ respectively. These are storage costs of the return test. Control, hidden and readout costs remain separate.
