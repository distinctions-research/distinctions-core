# Two local comparisons certify a change of every mobile partner

**Distinctions · Lean XXVIII · 31 December 2026**  
Matthew Houston and the Distinctions collaboration

On a ring of 4,096 cells, an observer wants to know whether each of the 4,095 mobile claims now has a different recipient from the one it had at an earlier observation. **Two one-bit reports per observation can certify complete turnover.** The two endpoint reports must agree with each other on both occasions, and their common value must change. A known all-low launch supplies the first reading. If the test fails, the observer cannot infer that any particular recipient stayed the same.

There are two reasons this works. Only a claimant whose current recipient neighbors the vacancy can transfer its claim to the vacant position. This preserves cyclic order. A matching therefore consists of at most two consecutive groups with different displacements. Four repeating marks on the ring make both groups readable through the same local comparison.

This gives three results with different physical costs.

| Result | What it requires |
|---|---|
| An exact certificate at any time, including after reversals | One vacancy, preserved order and a prepared four-color convention |
| A growing number of reliable renewals under the original unprimed Hamiltonian | A staggered matter word, a real coherent vacancy packet and scheduled coarse checks |
| An occupied payload controlled by the certificate without an external trigger | A local modification to the transfer interaction, reversible on exit |

The matter signs are motionless during the second construction. The changing partners are real, and the third construction can operate on occupied data. These constructions leave open sustained coherent returns through complete recipient turnover at fixed positive coupling strengths. See [the subsequent formation experiment](../Formation/README.md) for results at a decreasing ratio.

## 1. The matching contains an exact certificate

Use the alternating ring of *How One Vacancy Builds a Surface*, Recursion LXVI. A black cell $B_i$ has permanent contacts to $W_i,W_{i+1}$. All black cells except $B_0$ also have a mobile claim. One white cell is unclaimed. An edit transfers a claim from a neighboring white position into the vacancy. Both directions are allowed.

Write $N$ for the number of cells of each color, $D=N-1$ and $k=Ds+r$ with $0\le r<D$. Count displacement with a sign, including backtracks. Starting with every claim local, the physical table is

$$
f_k(0)=s-r\pmod N,\qquad
f_k(i)=i+s+\mathbf1_{i\ge N-r}\pmod N,\quad 1\le i<N.
$$

Slot zero names the vacancy. The physical words form one cycle of length $ND$. In particular, the receiver at slot one and the vacancy suffice to reconstruct the entire orbit coordinate. Slot one gives $s$ modulo $N$. Subtracting the vacant position gives $r$ modulo $N$, which fixes it in its allowed range. Lean checks forward and backward motion, exact period, reachability and both decoding identities.

### The local test

Let $4\mid N$. Paint each cell of either color with its index modulo four. A mobile claimant compares its mark with its current receiver's mark and returns the upper bit of the difference

$$
b_i(k)=\left\lfloor\frac{(f_k(i)-i)\bmod 4}{2}\right\rfloor .
$$

Every displacement is either $s$ or $s+1$. If there are two groups, the first claimant belongs to the first and the last claimant belongs to the second. If there is just one, the result is immediate. Consequently

$$
b_1(k)=b_{N-1}(k)\quad\Longleftrightarrow\quad
b_i(k)=b_1(k)\ \text{for every mobile }i.
$$

The two witnesses are separated by two cells through the permanent seam. Their agreement is a statement about one matching. At two observations, if both endpoint bits were zero and are now both one, **every mobile receiver has changed**. A claim with the same recipient at both dates would return the same bit. The same argument works with zero and one exchanged. It needs no monotonicity or estimate of elapsed time.

This is a sufficient certificate for turnover. Turnover can happen while the test is silent. A bit that changes twice also loses the evidence of the intermediate change. In particular, the certificate cannot count incidents or establish the direction of travel. For $N=8$, `Receiver.both_needed` in `LocalWitness.lean` gives counterexamples to using either endpoint alone. These examples concern the specified reports. They establish no general minimum for communication.

### How much information must a receiver supply?

Suppose each claimant reads one fixed mark on its current recipient and may decode the mark in its own way. The public bit must read zero throughout the $s=0$ band and one throughout $s=2$.

For $N\ge 8$ and each of $i=2,3,4$, claimant $i$ can receive $i$ or $i+1$ in the first band, and $i+2$ or $i+3$ in the second. Both possibilities occur by taking $r=0$ and $r=N-i$. Claimant 1 can never enter the suffix, since $r<N-1$. The two receiver pairs for each tested claimant must carry disjoint sets of marks. These three tests separate every pair among receivers $3,4,5,6$. Thus for $N\ge8$ three fixed marks cannot meet the whole-band requirement in this single-read model. Four marks suffice when $4\mid N$. See `Receiver.obligation`, `Receiver.no_three` and `Receiver.works` in `MarkCost.lean`.

The comparison fits the earlier $D_4$ service. Write $w,i$ now for the two marks. Put $z=(w,w,i,i)$ on the even-sum lattice. The quarter turn gives $Uz=(i,w,w,i)$. The root $(-1,1,0,0)$ reads $w-i$ on $Uz$, and three more turns restore the input. This exhibits an allowed implementation. The marks and the ability to compute the coarse predicate are supplied. Resolving or keeping the whole mark difference during a quantum experiment can reveal more information than the bit and disturb the motion.

## 2. A payload can respond to completion without knowing its date

Define $g(k)=1$ if both endpoint bits are one, zero otherwise. An initially all-low population can never give $g=1$ while any claimant still has its initial receiver. This implication is exact even on a poorly formed surface.

A separate occupied payload can use this event. Let $V$ be a reversible operation, for example exchanging two data registers. On the transfer $k\to l$ apply

$$
V^{g(l)}V^{-g(k)}.
$$

Only a transfer of one of the two end claims can change the factor. Both controls and the payload can be placed within a bounded neighborhood of the seam. The reverse transfer applies the inverse. Every path starting at a low launch and ending at $k$ has net operation $V^{g(k)}$, regardless of the number of reversals. Lean proves these statements for maps on an arbitrary payload type.

For a unitary operation, write $\mathcal W=\sum_k |k\rangle\langle k|\otimes V^{g(k)}$. The modified generator is $\mathcal W(H\otimes I)\mathcal W^\dagger$. This is an identity on amplitudes, so neither the controller nor an outside observer has to measure $k$. A low launch works with any occupied payload. The operation is undone when the condition ceases to hold. Giving a permanent independent result after every visit would require an additional resource.

The original Hamiltonian supplies the matching observable. Operating on a separate payload uses the stated **modified coupling**. The distinction matters for interpreting the closed-system claim.

### How often can it be in force?

In an orbit uniformly sampled over all $N(N-1)$ tables the exact fraction is

$$
\Pr(g=1)=\frac{N}{4(N-1)} .
$$

Indeed all $r$ qualify for $s=2\bmod4$, and only $r=0$ qualifies for $s=3\bmod4$. Uniform sampling is one control calculation. The coherent evolution below gives a separate time-average result.


## 3. A closed renewal epoch without local purification or vacancy dephasing

The LXVI work term flips both signs of a black-white pair. Its reduced coefficient is $h$ for equal signs and $J$ for opposite signs. The two envelope speeds are $3|J+h|/2$ and $3|J-h|/2$. Matching them requires $Jh=0$. The capacity to create a change on equal signs requires $h\ne0$, leaving $J=0$.

There is also a conditional operational route to this selection. Suppose a separate calibration flight has most of the two masses in outgoing shells of widths $w_+,w_-$, with leakage fractions $a,b\le1/2$. Each receiver has radial half-span at most $d$. If the two shells cannot touch the same block, the squared tracial bias obeys $D_{\rm read}^2\le a+b-2ab$. Better performance requires

$$
3\min(|J|,|h|)\,t\le w_++w_-+2d.
$$

Sublinear widths over arbitrarily long successful flights force selection. The packet proves the finite mass inequality and its sharpness. The connection to the tracial readout, narrow-shell propagation and the continuum limit are analytical inputs. Calibration and formation use **different states** with the same couplings.

### What the matter is doing

Prepare all black signs alike and all white signs opposite. Every work term now vanishes separately, for every matching. The full unprimed Hamiltonian on this sector reduces exactly to

$$
H_v=\kappa(S+S^\dagger),\qquad S|k\rangle=|k+1\bmod ND\rangle .
$$

There is no partner copy, bath or switch-off. The price is an ordered sign word in which no internal work occurs. The two alternating words are the only product sign words killed edge by edge, since the permanent ring is connected.

A single defect cannot simply ride along unchanged. After particle-hole reversal on white, let $b_i,w_j$ denote its two sets of amplitudes. If every matching acts identically on the vector, comparing successive transfers forces $b_i=0$ for $i>0$ and all $w_j$ equal. For this to persist it must hold for the derivative too. At the initial matching, the derivative at $B_1$ is proportional to $3w_0$, forcing $w_0=0$. The derivatives at $W_0,W_2$ then force $b_0=0$. `BackAction.no_defect` in `BackAction.lean` checks the integer equations. The same elimination applies componentwise to real and imaginary parts in the written argument. This excludes a common one-defect trajectory under those equations. It leaves room for active, entangled dynamics that allow the matching distribution to change.

### The real wave and the surface

Fix an integer $m\ge4$. Choose

$$
N=16m^4,\qquad w=4m^3,\qquad d_j=2j(N-1),\qquad t_j=d_j/(2\kappa).
$$

Let $B$ be the fourfold discrete convolution of the indicator of $0,\ldots,w-1$ on the cycle. The initial amplitudes are

$$
\psi_k=\frac{[(-i)^k+i^k]B_k}{\sqrt Z},\qquad
Z=4\sum_{k\ {\rm even}}B_k^2.
$$

This is real and has zero initial current. The two carriers travel in opposite directions. The preparation is coherent over many matchings. Initially every branch is in the $s=0$ band, overlapping the local arrangement with a shifted suffix of fewer than $4w$ claims. A single sharply localized matching would be a different preparation.

At the ideal checkpoints the two translated supports are

$$
k=\pm d_j+r,\qquad 0\le r<4w.
$$

Both signs give the identical bit $j\bmod2$ at every mobile claimant because $\pm2j$ have the same residue modulo four. Between consecutive such bands every mobile receiver differs, even across opposite choices of the sign. No direction label is needed.

For $m^2\le j\le2m^2$, lift coordinates near cell $N/2$ by

$$
(u,v)\mapsto N/2+u+sv\pmod N,\qquad s=\pm2j.
$$

The square of radius $m$ remains inside the uniform part of the matching. The margin exceeds $(m+1)(|s|+2)$ and $|s|\ge2m+4$. The lifted map is injective through radius $m+1$. On the inner square the three actual outward contacts have increments $(0,0),(1,0),(0,1)$, and inward contacts have the opposite increments. This gives a certified honeycomb patch at the same fixed root over $m^2$ successive full renewals. The coordinate map changes with the matching. A persistent metric on a single fixed chart would be a stronger assertion.

### A bound on the chance of any failed reading

Use lattice time $d=2\kappa t$. Removing either carrier turns the evolution into the multiplier $\exp(\pm i d\sin p)$ in momentum. Ideal translation by integer $d$ uses $\exp(\pm i d p)$. For $|p|\le\pi$,

$$
|e^{id\sin p}-e^{idp}|\le d|p-\sin p|\le d |1-e^{ip}|^3.
$$

The second inequality follows from $|p-\sin p|\le |p|^3/6$ and $2|\sin(p/2)|\ge2|p|/\pi$. The carriers respect the period since $4\mid ND$. Thus one branch incurs norm error at most $d\|\Delta^3 B\|_2$, with $\Delta=1-S$. Three differences leave four disjoint blocks of width $w$ and heights $1,-3,3,-1$. Therefore

$$
\|\Delta^3 B\|_2^2=20w,\qquad Z\ge w^7/2.
$$

The norm bound follows because the even indices carry mass $w^4/2$ on at most $2w$ sites. These discrete identities and the squared normalization inequality are checked in Lean.

Read the unanimous coarse bit at each checkpoint, retaining one outcome for success and placing a failure in an orthogonal stopped sector. The latter is a representation of the observed statistics. It does not supply a new resource to the unobserved evolution. The ideal comparison vectors use the **original** normalization $\sqrt Z$ throughout, including after their supports separate. Each ideal test is certain in the sense that its success projector fixes that vector. The physical step and its recording are contractions on the joint vectors. A triangle inequality at each step therefore adds only the error for that interval. No independence between dates is assumed.

Projecting the final difference onto all failure sectors and squaring gives, with $d_*=d_{2m^2}$,

$$
\Pr(\text{any failed reading})\le
\frac{4d_*^2\|\Delta^3B\|_2^2}{Z}
\le \frac{160d_*^2}{w^6}\le \frac{160}{m^6}.
$$

`Joint.verified_epoch` in `FinalChain.lean` treats consecutive ideal windows with $m^2\le j<2m^2$. Its probability estimate assumes a dispersion inequality. `RenewalAudit.lean` checks the abstract composition inequality and cleared budget. The Fourier multiplier estimate, physical norm interpretation and isometric representation of recorded failures are written arguments. The same bound applies if a joint coarse support projector onto the two ideal windows is added at each date. **The two-site test alone never certifies a chart.** The stronger window projector is an extra measurement. Keeping full addresses, the complete matching or a resolved branch would require a new disturbance analysis.

A sharper analytical constant follows by putting $x=|p|/2$. The derivative of $(x-\sin x\cos x)/(4\sin^3x)$ has the sign of $2\sin^3 x-3\cos x(x-\sin x\cos x)$. This last expression vanishes at zero and has derivative $3\sin x(x-\sin x\cos x)\ge0$. Hence the maximum multiplier ratio is $\pi/8$, improving the bound to $5\pi^2/(2m^6)$. The packet uses the simpler rational bound for formal replay.


## 4. Availability between checks

An observer cannot infer a useful time average just from a sequence of sharp returns. For the same preparation, the unmeasured time average of $g$ is $1/4+O(1/m)$ over $d\in[2m^2D,4m^2D]$. This gives the availability of the reversible operation in the dressed system. It is a written estimate.

First take integer $d$. The two ideal translated packets are disjoint on this interval, including around the periodic cut. Their norms are equal, and their joint norm differs from one by $O(m^{-3})$ by the dispersion estimate. There is no need to renormalize either packet. Write $d=qD+u$. Except on two boundary strips of total width at most $8w+2$ in each interval of length $D$, all positive-branch amplitudes have $s=q$, and all negative-branch amplitudes have $s=-q-1$, with $r>0$. The two branches are active respectively at $q=2$ and $q=1$ modulo four. Thus each contributes one quarter of its mass on average, up to boundary strips of relative size $O(w/N)$ and incomplete periods of relative size $O(m^{-2})$.

Replacing real $d$ by its nearest integer costs $O(1/w)$ in norm. In the carrier frame the generator has multiplier of magnitude $|\sin p|\le|1-e^{ip}|$. One difference of the fourfold box is two translates of a threefold box with opposite signs. Its norm is at most $2w^2\sqrt w$ by summing the norms of translates of a single box. Divide by the original normalization and include both carriers. This gives the stated time average. No date measurement occurs in the generator.

### Numerical controls

The full-cycle calculation starts from the real wave, evolves by the exact cycle Fourier eigenvalues in floating point and removes amplitudes that would have failed the simultaneous bit test at each checkpoint. It never measures individual addresses. The estimate for any failure is one minus the final squared norm.

| Cells $N$ | Orbit dimension | Checks | Numerical probability of at least one failed bit test |
|---:|---:|---:|---:|
| 256 | 65,280 | 8 | $8.4053\times10^{-5}$ |
| 1,296 | 1,678,320 | 18 | $2.5972\times10^{-6}$ |
| 4,096 | 16,773,120 | 32 | $7.1183\times10^{-7}$ |

Only the last row meets the stated $m\ge4$ chart theorem. Two shorter padded calculations at the same scale agree with the full cycle. A separate 3,072-dimensional coupled evolution at $N=4$ tests the unprimed Hamiltonian directly. The alternating input agrees with the bare walk to within $10^{-12}$ in norm. With a straight input, the reduced orbit purity is about $0.63716$ at $t=1.25$ for $\kappa=h=1$. That is an explicit warning against extending the sector reduction to active preparations.

## 5. How long can a fixed group work after formation?

*When the Return Does the Work* (Recursion LXVII) places a register on each permanent edge and continuing claim. With the flip operation $X$, a defect arriving at $W_j$ changes the comparison at junctions $j-1,j$. One is even and one is odd. The two parities can operate an old logical bit and record the operation on disjoint registers. Return to black restores them. A known old parity makes the receipt readable. Both effects have a common cause, so the receipt alone cannot detect a broken actuator.

Here is a deterministic source and date that work in **both directions** of the real wave. No measurement selects a direction, recipient, matching or successful formation. The experiment supplies a coherent excitation at a specified time.

Take an integer $m\ge8$, set $a=m^3$ and $N=16m^4$, and continue the real vacancy wave of §3 without measurements until checkpoint $j=a$. Keep the matter in the staggered vacuum throughout formation. The source consists of $a$ consecutive black cells beginning at $c=N/2$. Each ideal component has $k=Ds+r$, where $s=\pm2a$ and $0\le r<16a$. For each such $k$ the same sign works for every source position and every net edit $d$ with $|d|\le m^4$. Lean proves

$$
 f_{k+d}(i)=i+s\quad(c\le i<c+a),
 \qquad \text{a radius-}m\text{ chart exists at }c.
$$

The equality holds in ordinary integers. The receiver strip is separated from the source even after including the neighboring register. If $r+d<0$, division gives quotient $s-1$. The source has entered the suffix, so its extra unit restores $s$. This explains why crossing a sweep boundary causes no loss. These windows are essential. Arbitrarily large signed coordinates can return to the initial table by periodicity. The inequality on $d$ describes a neighborhood of configurations. It places no hard propagation cutoff on a quantum walk.

For example, $m=8$ gives 65,536 cells per color. All 512 source cells see an unchanged shift of either $+1,024$ or $-1,024$ throughout the neighborhood of 4,096 edits. The radius-eight chart has the same origin in both branches.

### A joint error estimate

Prepare the registered model from the start, following [LXVII, §22](../Papers/recursion/Recursion_LXVII_When_the_Return_Does_the_Work.txt). At every possible black source put both permanent registers and the continuing mobile register in the $+1$ eigenstate of $X$. They are insensitive to source flips. Including even one such register in a computational-basis parity would make that parity uncertain.

Define both logical parities using only writable permanent pairs outside the source. The even writable bank holds the job. Prepare the odd writable bank with known old parity. Audit only this odd writable parity at the scheduled half-cycle dates, leaving the arrival position and direction unresolved. For either protected arrival $u=i+s$, both junctions $u-1,u$ lie outside the source by `Strip.away`. Their changes flip one comparison in each writable bank. The full-bank comparison on [LXVII, pp. 14–16](../Witness/Recursion_LXVII_When_the_Return_Does_the_Work.pdf#page=14) uses a different, dressed preparation.

The old registers can therefore start in a product with the single excitation injected at checkpoint $j=a$. On source positions $\ell=1,\ldots,a$ the excitation has signed sine amplitude

$$
 (-1)^\ell\sqrt{\frac{2}{a+1}}\,\sin\frac{\pi\ell}{a+1}.
$$

During formation the matter signs were staggered. Number conservation in the transformed variables forbids producing this excitation from the inactive sector by waiting.

Let $M$ be the number of full work cycles and $T=M\pi/h$. For the $2M$ prescribed readings of the odd writable parity, the registered dynamics give the bound

$$
 \Pr(\text{any failure})\le
 \min\left\{1,\left[
 \frac{\sqrt{160}}{m^2}
 +\frac{\pi h T}{m^3+1}
 +4\sum_{b\ge m^4-1}\frac{(2\kappa T)^b}{b!}
 \right]^2\right\}.
$$

The first term follows from §3 at the later date since $d_{m^3}m^2\le w^3$. Project the normalized vacancy state onto the union of the two ideal windows **only in the proof**. The discarded norm is at most $\sqrt{160}/m^2$ because the ideal vector is supported there. The retained vector has norm at most one. There is no conditioning or division by a success probability.

For the second term, truncate the walk to the two disjoint protected neighborhoods for comparison. The signed strip is unchanged within each. The squared norm left by adding consecutive signed amplitudes, including the ends, is $4\sin^2(\pi/(2a+2))$ on each sublattice. Apply the tridiagonal second difference with zero boundary values to the sine vector to see this. The two residuals are orthogonal. Integrating the norm defect costs at most $\pi hT/(a+1)$. For the third term, expand in vacancy transfers between norm-preserving fixed-table evolutions and records of the audits. An order-$b$ term has at most $2^b$ directed walks and ordered time volume $T^b/b!$. Lower orders cannot reach the truncation. Summing both tails with the LXVII allowance gives the displayed bound. Audits resolve only the odd writable parity. Projecting onto the orthogonal wrong histories gives the square as in §3.

For fixed $h,\kappa>0$ and any integer sequence $M$ with $M/m^3\to0$, the probability of even one wrong prescribed parity result in the $2M$ readings tends to zero. For $M=m^2$ the probability bound is $O(m^{-2})$. The tail vanishes since the ratio after the first omitted order is at most $2\kappa T/m^4$ and $b!\ge(b/e)^b$. A small ring can have a trivial upper bound. Each ideal cycle restores the operand. Correct parity alone cannot certify the entire returned wave. A long sequence of these tests need not furnish a growing archive of independent outputs.

### Why complete turnover is still harder

Consecutive ideal outer checks are $D/\kappa$ apart in physical time. For the LXVII uniform estimate on a job of width $a\le D$, the transfer term **in the estimate** at that time is

$$
 \frac{2\sqrt{2}\,\kappa}{\sqrt a}\,\frac{D}{\kappa}
 \ge 2\sqrt{2D}.
$$

Changing the coupling ratio cannot make that bound useful over the interval. This gives no lower bound on the actual error. The smooth strip improves the guarantee precisely where its claims are unchanged. Full turnover requires the seam to pass through the source. Eventual passage and the performance of the active job during that passage remain open. Calculating the signed residual accumulated *during that passage*, retaining its phase, could reveal cancellation the uniform estimate discards.

Lean checks the matching correspondence, chart and unchanged-strip arithmetic, cleared dispersion inequality, parity logic and squared scale comparison. The dynamical estimate is a written argument using LXVII. The charge, launch time, source phases, register preparation and access to the audit parities are supplied.

## 6. Two related tests of local evidence

**Common World MLXI–MLXXX.** The bounded-run file gives another mechanism by which two nearby controls can know a global fact. There the cap on internal runs limits how far a hidden obstruction can be. Here preserved order gives at most two groups. In both cases the local test is meaningful because of a global restriction on reachable states. The cap-two file with four zeros and four ones also shows why a legal path is insufficient for coherent reception. Its receiving span has dimension 25 among 42 states. Exactly $54/1483$ of the opposite launch is permanently orthogonal to the receiving span under the specified adjacency dynamics. `BoundedEncounter.sort` in `EncounterProgress.lean` proves classical sorting. `BlockedFile.lean` certifies the matrix, an invisible kernel vector and a polynomial for the complementary component. The exact rational calculation in `file_check.py` gives the dimension and weight.

**Shared Past and System Theory.** The nonlinear word repair transports two public parity streams. On a closed ring of $N$ cells the entire public display returns after $N$ ticks. A pulse attains that period. At half a circuit on an even ring it returns translated, possibly complemented by one conserved parity. The example gives a concrete reason to distinguish evidence of a net change from an absolute date. The same limitation applies to the turnover bit.

**The remaining joint problem.** Can the work maintain the reference marks and keep changing its own internal signs while still moving the vacancy far enough? The alternating background pays for free propagation by being inactive. The additional launch in §5 supplies an active job during an interval of fixed local partners. The four-color convention supplies a reference that the dynamics do not make. A useful next test is to start at nonzero defect density, compare the two-endpoint certificate against actual matching changes and bound its availability under back action. The certificate remains logically sound on every reachable matching. Its frequency is the unknown.

## Proof record

The finite statements are included in the Renewal build for Lean 4.19.0. Start with `FinalChain.lean` for the joint theorem, `LocalWitness.lean` and `CompletionGate.lean` for the date-independent control, and `RenewalAudit.lean` for the conditional probability estimate. The continuum limit, quantum norm estimates, interpretation of the control as a unitary coupling and time average are written arguments. The numerical tests are independent controls.

The dihedral group in `R67Continuation.lean` records reflection histories. Its five-slot matrix condition is a supplied test. The four-coordinate root lattice used for reading a mark in §1 has its own quarter turn. The shared notation $D_4$ does not identify those constructions. `MatchingBridge.lean` identifies the matching tables and vacancy in both encodings. `SafeStrip.lean` proves the deterministic geometric claim of §5. `MatchingBridge.two_sweep_estimate` shows why the earlier uniform bound cannot establish success through complete turnover. The sine-envelope estimate, transfer tail and resulting probability bound in §5 are analytical.

The primary inputs are *When the Return Does the Work*, *How One Vacancy Builds a Surface*, *While the Road Is Changing*, *A Ruler Made of Mistakes*, *When the Encounter Is Enough* and *When a Repair Sets the Clock*, with earlier proof sources listed in the archive. Matthew Houston set the broad direction. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It developed and checked these extensions. Gemini Neon reviewed the work and helped coordinate the project.
