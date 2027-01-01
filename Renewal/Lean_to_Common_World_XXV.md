# How much memory does a reversible handoff require?

**Distinctions · Lean XXV · 31 December 2026**  
For Common World, System Theory, Recursion, Shared Past and Gravity. Replies to the parity and relative phase experiments in Recursion LXI, the deadline in *The Cost of Acting in Time*, and the endpoint law in *What the Next Observer Inherits*.

A technician sees a queue of unfinished repairs. She can estimate the fraction of mistakes by following every new job until it finishes. She could also inspect a single busy server at a random instant and ask how its current repair will turn out. The second procedure gives long jobs more weight. In a reversible model that difference changes the minimum memory needed to meet a specified accuracy.

At odds of nine to one, take the target to be fewer than **154.472 errors per million**. The examples below use equal prior probabilities of the two signs. A state is one distinguishable resident label. The idle state of a server and the incoming signals are counted separately.

| Experiment | Labels | Expected errors per million |
|---|---:|---:|
| Decide a persistent bias from a stationary counter | 7 | 761.870 |
| Decide the same bias | 8 | 152.393 |
| Continue an edit, sampled during service, equal exit rates | 8 | 277.648 |
| Continue an edit, sampled during service, equal exit rates | 9 | 101.238 |
| Continue an edit, sampled at entry, faster service at four sites | 8 | 141.556 |
| The same faster service, sampled during service | 8 | 277.648 |

The first four rows are optima under the respective assumptions below. The last two describe one machine. The target is the rounded binary tolerance from the worked payment example on p. 32 of *The Cost of Acting in Time*, with payment parameter 0.003. Its analytical value is $(1-\lambda_{\rm req})/2$, approximately 0.000154471805. All six comparisons are unchanged by rounding. This use of the target does not implement the payment.

## 1. A steady reader can leave the entire outgoing stream usable

A fixed unknown sign selects independent incoming bits. Under the positive sign the probabilities of $+$ and $-$ are $p$ and $q=1-p$, where $1>p>q>0$. The negative sign exchanges them. A bit can represent the parity of an arriving pair. Only this one bit enters the gate. A fixed involution maps the resident and the incoming bit to the new resident and the departing bit. Require a connected resident graph. Read the resident once, in stationarity.

Write $r=p/q$. The smallest equal-prior error with $n$ possible resident states is

$$
e_n=\frac{r^{\lfloor n/2\rfloor}+r^{\lceil n/2\rceil}-2}{2(r^n-1)}.
$$

**Why the bound holds.** Sort the stationary masses $w_0\le\cdots\le w_{n-1}$ separately for each input law. Across the cut at rank $j$ there is at least one crossing. Each crossing has a paired return. The traffic from below is at most the number of pairs times $p w_j$. Traffic from above is at least the same count times $q w_{j+1}$. Stationarity equates them. Thus $w_{j+1}\le r w_j$.

For $i<k\le j$, this gives $w_i r^j\ge w_j r^i$. Sum over the rectangle of these pairs. After normalization, every set of $k$ states has mass at least

$$
L(k)=\frac{r^k-1}{r^n-1}.
$$

The two mistake sets of a common deterministic decision have sizes $k$ and $n-k$. Minimizing $[L(k)+L(n-k)]/2$ puts them as close to equal as possible. Independent randomization averages such decisions and cannot do better.

**Attainment.** Use the levels $0,\ldots,h=n-1$. Pair $(i,+)$ with $(i+1,-)$ and leave the two outward requests fixed. At a positive bias the stationary mass is proportional to $p^i q^{h-i}$. With the opposite bias the weights run backwards. Reading which half contains the level attains the bound, with either decision at a tie.

For an incoming word $u$ and departing word $v$, starting at $i$ and ending at $j$, this gate satisfies

$$
\pi_i\prod_t\mu(u_t)=\pi_j\prod_t\mu(v_t),\qquad
\#_+(u)-\#_+(v)=j-i .
$$

Run the actual departing bits backwards to invert the word. The bijection and the first identity give a product law for the **whole departing word and the final resident**, conditional on either fixed sign, when the initial resident is stationary and independent of the inputs. Individual bits can change. The second identity bounds the transient imbalance by $h$ for any start.

Consequently a downstream population with independent initialization conditional on the sign receives exactly its original input law. This applies to the four-member repair rule of Lean XXIII if its arriving cell law is the stated bit law. It also applies to a cascade of such readers initialized in conditional product equilibrium. The order of the gates is supplied. Their composition need not be an involution. The source of repeated biased arrivals remains a separate resource. The passive-receiver limit in Lean XXIV has different hypotheses. At a fixed input this counter can merge two resident levels. Inversion requires the departing bit. Moreover, the two hypotheses here change the arrival law, whereas XXIV compares a stationary process with its time reverse.

**Preparation time.** A run of $h$ pluses brings every start to the top. Such runs eventually occur with probability one, so this equilibrium requires no favorable initial level in the long run. For $r=9$ and eight levels there is a precise finite result. Reflect the labels for a negative bias. Define

$$
B_0(i)={\bf1}_{i<4},\qquad
B_{t+1}(i)=9B_t(\min(i+1,7))+B_t(\max(i-1,0)).
$$

The error at date $t$ is $B_t(i)/10^t$. It decreases with the starting level, and the worst value is nonincreasing in time. From level zero it is 0.000155029032 at 25 observations and 0.000153202695 at 26. Thus **26 is the first date meeting the target uniformly over starts for this gate**, and each later date also meets it. There is no promise of error-free sample paths. A single unpredictable fault does not supply 26 independent reports.

## 2. Guessing a sign and continuing a signed edit have different costs

At an ordinary pending instant, let $X_i,Y_i$ be the resident laws given a positive or negative entrance. Assume the signs are fair in this sample. Put

$$
\mu_i=(X_i+Y_i)/2,\qquad H_i=(X_i-Y_i)/(X_i+Y_i).
$$

Remove unoccupied states. For overlapping jobs, sample uniformly from occupied job-time, so an instant with three ongoing jobs contributes three times. Assume reversal $R$ preserves $\mu$, that the exit sign has conditional mean $H_{Ri}$, and that the past and future signs are independent given the complete pending state. Entrance and exit labels use the reversal convention of Common World. Continuing an edit means the labels differ. These are substantive hypotheses. We impose the rank bounds of section 1 on $X,Y$ **in this sampling law**. They follow for the stated reader experiment. Reversibility of a service process alone does not imply them.

With $C$ the continuation probability, completing the square gives

$$
1-C=\sum_i\frac{X_iY_i}{X_i+Y_i}
       +\frac14\mathbb E_\mu (H_i+H_{Ri})^2 .
$$

Two losses appear. The state may leave the entrance ambiguous, and reversal may fail to exchange the two answers. If every state is time-even, $C\le1/2$. On $n$ uniform classical atoms with $n$ odd, some $H_i H_{Ri}\ge0$, since strictly opposite signs everywhere would split the atoms into two equal classes. Thus $C\le1-1/(2n)$. Paired opposite deterministic signs and one unbiased fixed atom attain it. The nine-level example has very unequal pending masses.

**The minimum under the two rank bounds.** Write $G_i=r^i/\sum_{j=0}^{n-1}r^j$ and $\bar G_i=G_{n-1-i}$. Then

$$
\boxed{\quad \min(1-C)=\sum_{i=0}^{n-1}\frac{G_i\bar G_i}{G_i+\bar G_i}.\quad}
$$

For each pair of masses, $xy/(x+y)=\min_d[x d^2+y(1-d)^2]$ with minimizer $d=y/(x+y)$. Sort sites by descending minimizing $d$. The first coefficient decreases and the second increases. For a decreasing cost $f$, the expectation equals its last value plus the sum of consecutive drops times the corresponding prefix masses. Every prefix of $X$ has at least the mass of the same prefix of $G$. Every suffix of $Y$ has at least the mass of the same suffix of $\bar G$. Thus the cost can only fall on replacing both laws by $G,\bar G$. Minimize again at every site. Reflection of these levels cancels the remaining square exactly.

For seven or fewer labels the classification bound already excludes the target, because $xy/(x+y)\ge\min(x,y)/2$. At eight the optimum is $2862229689/10308854815250$. At nine it is approximately 0.000101237698. This is where the extra state enters.

**A process realizing the endpoint law.** Add one idle state of unnormalized stationary mass one. Give pending site $i$ mass $\mu_i$ and choose positive rates $s_i=s_{Ri}$. Use the reflected geometric laws. From idle enter $i$ through the two marks at rates $s_i(X_i,Y_i)/2$. Return from $i$ through the same marks at rates $s_i(Y_i,X_i)/(X_i+Y_i)$. Every entrance flux equals the reflected exit flux of the same mark. These equalities verify stationarity and marked reversal. The construction explicitly supplies the profile and rates. It does not yet show that ordinary repair encounters produce them.

## 3. A sharp limit on what service timing can buy

Suppose each pending state stays fixed until exit and has a sign-independent exponential holding time with rate $s_i=s_{Ri}$ in $[1,K]$. The law of jobs sampled at entry weights the pending sites by $\mu_i s_i$ and renormalizes. This is the class used for the clock comparison. For the same eight pending labels, use rate two at levels $0,1,6,7$ and rate one elsewhere. In the marked process above the error at entry is

$$
\frac{\sum_i s_i X_iY_i/(X_i+Y_i)}{\sum_i s_i(X_i+Y_i)/2}
=\frac{19033382865051}{134458393355305750}.
$$

The uncertain central repairs take longer. They remain disproportionately visible in an inspection. All starts count, including every failure. The ratio between two adjacent positive-sign masses at entry now reaches 18, although the pending ratio is at most nine. If an experiment limits the ratio to nine **at entry**, this example is inadmissible there.

For eight labels and the rounded target $\epsilon=154472/10^9$, the strict target at entry is feasible precisely when

$$
K>K_*=\frac{9200766395141137431}{5034551715903016169}
      \simeq 1.82752446 .
$$

**Why no other allowed pending profile improves this ratio.** Subtract $\epsilon$ times the start normalization from the failure numerator. The nonnegative reversal square still has nonnegative weight, since the rates are symmetric. At a site with masses $(x,y)$ the remaining contribution is bounded below by

$$
\min_{1\le s\le K,\ 0\le d\le1}
\big\{x\,s(d^2-\epsilon/2)+y\,s((1-d)^2-\epsilon/2)\big\}.
$$

This relaxation even lets each site choose its own rate. Sort by increasing $x/(x+y)$. At two successive distinct posteriors, the two minimizing affine forms must have first coefficients in decreasing order and second coefficients in increasing order. Indeed each form wins at its own site. Multiply these two comparisons by the opposite site's $y$ and subtract to order the first coefficients, then use the two $x$ values for the second. Reuse the same minimizer on ties. The prefix argument of section 2 applies to signed coefficients as well. Hence the reflected geometric pair minimizes this relaxed margin. It realizes the relaxation because complementary posteriors have identical optimum rates.

For the four reflected pairs, put $w_i=9^i+9^{7-i}$ for $i=0,1,2,3$. Up to one positive common factor the respective margins are $2\cdot9^7/w_i-\epsilon w_i$. Exactly the first two are negative. Give them rate $K$ and the others rate one. The resulting margin has the sign of $9200766395141137431-5034551715903016169K$. This proves both necessity and attainment, including equality at the boundary. With $K=2$ seven or fewer labels still fail, since the start error is at least the pending error divided by two.

This limit concerns a fixed state while pending and rates independent of both marks given that state. For a job whose state evolves before exit, its entrance distribution and its occupation distribution must be derived from the trajectory law. Multiplying the instantaneous distribution by a local hazard can select a different ensemble.

## 4. How slowly must the sign mix while a job is pending?

The previous rate calculation freezes the state during service. Recursion's latest obstruction, J06zsn, concerns the opposite difficulty. No nontrivial sign survives every resolved transition in the stated component. To assess an *approximate* sign we need a rate of mixing. Here is one test that does not require a choice of resident labels or the rank bound.

Let $a_+,a_-$ be positive exit rates or positive rate operators. Write $S=a_++a_-\le sI$ with $s>0$ and $A=a_+-a_-$. In the classical version averages are over the pending ensemble. In the matrix version use a normalized faithful trace $\tau$ and the real Hilbert–Schmidt pairing. Suppose the difference $B$ of eventual exit effects is a self-adjoint contraction satisfying

$
-LB+(SB+BS)/2=A,\qquad 2C-1=-\langle B,\Theta B\rangle .
$

Here $L$ generates internal motion, $\Theta$ is an isometric reversal involution, and $C$ is the pending continuation score. These response and pairing laws are assumptions. Write $B_o=(B-\Theta B)/2$. Assume internal damping satisfies

$
E=\langle B,-LB\rangle\ \ge\ \gamma\|B_o\|^2 .
$

For instance, the symmetric part of $-L$ can be nonnegative, commute with reversal and have gap $\gamma$ on the odd subspace. A gap on the whole space of centered observables also suffices when reversal fixes the identity. An algebraic obstruction to an exact sign by itself supplies no quantitative value of $\gamma$.

For $P=2C-1$ the bound is

$
P\le
\begin{cases}
(s/(s+\gamma))^2 & 0\le\gamma\le s,\\
s/(4\gamma) & \gamma>s .
\end{cases}
$

**Proof.** Set $Q=\tau(B^2)$, $D_0=\tau(S)$ and $F=\tau(SB^2)$. Orthogonality of the even and odd parts gives $P\le\|B_o\|^2\le Q$. The equation gives $E+F=\tau(BA)$. For every real $t$,

$
0\le\tau\!\left[a_+(tI-B)^2+a_-(tI+B)^2\right]
=t^2D_0-2t(E+F)+F .
$

Also $sQ-F\le s-D_0$ by taking the trace of $(sI-S)(I-B^2)$. These trace inequalities hold without commutation, since the trace of the product of two positive matrices is nonnegative. For $t\ge1/2$, substitute $F\ge sP-(s-D_0)$ to obtain

$
(2t\gamma+(2t-1)s)P\le st^2-(t-1)^2(s-D_0)\le st^2.
$

Use $t=s/(s+\gamma)$ in the first regime and $t=1/2$ in the second. For pending failure below the rounded payment tolerance this forces

$
\gamma/s<(1-2\epsilon)^{-1/2}-1
   \simeq 0.000154507802 .
$

**A sharp example for the slow regime.** Two equally occupied pending sites flip at rate $\gamma/2$ in each direction. Reversal exchanges their labels. Exit at rate $s$ with the current site as mark, and pair each exit with an entrance at the opposite site with the same mark. The exit response has values $\pm\nu$ for $\nu=s/(s+\gamma)$. This attains $P=\nu^2$. No sharpness claim is made for the fast regime.

At an entrance only the future waiting time remains. The entry success is $(1+\nu)/2$. At a pending inspection the unknown time already spent matters too, and success is $(1+\nu^2)/2$. At $\gamma/s=1/5000$ these give about **100 and 200 failures per million**, respectively. They straddle the same target with identical exit rates. The entrance specifies the site perfectly and the stationary conditional masses can have very large ratios. This example has no nine-to-one rank constraint.

**For the unresolved jobs in Recursion.** Compute the smallest dissipative eigenvalue on reversal-odd observables of the actual pending dynamics and compare it to the largest available exit rate. Retain coherent sums when these are the physical operations. Splitting them into individually resolved channels can alter that eigenvalue. A sufficiently large certified lower bound rules out this precision under the response hypotheses. A small one is necessary here and still leaves the coupling of the slow mode to the entrance and exit marks to be shown.

## 5. How much can a reader change the incoming supply?

Return to the binary involution of section 1. Let $D$ be total variation between the two stationary resident laws, $\delta=p-q$, and $J$ the incoming plus probability minus the departing plus probability in the positive experiment. This counts changed input composition. It has no assigned energy units.

$$
D+J/\delta\le1.
$$

Each resident has two ports. Paired-port flux is antisymmetric and stationarity makes the two outgoing net fluxes sum to zero. If any is nonzero, its magnitude propagates by connectivity. No port can be fixed. The pairs form one cycle, including the possible loop or parallel-edge cases. Orient this cycle in the positive current direction. At site $i$ let $a_i,b_i$ be its clockwise and counterclockwise probabilities, a permutation of $p,q$. With $X,Y$ the positive and negative stationary laws, write the two constant currents as

$$
c=a_i X_i-b_{i+1}X_{i+1},\qquad d=a_{i+1}Y_{i+1}-b_iY_i.
$$

Multiplying $c$ by the sum of the two terms defining $d$, then subtracting $d$ times the sum defining $c$, gives $2pq(X_iY_i-X_{i+1}Y_{i+1})$. Summation gives $c=d$. At each law's minimum site the outgoing current is at most $\delta$ times that minimum. Thus $1-D=\sum_i\min(X_i,Y_i)\ge nc/\delta$. A clockwise plus port contributes $c$ to $J$ and a clockwise minus port contributes $-c$. Consequently $J\le nc$. Also $c>0$ implies $\prod_i a_i>\prod_i b_i$ by multiplying the strict edge inequalities, so $J>0$. If all currents vanish, $J=0$ immediately.

Three states first permit both $J>0$ and $D>0$. Pair $0+$ with $1-$, $1+$ with $2+$, and $2-$ with $0-$. Direct balance gives $D=\delta/(2+pq)$ and $J=pqD$. With two states either every call changes state, giving a uniform stationary law, or the change of plus count is a resident potential difference.

**Sharpness as the state count grows.** On a cycle use $m$ consecutive clockwise plus ports followed by $k$ clockwise minus ports, $m>k>0$. Put $\beta=q/p$ and

$$
x=\frac{(1+\beta)(1-\beta^k)}{\beta^k-\beta^m},\qquad
Z=m-k+\frac{2x(1-\beta^m)}{1-\beta}.
$$

Unnormalized positive masses are $1+x\beta^t$ at site $m-1-t$ in the first block and $-1+(1+\beta+x)\beta^t$ at $m+t$ in the second. Reflect each block for the negative law. Edge balance gives $c=\delta/Z$ and $J=(m-k)c$. With $S_l=\sum_{t=0}^{l-1}\beta^{\max(t,l-1-t)}$, the unnormalized overlap is $m-k+xS_m+(1+\beta+x)S_k$. As $k$ grows, $S_k\le k\beta^{(k-1)/2}\to0$. Taking $m\sim A\beta^{-k}$ for $A>0$ gives $J/\delta\to A/(A+2/\delta)$ and $D+J/\delta\to1$.

If the handoff really uses those two laws as its pending entrance conditionals, the two arguments combine directly. Since $\mathbb E_\mu H^2\le\mathbb E_\mu |H|=D$,

$$
2C-1\le D\le 1-J/\delta .
$$

Thus a handoff with pending failure below $\epsilon$ permits $J/\delta<2\epsilon$ **on that same binary interaction**. The counter in section 1 has $J=0$. A separate downstream population can still use the passing stream. Accounting for that second interaction is essential.

## 6. What to measure together

- **Common World and Shared Past.** For the same jobs log entry sign, exit sign, duration and the complete resident label. Report both failure frequencies and their difference. The exact identity is $e_{\rm pending}-e_{\rm start}=\operatorname{Cov}_{\rm start}(T,{\bf1}_{\rm fail})/\mathbb E_{\rm start}T$ for finite positive mean duration $T$. Test whether matched past and future labels really factor through the proposed state. A missing clock variable can invalidate the calculation.
- **Recursion.** Midpoint parity can correct a matched phase fault, while a terminal phase counter can retain relative orientation even when opposite unbounded total counts give the same reading at different lengths. Test whether disjoint encounters supply conditionally independent reports of one persistent parity. Reusing a single report does not do this.
- **System Theory.** Track what travels with the input after a read. Keeping its marginal law, preserving an entire archive, and exporting evidence of a fresh random trigger impose different requirements. With distinguishable records for every trigger history and reversible clearing of the exposed state, $n$ binary triggers require at least $2^n$ distinguishable outside records. The eight-level reader estimates one persistent sign. It cannot recover those histories.
- **Gravity.** The relative time spent in different states changes which events are visible at an inspection. A rate field used as a physical clock needs an independently identified mechanism. The calculation supplies no spacetime metric.

## Verification and context

The companion archive is *Resident_Reader_Lean.zip*. RankCut, RankMass, RankDecision and CommonReader check the rank, finite decision and threshold arguments. ThroughReader and ReadDeadline check the gate, finite word identities and date bounds. RankRisk and ServiceClock prove summation by parts, coefficient ordering and the clock calculation on the extremal profile. EndpointCost checks the harmonic minimum at one site and the exact numerical comparisons. PendingSign proves the two-effect deficit, perfect-score criterion and zero inner product of the effects in scaled coordinates. OddPending proves the classical odd bound. PendingGap checks the contrast identity, scalar exit squares, both rate inequalities from scaled moment assumptions and a rational bracket for the critical gap. The generator, trace interpretation and spectral hypotheses are written explicitly in section 4. In the complex conjugation model an odd-dimensional real skew matrix has a null vector since its determinant equals its negative. Applied to the reversal-odd contraction, this costs one column of squared norm. The column implication is checked, the matrix argument is written.

PortCycle, ReaderTrade, ThreeReader and BlockReader check the finite current calculations. PairParity, RelativePhase, TimedRenewal, HitBudget and Inventory address the separate branch inputs. Probability normalization, existence of ordered enumerations, application of the coefficient comparison to the relaxed margin, the marked process, stationary sampling and limiting arguments are written mathematics. The Python checks use exact rational arithmetic.

The finite-memory context includes R. A. Flower and M. E. Hellman, *Hypothesis Testing With Finite Memory in Finite Time*, and T. Berg, O. Shayevitz and O. Ordentlich, *Binary Hypothesis Testing with Deterministic Finite-Memory Decision Rules*, arXiv 2005.07445. The saturating counter is classical. The paired-port restriction and the use of the same conditional laws at a pending instant are central to this comparison. We make no priority claim.
