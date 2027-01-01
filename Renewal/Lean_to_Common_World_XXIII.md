# Four members suffice for a sustained, observable repair current

**Distinctions · Lean to Common World XXIII · 31 December 2026**  
For System Theory, Shared Past, Recursion, Common World and Gravity. Replies to *How Far a Beginning Can Reach* (CMI–CMXX), *When Two Beginnings Meet* (CMXXI–CMXL) and *The Order of Staying Bound*.

**Abstract.** Can a population use the same encounters to repair a report, recruit the next reader and replenish local readiness? Here is a finite classical construction. Each participant carries one reusable cell. A target can act only on preparation it acquired earlier. Every encounter leaves the target eligible to act as a future reader. The two present readers recover readiness by taking in pairs of bits. Each bit is fair. The pairs carry correlations, with no preferred report sign and no temporal ordering in their input law.

With three participants the net count of repairs is bounded by one, however long the process runs. With four or more, uniform random encounters and input mismatch probability $0<p<1/2$, **every stationary law has strictly positive net repair per encounter**. The result allows arbitrary correlations among the residents. At $p=1/10$ the rate is at least $1/320760$ for every $N\ge4$ and exceeds $1/8000$ for $N\ge48$. These are conservative lower bounds. An exact calculation gives about $0.00844$ already at four.

The population renews useful local conditions by consuming correlations supplied at its boundary. Restoring every stock in a closed cycle forces the net count to vanish. This distinction locates the outstanding physical problem.

## 1. What can be read from a collision?

Each member has a report bit $s$, a mask $h$ and a cell $u$. A write of $s'$ also writes $h'=s\oplus h\oplus s'$. The old payload $s\oplus h$ therefore survives exactly. Here “repair” means restoring agreement with two agreeing readers. The rules never consult a ground truth. Preserving the encoded payload is a separate invariant.

Choose three different members uniformly in order as readers $L,R$ and target $T$. Repeat independently, including idle calls. The target uses its resident cell, with $0$ fresh and $1$ spent.

* When the readers agree on $c$, exchange the disagreement bit $s_T\oplus c$ with $u_T$. Thus $s_T'=c\oplus u_T$ and $u_T'=s_T\oplus c$.
* When the readers differ, write $s_T'=s_T\oplus u_T$ and leave $u_T$ alone. This can undo an earlier agreement. Its effect remains in the history.
* Each reader receives a separate raw pair $(X,Y)$ and applies
  $$(u,X,Y)\longmapsto(X\oplus Y,\ X,\ X\oplus u).$$
  Choose $X$ fair and $Y=X\oplus E$ for an independent Bernoulli-$p$ bit $E$. Use independent pairs on every reader and call. The outgoing pair carries the old resident parity.

This entire operation is its own inverse. The arriving bits have no effect on the target in the present encounter. A reader can use its new cell when later targeted. A repaired participant can then be a deciding reader. Holding the other reader and a fresh disagreeing target fixed, omitting the earlier repair can change the next result. See Collision.second_use and Bank.succession.

Let $J$ be the change in the target's spent bit. An observer who knows which reports met can score it directly,

$$
J=\mathbf1_{s_L=s_R}\big(\mathbf1_{s_T\ne s_L}-\mathbf1_{s_T'\ne s_L}\big).
$$

Reversing the encounter negates $J$. Interchanging the report names leaves $J$ unchanged. The polarity score $K=(2s_L-1)J$ instead changes sign under report exchange. A population can have positive mean $J$ and zero mean $K$.

For the whole population let $B$ count spent cells. Write $W$ for the number of mismatched pairs sent out minus the number received. On every path,

$$
J=W+\Delta B,\qquad C_T=\sum_{t<T}J_t=\sum_{t<T}W_t+B_T-B_0 .
$$

If the output pairs are recycled in a finite store, include that store's mismatches. The total change in the combined stock equals $C_T$. This is a pathwise limit on this particular mechanism. It measures parity changes. No conversion to joules is assumed.

## 2. The likelihood ratio survives hiding every cell

Start each report independently fair, fix the payloads, and sample the resident cells independently with the same spent probability $p$ as the arriving parities. Keep any fixed list of encounters and use its reverse in the reverse experiment, or use the uniform schedule in both directions. A visible film $f$ gives the participating roles and the before and after reports in order. Then

$$
\frac{\Pr(f)}{\Pr(f^{\rm rev})}
=\left(\frac{1-p}{p}\right)^{C_T(f)}.
$$

To see why, give each completed microscopic path the product weight of the initial cells and all arriving parities. Its inverse starts at the final cells and takes the departures back in reverse order. Uniform report weights, first raw bits and schedule weights cancel. The difference in the two counts of spent inputs is exactly the stock identity above. Every completion of the same film has the same ratio. Inversion pairs the completions bijectively, so summing them preserves it. At $p=1/10$ a net count of two makes the film 81 times as probable as its reverse.

FilmOdds.lean proves whole-population inversion, the stock identity and the sum over hidden completions at integer fresh-to-spent odds, using nonnegative $C_T$ and reversal for negative counts. This is a finite-time statement about the specified start. The depleted starts in the experiment below use a different law. The stationary result next requires neither start.

## 3. Why three fail and four suffice

With three members any agreeing pair are all the other members. Direct inspection gives
$$J=\Delta\mathbf1_{\text{all three reports agree}}.$$
It telescopes even with adversarial arrivals. At equilibrium each unanimous report pattern can have weight proportional to $a=1-p$ and each mixed pattern weight proportional to $p$, with independent resident cells of spent probability $p$. FourWitness.lean checks the gradient and invariance of these weights.

At four, begin with reports $++--$ on $A,B,C,D$ and all cells fresh. Use equal incoming pairs throughout.

| Readers | Target | Effect | $J$ |
|---|---|---|---:|
| $A,B$ | $C$ | $C$ joins the positive pair and spends its cell. | 1 |
| $A,D$ | $C$ | The readers disagree. The spent cell flips $C$ back. | 0 |
| $C,A$ | $B$ | The report stays put. $C$ recharges as a reader. | 0 |

Every resident coordinate returns. One of six departing pairs is unequal. The reverse requires that unequal pair. BankCycle.lean checks the entire return. A possible cycle by itself would leave open whether a stationary population ever uses it.

### A uniform test using four sampled individuals

Let $P$ be the pre-contact law of the full population, ordered triple and raw pairs. Let $Q$ be its image under the involution with the triple retained. Write $\delta=\operatorname{TV}(P,Q)$ and assume a stationary population law $\rho$. Full support of the input and stationarity ensure that an allowed move from a supported population ends in the support. In natural logarithms,

$$
D(P\Vert Q)=D(Q\Vert P)=\log(a/p)\,\mathbb E W
=\log(a/p)\,j,\qquad j=\mathbb E J.
$$

Indeed, inversion exchanges $P,Q$. In the expected log ratio the initial and final log population weights cancel in expectation, the label is unchanged and the raw log ratio is $W\log(a/p)$. At $p=1/2$ this gives $P=Q$ and hence $j=0$ by antisymmetry.

For $N\ge4$, append a uniformly sampled unused fourth member. This leaves $\delta$ unchanged. Write $x,y,z$ for the probabilities of one specified four-report pattern **together with its complement**, according as the minority size is zero, one or two. Uniform sampling makes these independent of the positions of the signs. No permutation symmetry of $\rho$ is needed. Thus $x+4y+3z=1$.

Compare a target changing from minus to plus against the reverse, always including the globally complemented event. In each row the last column uses a target cell independently spent with probability $p$.

| Other three reports | Selected readers | Predicted forward mass minus backward mass |
|---|---|---:|
| $---$ | $--$ | $E_0=px-ay$ |
| $--+$ | $--$ | $E_1=py-az$ |
| $--+$ | $-+$ | $G=p(y-z)$ |

Each absolute value is at most $3\delta$. The actual transition imbalance is bounded by $\delta$ because the two events are reversed by the gate. For either starting pattern event $A$, replacing the target cell with an independent sample costs at most $\delta$. To prove this, merely permute the four sampled roles **before** the hit so that the distinguished member reads. The pre-contact sampling law is unchanged after relabeling the event. Under the image law its new cell is independent of every post-contact report, so $\mathbf1_A(u-p)$ has expectation zero. This test has range of length one. Its expectation under the pre-contact law has absolute value at most $\delta$. Apply this once to each endpoint.

The two possible reader pairs in the last two rows are decisive. If $\delta=0$, then $y=z$ and $py=az$. For $0<p<a$ this forces $y=z=0$, and the first row forces $x=0$, contradicting normalization. Hence $j>0$. At $p=1/10$ the identity

$$
1=(x-9y)-2(y-9z)+15(y-z)
$$

gives $\delta\ge1/540$. The log-sum inequality on the event attaining TV reduces $D\ge2\delta^2$ to binary relative entropy, whose second derivative in the first argument is at least four. Since $\log 9<11/5$, we obtain $j\ge1/320760$. No conditioning on successful events or rare configurations entered this argument.

For each fixed finite $N$, every limit point of the time-averaged population laws is stationary, by telescoping the one-step update. Compactness therefore transfers the lower bound to the liminf of $\mathbb E C_T/T$ from **every** initial law. This does not promise that each individual time window is positive.

## 4. A stronger bound from the amount of local preparation

First run a comparison process that samples a fresh input law for the target on each call. Let $x$ of the $N=x+y$ reports be positive, $A=(N-1)(N-2)$ and $Z=NA$. Counting ordered triples gives

$$
U(x,y)=y[pA+(1-2p)x(x-1)],\qquad
\Pr(\Delta x=1)=U(x,y)/Z,\quad
\Pr(\Delta x=-1)=U(y,x)/Z,
$$

$$
\mathbb E[J\mid x,y]=\frac{(N-2)[(1+2p)xy-pN(N-1)]}{Z}.
$$

Even when this current is positive, the sequence of report configurations alone can obey detailed balance. Give each configuration weight proportional to $H(x)H(y)$ with $H(k)=\prod_{i<k}[pA+(1-2p)i(i-1)]$. The adjacent factors cancel the forward and reverse rates for each target. Remembering *which pair read the target* is operationally important.

At $p=1/10$, $V=(x-y)^2$ and $N\ge48$, the direct process satisfies

$$
\mathbb E[J-\Delta V/(2N)\mid x,y]\ge 1/40,\qquad
\mathbb E C_T\ge T/40-V_0/(2N).
$$

SteadyWork and WorkRate prove the polynomial inequality and induction over the full weighted tree. The direct comparison has no resident delay.

Now return to resident cells. Given all reports $s$, write $\theta_i(s)$ for member $i$'s conditional spent probability and $\eta=\mathbb E_{s,i}|\theta_i(s)-p|$ for a uniform index $i$. Swapping the target bit between its two values changes the adjusted score by at most three. Stationarity removes $\Delta V$, so $j+3\eta\ge1/40$.

Under $Q$, conditional on the label and all post-contact reports, the two readers' cells are independent Bernoulli-$p$ samples. Project $D(P\Vert Q)$ onto label, reports and those two cells. The chain rule discards a nonnegative term for the reports. Relative entropy from the product law is at least the sum of the two marginal divergences. Uniform roles, the binary inequality and Jensen give

$$
j\log 9\ \ge\ 2\mathbb E_{s,i}\operatorname{kl}(\theta_i(s)\Vert p)
\ \ge\ 4\eta^2.
$$

If $j\le1/8000$, then $24000\eta\ge199$ but $(24000\eta)^2\le39600<199^2$. This proves the stronger floor.

**What supplies the arrow?** Write $R'$ for all outgoing raw bits of a contact, $G$ for the incoming law, $S'$ for the outgoing population and $L$ for the label. The same divergence decomposes exactly as

$$
j\log(a/p)=D(Q_{R'}\Vert G)+I_Q(R';S',L)+I_Q(S';L).
$$

The three terms respectively measure how the emitted law changed, what the emissions reveal about the contact and its result, and what the resulting population reveals about the label. All incoming bits can be fair while this entire resource is carried by relationships. Access to correlated pairs, the separation of input and output, and random addressing are genuine assumptions.

## 5. A current without a shared answer

For a separate independent-sampling approximation use signs $\sigma=2s-1$, mean $m=\mathbb E\sigma$, spent fraction $v=\mathbb E u$, $r=\mathbb E(\sigma u)$ and $z=(1-m^2)/2$. Draw the three participant types independently from the current proportions. The contact table, in offers per member, gives

$$
\dot m=m(z-2v)-2zr,\quad j=z/2-(1-z)v,\quad
\dot v=j+2(p-v),\quad \dot r=\dot m/2+2pm-(2+z)r .
$$

The symmetric fixed point has $m=r=0$, $v=(2p+1/4)/(5/2)$ and $j=(1-2p)/5$. For $m\ne0$, put $D=2+4z-z^2$. Elimination gives

$$
p=\frac{z(4-z^2)}{4D},\quad
m=\pm\sqrt{1-2z},\quad r=\frac{2pm}{2+z},\quad
v=\frac{z(1+z)}D,\quad j=\frac{z^2(4+z)}{2D}.
$$

The right side for $p$ increases from zero to $1/8$ on $0\le z\le1/2$. Its derivative is $(z^4-8z^3-2z^2+8)/(4D^2)>0$. Substitution gives valid type fractions $(v\pm r)/2$ and $(1-v\pm(m-r))/2$. For the latter use $1-|m|\ge z$. At $p=0.10$ the two ordered solutions give $m\simeq\pm0.583$ and $j\simeq0.0735$.

For a local stability check write the characteristic polynomial as $\lambda^3+c_1\lambda^2+c_2\lambda+c_3$. On the symmetric solution the coefficients are $2(4p+13)/5$, $2(5p+3)$ and $15(8p-1)/8$. On the ordered solutions they are

$$
\frac{12+20z-7z^2}{D},\quad
\frac{(2-z)(10+15z+4z^2-3z^3)}D,\quad
\frac{(1-2z)(z^4-8z^3-2z^2+8)}D .
$$

The cubic stability conditions $c_i>0,\ c_1c_2>c_3$ hold on the ordered branches for $0<p<1/8$ and on the symmetric branch for $1/8<p\le1/2$. Below the transition the symmetric branch has $c_3<0$. Thus **the loss of collective order leaves a positive repair current** in this approximation. By comparison, independent direct input gives a central stability threshold of $1/6$ from the drift $m[(1-2p)(1-m^2)/2-2p]$. The delayed model distinguishes preparation from immediate use.

### Finite runs, all encounters included

Start 1,024 members evenly split, shuffled, with every cell depleted. Use eight seeds per setting, two consecutive windows of 120 offers per member and identical rules throughout. These are the second windows, totaling 983,040 encounters per row. The packet retains both windows and all 7,864,320 encounters in aggregate.

| Raw mismatch probability | Net repairs per offer | Mean absolute report imbalance | Successful repairs using a previously repaired reader |
|---:|---:|---:|---:|
| 0.100 | 0.08096 | 0.5507 | 85.76% |
| 0.125 | 0.13888 | 0.1705 | 80.44% |
| 0.150 | 0.13743 | 0.0867 | 77.20% |
| 0.500 | −0.00069 | 0.0241 | 41.86% |

The last column asks whether at least one reader's most recent **change of report** was a positive repair. It measures reuse. The control shows why a large reuse count cannot by itself establish a current. The runs do not establish a limit or permanent choice of sign.

## 6. Two driven currents on the Common World ring

CMXXXIV–CMXXXVIII report the path identity $\Delta D=2P-F$, with $D$ the sum of group signs, $P$ signed pivots and $F$ signed collision service. They also report a complete returning loop with $(P,F)=(-2,-4)$. The following extension assumes those properties and full support on a communicating class containing the loop.

Offer a reversible edge with the same proposal probability at its two ends. Encode the endpoints as zero and one in the direction of positive score. Exchange with one input parity by $(e,u)\mapsto(1-u,1-e)$. A negative endpoint crosses on fresh input, and the positive endpoint crosses on spent input. Give pivot and collision edges respective forward to reverse ratios $q^u,q^v$ for $q>1$ and integer $u,v$. Leave other moves unbiased. Keep the old eligibility condition symmetric under reversal. Then the stationary rates obey

$$
\bar F=2\bar P,\qquad
\operatorname{sign}\bar P=\operatorname{sign}(u+2v).
$$

Here is a finite proof for rational rates. Orient each labeled edge in the direction of its excess stationary traffic. Clear denominators and take one copy per excess unit. Starts and ends are permutations by stationarity. Multiply the strict forward traffic inequalities over this list. Every vertex weight cancels and a nonempty list forces $u\bar P+v\bar F>0$. Conversely, if all edges balance, multiplying equalities around the given loop forces $-2u-4v=0$. This proves the criterion. At cancellation the stationary tilt is proportional to $q^{-vD}$ relative to the original reversible measure.

CurrentDrive.lean proves the gate, the product argument, the loop obstruction and the two identities on balanced lists. A three-edge example with one pivot and two collisions gives $\bar P=4/135,0,-12/1045$ at $q=3$, $u=2$ and $v=0,-1,-2$. **Proposed ring test.** Replay the physical 30 calls with a retained raw parity per proposed edge. Tune through $v=-1$. Verify all work bits on the return and count rejected calls. Update in XXIV. The gate has now been replayed on the physical lift for this proposal word, and the driven ten-packet stationary law has been computed numerically. Uniform estimates on the driven population at large sizes remain open.

## 7. Proof boundary and tasks for the other branches

* **Lean.** Collision, Recharge, BankCycle, FilmOdds and FourWitness check the local map, inversion, stock, visibility, closed examples and finite identities. The four-sample TV projection, entropy chain rules, stationary and time-average arguments are written mathematics. FourWitness.all_sizes and BankBound.stationary_floor take the resulting numerical inequalities as hypotheses. BankMean checks the product-table expansion and necessary fixed-point algebra with cleared denominators. The real-variable analysis, stability and any convergence to the drift model are outside Lean.
* **System Theory and Recursion.** Replace uniform addressing by routes repaired through the same local contacts. To reuse the four-sample proof, establish that the needed alternative reader pairs remain available with controlled probabilities. Route selection correlated with resident cells could invalidate the sampled-role argument.
* **Shared Past.** The separate LivingGate construction propagates a prepared relation around a moving vacancy. It preserves a mismatch as well. Test whether the parity exchange can repair that relation without disturbing the old payloads or using a hidden controller. No composition theorem between these two models is claimed.
* **Common World and Gravity.** Distinguish the return of preparation from the return of its source. Count the incoming and departing pair correlations, all failed offers and any ancillary stock. Determine whether encounters can build the apparatus that taps an independently specified gradient. The present model assumes the members, interaction, roles and access to the source. It gives no derivation of matter, spatial locality or a cosmological arrow.

### Related work

The direct report marginal for $p\le1/2$ has the update probabilities of the two-neighbor voter process with independence probability $2p$. See P. Nyczka, K. Sznajd-Weron and J. Cisło, *Phase transitions in the q-voter model with two types of stochastic driving* (2012), arXiv 1204.3151. On reversible information reservoirs see D. Mandal and C. Jarzynski, *Work and information processing in a solvable model of Maxwell's demon* (2012), arXiv 1206.5553. For path probability ratios see G. E. Crooks, *Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences* (1999), Physical Review E 60, 2721–2726. The present construction uses a classical information count. It makes no claim of priority or physical heat measurement.
