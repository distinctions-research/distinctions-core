# What changes when one connection is reversed?

Cross the leads on a route that the machine will leave unused. The reader can see the entire signal, both leads included. It gets no wiring diagram. There is only one safety rule for a crossed connection. The marker may stay put, but it must never move to the wrong address.

Now require each job to move the marker at least half the time on ordinary wiring, on average over launches. Under the assumptions below, even that limited safety rule forces **exactly three routes of equal weight**. Allow a shortfall in service and a surprise appears. Testing every pair of jobs can miss a failure that three jobs expose together.

[Start with the jobs](../distinctions-lean/Distinctions/Observer/RawPairs.lean#L43) · [Exact result](../distinctions-lean/Distinctions/Observer/RawService.lean#L109) · [Sharp scalar threshold](../distinctions-lean/Distinctions/Observer/RawScore.lean#L352)

## Two jobs that leave the same route unused

At a fixed payload, route $i$ has three mutually orthogonal signals of squared norm $w_i$. Call them the hit $h_i$, the ordinary miss $f_i$ and the crossed miss $f'_i$. Assume at least three routes and $\sum_i w_i\leq1$. The orthogonality is an input about the leads. Simply relabelling an entire device would fail to give this experiment.

Job $i$ replaces one miss by a hit in a shared background. One contraction $K$ collects every moving output, and different jobs have orthogonal destination slots. Choose two jobs that both miss route $r$. For either job the ordinary output minus the crossed output is $K(f_r-f'_r)$. Safety puts this difference in both slots. [It has to vanish](../distinctions-lean/Distinctions/Observer/RawPairs.lean#L55).

Since $Kf_r=Kf'_r$, the moving output is unchanged if we replace $f_r$ by the midpoint $(f_r+f'_r)/2$. This halves its squared norm. Subtracting two jobs cancels the background. If the shortened route differences $h_i-(f_i+f'_i)/2$ are orthogonal across routes, the sum of the two move probabilities is [at most](../distinctions-lean/Distinctions/Observer/RawPairs.lean#L77) $3(w_i+w_j)/2$.

Let $\delta\geq0$ measure the shortfall in service. For any tolerance $t>0$, assume a finite weighted sample of launches in which **each** ordinary job moves with mean probability at least $(1-\delta-t)/2$. The reader and background may vary between launches. Keep the payload and weights fixed. Constructing these averages on an infinite network remains open.

Send $t$ to zero and sum the pair bounds to obtain $p(1-\delta)\leq3$ for $p$ routes. Below $\delta=1/4$ there must be three. At $\delta=0$ every pair has combined weight at least $2/3$, so every weight is exactly $1/3$. For each pair the scalar score

$$
C_{ij}=2w_iw_j(1-w_i-w_j)
$$

is then $2/27$. This is a per-payload result. To interpret this scalar as an observed return score one must justify the sector representation of the device.

## A counterexample worth doing by hand

Take $\delta=1/5$ and $(w_1,w_2,w_3)=(7,7,1)/15$. The smallest pair sums to $8/15$. Multiplying by $3/2$ gives $4/5$, exactly the required $1-\delta$. Every pair passes the numerical bound. Yet $C_{12}=98/3375<1/16$.

The missing experiment compares a combination of all three jobs. Use coefficients $(1,1,-2)$. Their sum is zero so the background still cancels. Twice the required mean squared output is $(1-\delta)(1+1+4)=24/5$. Twice the available squared input after compression is $3(7+7+4)/15=18/5$. The triple fails. [Lean checks this counterexample](../distinctions-lean/Distinctions/Observer/RawScore.lean#L301). These weights refute a shortcut in the proof. They cannot describe a reader satisfying the full test.

[Keeping every contrast](../distinctions-lean/Distinctions/Observer/RawService.lean#L85) with coefficients $(u,v,-u-v)$ yields a quadratic inequality on the plane. Call the three weights $x,y,z$ and write $\ell=x+y+z$. The [exact criterion](../distinctions-lean/Distinctions/Observer/RawScore.lean#L198) is

$$
1-\ell+\sqrt{\ell^2-3(xy+yz+zx)}\leq\delta.
$$

Completing the third weight to $1-x-y$ costs at most the unused mass. A [factorization of the cubic excess](../distinctions-lean/Distinctions/Observer/RawScore.lean#L66) then gives, for $0\leq\delta<1/4$,

$$
C_{ij}\geq\frac{2(1+\delta)^2(1-2\delta)}{27}.
$$

The [launch theorem](../distinctions-lean/Distinctions/Observer/RawService.lean#L121) reaches this bound from the job model. Among admissible scalar triples it is sharp, with weights $(1+\delta,1+\delta,1-2\delta)/3$. The strict guarantee above $1/16$ ends exactly at $\delta=(3\sqrt5-5)/8$, about $0.213525$. The [mixture bound](../distinctions-lean/Distinctions/Observer/RawScore.lean#L263) averages sector scores. Constructing a physical reader that attains the scalar bound is a separate problem.

## A different comparison using frequencies

Can you tell whether a phase slipped forwards or backwards? Plug independent tone sources into separate sockets. Keep the **complex overlap** with a reference and average coherently to isolate terms of total frequency zero. This experiment has its own assumptions. Its link to crossed wires is the risk of relying on pairs.

Two identical inputs at the same tone have [equal responses](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L55) under opposite phase slips. Different inputs can distinguish the slips. For three tones $j,k,j+k$ and a phase with nonzero imaginary part, equality instead requires

$$
a_j a_k b_{j+k}=b_j b_k a_{j+k},
$$

where $a_n,b_n$ are the powers at frequencies $+n$ and $-n$. This identity still makes sense when a sign is absent.

| Test | What follows | Limit |
|---|---|---|
| [Every triple $(1,k,k+1)$](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L171) | After one global choice of sign, $b_n=r^n a_n$ with $0\leq r\leq1$ and $a_n>0$. | Both powers are nonnegative and each positive tone is active. The test leaves the global reversal free. |
| [One triple $(1,1,2)$ plus both pace equations](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L215) | If some tone is imbalanced, one sign vanishes at every positive tone. | Exchange alone also allows equal powers at the two signs. |
| [Same two-tone pulse on three sockets](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L283) | For profiles $Aw_n,Bw_n$ with both tones present, a quarter turn admits only $A=0$, $B=0$ or $A=B$. | This comparison uses the imaginary part of an overlap. Intensities alone discard it. |
| [Exact finite averaging](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L397) | Seven phases suffice to keep frequency zero and kill every other integer from $-6$ through $6$. [Seven are necessary](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L405) even with complex weights. | For the prescribed triple $(1,1,2)$ alone, [three phases suffice](../distinctions-lean/Distinctions/Observer/ToneExchange.lean#L388). |

This classifies specified overlap tests. A common physical vacuum, a thermal state of a full system and a universal coupling would all require further evidence.

[Previous · The cost of a reliable handoff](REPAIR.md) · [Methods](../maps/METHODS.md) · [Open problems](../maps/PROBLEMS.md)
