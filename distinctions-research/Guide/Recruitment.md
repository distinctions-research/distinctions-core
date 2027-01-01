# The delivery that trains the next reader

Send a parcel to one of four ports. A correct delivery will pay for three tries. Can a group with no common sense of direction learn the job, cover its costs and replace every member who knew how to do it?

**Yes, in a well-mixed population with a steady supply of charged material.** A successful delivery installs a new reader. The same exchange can also run backward. Accounting for the reverse traffic gives a surprise. A team that starts in perfect agreement and earns a profit on its first attempt can have very little time left.

[Run a population](../Reader/population.html) · [Read the finite theorem](../distinctions-lean/Distinctions/Observer/SustainWindow.lean) · [Check the arithmetic](../tools/check_population.py)

## An experiment with 1,024 positions

Give the population 32,001,024 units of credit. It can never hold more. On each attempt a mixer draws three distinct positions, two to help and one whose occupant might leave. Everyone is eligible for every role. Each attempt costs one unit. A forward transfer earns three, a reverse transfer costs three more. The account settles after each attempt.

Start with any arrangement of signs. When 960 readers first agree, mark the occupants for an audit. The marks have no effect on the population. Imagine an observer outside the experiment keeping a pencil tally.

| What the auditor checks | Requirement |
|---|---|
| Startup | Reach 960 readers of either sign within 8,000,000 attempts. |
| Service | Keep at least 896 readers of that same sign for the next 4,294,967,296 attempts. |
| Solvency | Settle every bill without going below zero. Excess income above the cap is lost. |
| Turnover | Within the first 200,000 service attempts, replace **everyone** who was present at launch. |
| Production | In the remaining attempts, make at least **1,420,922,091** more forward transfers than reverse transfers. |

With an independent charge probability of 63/64 per attempt, the chance of failing **any** check is less than $2.4\times10^{-9}$. This is a bound on the whole experiment. The [Lean proof](../distinctions-lean/Distinctions/Observer/SustainCohort.lean) follows the same draws for every test. It counts the sales after turnover and charges for every failed attempt. The [numerical certificate](../distinctions-lean/Distinctions/Observer/SustainExample.lean) rounds powers upward.

Change the charge probability to nine in ten. Give the group the same initial reserve, unanimous signs and unlimited space to save its profits. Its first attempt earns $1/20$ on average. Its expected lifetime, even with these advantages, is at most **512,041,024 attempts**. Lean proves this bound for every truncation of the lifetime. Taking the increasing limit gives the expectation.

## What the load asks for

Three independent, fair binary marks arrive with a load. Call them $h_1,h_2,h_3$. The correct port records which of the first two differ from the third,

$$
(h_1\oplus h_3,\quad h_2\oplus h_3).
$$

The load responds at that port. A reader sees its own mark through a private sign. An effective sign of one flips the reading. The two helpers have signs $y,z$. A newcomer brings two independent fair bits $a,b$ and probes with $a$. Apply the same pair of differences to the three readings. The chosen port is displaced from the right one by

$$
(y\oplus a,\quad z\oplus a).
$$

The load accepts exactly when $y=z=a$. For example, if all three flip the marks, both differences still come out right. This is why no one needs to decide which end of a sign is up.

A reader holds a private axis and a correction. Its effective sign is their XOR. On a charged hit, install the newcomer as $(b,a\oplus b)$. Its effective sign is now $a$, so both helpers have a compatible colleague for the next job. Export the old reader as (effective sign, private axis). The load transfers two pending jobs by a swap. The gate does not inspect their contents.

A spent bit makes the **incumbent** the probe. If its sign agrees with both helpers, perform the same exchange and recharge the bit. An arbitrary newcomer can enter on this branch. A miss in either direction changes nothing at the gate. The charge and probe convention makes the second application undo the first, even on inputs far from agreement. The charge transfer, material exchange and job swap are [one permutation](../distinctions-lean/Distinctions/Observer/SustainGate.lean). The bank, mixer and replacement of the surrounding material are outside this permutation.

### Where the information lives

Fix the three signs. Each triple of readings has exactly one triple of marks that produces it. With uniform marks the readings have the same distribution for every population, including unanimous and evenly split groups. [Two worlds can present identical readings and have opposite delivery outcomes](../distinctions-lean/Distinctions/Observer/SustainSupply.lean).

A blind four-port guess succeeds one time in four. A reader who knows both helper signs and sees all three masked readings can still hit at most half the time. Flip the newcomer’s probe and its pilot together. All readings stay fixed, but the correct address changes. The rule reaches this limit when the helpers agree. [The bounds allow randomized guesses](../distinctions-lean/Distinctions/Observer/SustainBridge.lean).

This is a particular kind of preparation. Ordinary work builds a population of interchangeable, compatible readers. The port response, the wiring that compares differences, the fair incoming marks and the possibility of exchanging jobs are given. If the switch could inspect the unmasked marks before routing, the guessing problem would disappear.

## From one encounter to a population

Write $k$ and $l$ for the sign counts, $N=k+l$, $M=k-l$ and $e$ for the chance of a spent supply bit. Two distinct helpers agree with probability $S$. All three incumbents agree with probability $(3S-1)/2$. Counting [ordered triples](../distinctions-lean/Distinctions/Observer/SustainCounts.lean) gives

$$
S=1-\frac{2kl}{N(N-1)},\qquad
f=\frac{(1-e)S}{2},\qquad b=\frac{e(3S-1)}2 .
$$

Here $f$ and $b$ are the forward and backward rates. The expected net deliveries $J=f-b$ and change in count obey

$$
2J=(1-4e)S+e,\qquad
2\,\mathbb E[\Delta k]=
\frac{M}{N}\left(\frac{kl}{(N-1)(N-2)}-e\right).
$$

The [joint distribution](../distinctions-lean/Distinctions/Observer/SustainJoint.lean) has seven outcomes. A forward or backward transfer can raise, lower or preserve the count. The seventh outcome is a miss. Losing an incumbent whose sign matches its replacement matters just as much to the turnover test as a change of sign.

### Starting from a tie

At an exact tie the expected count change is zero. Random steps still increase $M^2$ on average. A sharper argument uses $1/(M^2+12N)$, which [contracts](../distinctions-lean/Distinctions/Observer/SustainGrowth.lean) while both signs have more than one sixteenth of the sites. This gives a startup allowance of order $N\log N$ for fixed confidence. We hold four units per possible startup attempt because a reversal is the largest debit.

### Staying in business

Take $N=32n$ for a positive integer $n$, spent probability $1/64$, startup deadline $H$ and initial reserve and cap $4H+R$ with $R\ge0$. Once a sign reaches $30n$, follow that sign for $T$ more attempts. Require all launch occupants to leave by attempt $W$ of service, with $0\le W\le T$.

Inside the strip from $28n$ to $30n$, the chance of adding a reader of that sign is at least twice the chance of losing one. Anywhere above the lower threshold, the forward rate is at least $3/8$ and the reverse rate is at most $1/64$. For cash $z$, the two quantities $2^{28n-k}$ and $(20/21)^z$ measure proximity to failure. Their expected sum can rise a little when the count starts above the strip or the bank discards earnings. The [service bound](../distinctions-lean/Distinctions/Observer/SustainService.lean) charges for both effects on every attempt.

Each original occupant has at least a $1/(6N)$ chance of leaving at the next attempt, whatever the current signs. [Tracking the survivors](Turnover.md) and combining the bounds gives the following upper bound on the chance of failing any requirement.

$$
\underbrace{(1+N/12)(1-1/(320N))^H}_{\text{late start}}
+(T+1)\underbrace{\left(2^{-2n}+(20/21)^R\right)}_{\text{lost sign or cash}}
+\underbrace{N(1-1/(6N))^W}_{\text{incomplete turnover}} .
$$

During the last $T-W$ attempts, the account can contribute at most its cap. The remaining cost requires at least $(T-W-4H-R)/3$ net deliveries. The [formal statement](../distinctions-lean/Distinctions/Observer/SustainCohort.lean) uses the actual cash at turnover for the quota. The audit follows all original occupants to their first exit. A later occupant with the same bits is still a replacement.

Set $R=N$, $T=2^n$ and choose $H,W$ large enough multiples of $N\log N$. The bound tends to zero. The cap can pay for a vanishing fraction of the service window. One attempt is one encounter in the whole population. A time unit with $N$ such encounters gives a positive net delivery rate per site. The mixing law supplies this opportunity rate if time is measured that way.

### What the first profits spend

At complete agreement with $e=1/10$, $f=0.45$ and $b=0.10$. The first expected payment after costs is positive. But the reverse exchanges introduce readers who can disagree. To price the resulting loss, put

$$
X=N^2-4e(N-1)(N-2),\qquad
p=\frac{3(1-4e)(N-2)}{2X}.
$$

For this value of $e$ and $N\ge128$, the expected change of $z+pM^2$ is at most $-1/16$ at **every** composition. The [identity](../distinctions-lean/Distinctions/Observer/SustainTariff.lean) leaves a penalty proportional to $(M^2-X)^2$. The [duration proof](../distinctions-lean/Distinctions/Observer/SustainDuration.lean) bounds the expected number of attempts through the first deficit, truncated at any horizon, by $16(z_0+4)+24N$. The extra four covers the final possible overdraft.

## Can the gate also refill its own supply?

Count the charged bits in stock as $F$. Every successful forward transfer uses one. A reverse transfer restores one. Before clipping, each attempt lowers $z+3F$ by exactly one unless charge enters from outside. Thus [even perfect recycling](../distinctions-lean/Distinctions/Observer/SustainSupply.lean) buys at most $z_0+3F_0$ paid attempts. An operation that finishes with both stocks undiminished must bring in at least one net charge per three attempts. This is a conservation law for the stated tariff. A physical energy cost would require a model of the source.

Two other costs matter. A statistically compatible stranger can do the helper’s job here. [Finding a particular earlier partner](Places.md) requires a surviving relationship. And if the only service worth paying for were a [late verdict on a second trip](Reunion.md), the gross return in that model would be at most 3/64 of the toll at spans of at least two. The next task is to derive recurring contact and useful work together, while counting the cost of preparing the material that makes them possible.

[Where a place begins](Places.md) · [The price of reliable evidence](Evidence.md) · [What remains open](Frontier.md)
