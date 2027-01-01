# Why do the same two bodies meet again?

Two bodies pass on a line. Each bounces off one outsider. They meet again and pass. How likely are they to do it once more?

| Return number | Chance of reaching it from the start | Chance given the previous returns |
|---|---:|---:|
| 1 | 7/36 | 7/36 |
| 2 | 17/324 | 17/63 |
| 3 | 14/2916 | 14/153 |
| 4 | 63/26244 | **1/2** |

After three successes the odds of another have more than doubled from launch. Nobody aboard either body has kept a list of partners. **The approaching outsiders have crossed a trail left by earlier turns.**

[First four counts](../distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L106) · [Check the whole sequence](../distinctions-lean/Distinctions/Observer/RallyGasRuns.lean#L195) · [Count completed jobs once](../distinctions-lean/Distinctions/Observer/RallyGasJobs.lean#L55) · [Compare a four-mark gas](Travelers.md)

## How to play one round

Draw two families of straight paths, one going right and one going left. Write a mark 0, 1 or 2 on each. At a crossing the bodies switch paths if exactly one incoming mark is 2. Otherwise they pass. The marks on the straight paths follow this reversible table.

| Inputs | Outputs |
|---|---|
| 00, 22 | 22, 00 |
| 01, 10 | 10, 01 |
| 02, 12 | 12, 02 |
| 20, 21 | 21, 20 |
| 11 | 11 |

In the [gate definition](../distinctions-lean/Distinctions/Observer/RallyGas.lean#L192), the three marks are called a, b and t. The table reads the right-going path first.

At the opening choose the two incoming marks independently and fairly from 0 and 1. Each new outer path starts with an independent uniform mark from all three. If the opening is 00, each body gets a 2. Four of the nine possible exterior pairs make both bodies turn. Each of the other three openings leaves two low marks. Just one exterior pair works in each case.

That gives seven returns in 36 trials. [All seven pass at the reunion](../distinctions-lean/Distinctions/Observer/RallyGas.lean#L218). Each side turns in five of twelve trials, so pairing the sides independently gives only $25/144$. The excess is $1/48$.

Could a different update improve that excess? [The bound](../distinctions-lean/Distinctions/Observer/RallyGas.lean#L159) assumes a reversible, mirror-symmetric gate on three marks. The turn rule must be symmetric, preserved by the gate and always allow low pairs to pass. Exactly [24 gates](../distinctions-lean/Distinctions/Observer/RallyGas.lean#L469) gain anything in this test. Every one attains the bound and [16 also guarantee the return pass](../distinctions-lean/Distinctions/Observer/RallyGas.lean#L521).

## The next outsider has a past

Keep the marks along one side in order, oldest first. Run the next outsider through them. Each crossing writes a new mark and sends the outsider on with a possibly changed mark. The last crossing must be a bounce. Its traveling output goes to the center to meet the output from the opposite side.

Start with 00. Each side now has a 2. A successful turn leaves that 2 in the trail. Any outsider crossing it comes out low. So the next center must emit another pair of 2s if the run is to continue. Only 00 can do that here. At the *last* turn we can drop this condition. With two trailing 2s every exterior letter works.

Start instead with any other eligible pair. A low mark needs an approaching 2 to turn. The center receives 22 and emits 00. The same rule then applies again.

### Where Fibonacci enters

For a side launched with 0, two constrained turns leave the word 010. After five turns there are five possibilities. Read each row below from left to right and then append 010.

| First | Second | Third | Marked positions |
|---:|---:|---:|---|
| 2 | 0 | 2 | None |
| 1 | 0 | 2 | First |
| 2 | 2 | 2 | Second |
| 2 | 0 | 1 | Third |
| 1 | 0 | 1 | First and third |

The allowed digits alternate by position. In the first and third columns 1 counts as marked. In the middle column 2 counts as marked. Neighbors cannot both be marked. Leave the first position plain and one position drops out. Mark it and the next position is forced, so two positions drop out. That gives the Fibonacci recurrence.

Why should a rule about neighboring digits keep working through arbitrarily many crossings? Lean runs [two readers in parallel](../distinctions-lean/Distinctions/Observer/RallyGasReader.lean#L166), one on each side of the same row of gates. The proof tracks the traveling mark too. It shows that a permitted row carries accepted inputs to accepted outputs and checks the converse.

[Counting the inputs of every gate](../distinctions-lean/Distinctions/Observer/RallyGasCount.lean#L111) then establishes the distribution of *entire trails*. This step rules out a counting error that a list of possible words would miss. Two paths to the same word would have to be counted twice.

Let $F_0=0$, $F_1=1$ and $F_{k+2}=F_{k+1}+F_k$. A side launched with 0 or 2 has $F_k$ constrained histories after $k$ turns. Launch 1 changes the first position's rule. Its count $B_k$ satisfies [$B_k+F_k=3F_{k-1}$](../distinctions-lean/Distinctions/Observer/RallyGasFib.lean#L59) for $k\ge2$.

The high opening contributes $9F_{k-1}^2$ because the last exterior pair is free. The other three contribute $B_k^2+2B_kF_k$. These counts give the tail probability for the number $K$ of consecutive returns before a miss.

$$
\Pr(K\ge k)=\frac{18F_{k-1}^2-F_k^2}{4\cdot9^k},\qquad k\ge2.
$$

Every finite run length [can be reached](../distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L78). The chance of reaching $n+2$ returns is at most $2^{-n}$.

The mean is **631/2475**. The [error bound](../distinctions-lean/Distinctions/Observer/RallyGasMean.lean#L60) puts the sum through return $n+1$ within $2^{-n}$ of this fraction. Lean proves the finite inequalities by tracking the exact remainder.

## When do two passes count as one job?

Suppose a pass supplies half a swap and a bounce leaves the signal with its owner. Two passes finish the exchange. A run of three passes has two overlapping pairs. Charging both would spend the middle pass twice.

Change the scoring rule. Start only on 00 or 11. Finish only on 01, 10 or 22 with one bounce apiece between passes. These [intervals cannot overlap](../distinctions-lean/Distinctions/Observer/RallyGasJobs.lean#L28) along either body.

Among 81 uniform input quadruples there are 18 starts and three completed jobs. The completion rate given a start is $1/6$. Skipping the opening update gives $1/9$ and independently pairing outgoing histories gives $1/12$.

The three finishes count gross service. Keep both exterior outputs and [reverse all four mark updates](../distinctions-lean/Distinctions/Observer/RallyGasJobs.lean#L67). There are also three reversed trials, disjoint from the forward ones. If each reversed trial undoes a job of equal value, [the credits cancel](../distinctions-lean/Distinctions/Observer/RallyGasJobs.lean#L80) before charging the 15 unsuccessful starts. Whether a physical reversal actually undoes useful work depends on the signals and their owners.

## A second way to favor a past partner

Give each of $n$ bodies two sockets. A transfer moves one unit from an occupied socket to an empty one. Four bodies start half full. Compare transfers AB and CD with transfers AC and BD. Each body's load has the same distribution in both experiments. The population histogram also agrees. In the first experiment A and B must now have opposite loads. In the second they have opposite loads half the time.

That difference doubles the chance that AB is the next inter-body transfer involving either one, from $1/[2(n-1)]$ to $1/(n-1)$. The [finite waiting bound](../distinctions-lean/Distinctions/Observer/RallyAgain.lean#L472) allows unrelated transfers while the pair waits. A separate [fixed-time calculation](../distinctions-lean/Distinctions/Observer/RallyAgain.lean#L392) includes internal transfers at half filling.

Both models grant a contact mechanism. The line calculation starts with ordered paths and independent boundary marks. Lean counts their crossing histories. It leaves the derivation of that geometry, the stationary sampling law and a positive balance after replacement costs open.
