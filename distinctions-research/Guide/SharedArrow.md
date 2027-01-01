# Can a common record pick a direction of time?

Two people stand at opposite ends of a tape. They read towards each other. At each gap they must give the same answer to a question about four letters. A correct answer can describe **either side** of the gap.

For example, take the letters $0,1$ on the left and $1,1$ on the right. The question is whether the two letters differ. The left reader can say yes. The right reader can say no. Each has a defensible answer. Together they fail.

Now try $0,1$ and $1,0$. Both pairs differ. Disagreement would be a failure, and so would two noes. This gives a test of shared records that makes no reference to which end came first.

[Try both readers on every short tape](../Reader/arrow.html) · [Read the Lean theorem](../distinctions-lean/Distinctions/Observer/ReturnWord.lean#L111)

## How often can opposite readers agree?

Take a fair word of $K+3$ independent bits. Slide the gap by one letter after each test. A reader can use everything already seen. Fix each reader’s private data independently of the word. Any new contact with an old letter changes the problem.

The [opposing readers theorem](../distinctions-lean/Distinctions/Observer/ReturnWord.lean#L111) bounds the fraction of words on which both readers agree and pass every test.

$$
\Pr(\text{success})\ \le\ \left(\frac{1+\sqrt5}{4}\right)^K.
$$

For 100 tests the ceiling is about $6.25\times10^{-10}$. This is the probability of success **given opposite launches**. Inferring a launch direction from survival also requires a launch distribution and a lower bound on success in the aligned case.

### Where the golden ratio enters

Write $P$ and $F$ for the pair parities, and $Y$ for a common report. Put $M=Y\oplus P$ and $N=Y\oplus F$. Each is a bit recording a mismatch. The only forbidden combination is $(1,1)$.

Use the following scores, with $\varphi=(1+\sqrt5)/2$. The forward reader chooses the row using $M$. The backward reader uses the same table with the indices exchanged.

| Forward score | $N=0$ | $N=1$ |
|---|---:|---:|
| $M=0$ | $1$ | $\varphi-1$ |
| $M=1$ | $\varphi$ | $0$ |

Two facts do the work. Each row sums to $\varphi$. On every allowed pair the two readers’ scores multiply to one, since $\varphi(\varphi-1)=1$.

To score the left reader on **every** word, use its own proposed answer to compute both mismatches. Do the same for the right reader. They may be proposing different answers on failed words. On a successful word their answers coincide and the product rule applies.

Flip the last of the four letters. The left reader’s row and all earlier scores stay fixed. The column flips. Pairing the two words therefore multiplies the average score by $\varphi/2$ at this step. The right reader pairs words by flipping the first letter instead.

After $K$ steps the two products of scores each average $(\varphi/2)^K$. Their arithmetic mean is at least one on every successful word and nonnegative elsewhere. This proves the bound even though consecutive tests share three letters.

[Pair the histories](../distinctions-lean/Distinctions/Observer/ReturnPath.lean) · [Allow a penalty for failures](../distinctions-lean/Distinctions/Observer/ReturnTransfer.lean) · [Attain the weighted bound with two different reference laws](../distinctions-lean/Distinctions/Observer/ReturnTight.lean)

## What if the readers arrive prepared?

Let a station carry information about the tape before it starts. Measure each endpoint cost as relative entropy against a specified reference law, in bits per test. A fair reference must allow the hidden letter to flip while leaving the current prediction and previous scores unchanged.

Choose a cut uniformly. Write $u$ for the probability that the two answers differ and the station uses the right one. Write $e$ for the probability that it gives an invalid answer. The left and right costs are bounded below by $f(u,e)$ and $f(1/2-u,e)$ respectively, where $h$ is binary entropy in bits.

$$
f(u,e)=h(u+e)-\frac{h(2u)+h(2e)}2.
$$

The [prediction code](../distinctions-lean/Distinctions/Observer/ReturnCode.lean) uses the observed mismatch to predict the hidden parity. Its mean log score gives exactly this entropy gap. The [finite classical bound](../distinctions-lean/Distinctions/Observer/ReturnInfo.lean#L69) charges that gain to the change from the reference law. [Reversing the scan](../distinctions-lean/Distinctions/Observer/ReturnStation.lean) gives the second bound from the same observations.

### The strict inequality matters

Suppose every station has error at most $\epsilon$ and adjacent reports disagree with probability at most $\delta$. Set $a=1/4-\delta/2$ and assume $0\le\epsilon<a$. Give each station an allowance $c<f(a,\epsilon)$ at **one** end. Each may choose which end. On a connected graph they must all choose the same one.

The proof uses [strict concavity](../distinctions-lean/Distinctions/Observer/ReturnGap.lean) to divide the possible preferences into two intervals. Opposite choices would force neighboring $u$ values more than $\delta$ apart. [Propagate the choice along a path](../distinctions-lean/Distinctions/Observer/ReturnArrow.lean#L67) to obtain a common direction and a positive cost difference at each station.

At zero error and perfect agreement the threshold is

$$
\kappa=\frac34\log_2(4/3)\approx0.311278\quad\text{bits per test}.
$$

At equality, prepare a cell that chooses the common answer when both pairs agree. On conflicts let all stations share a fair choice. The cells are correlated with the word. The [first three letters and all the four-letter parities](../distinctions-lean/Distinctions/Observer/ReturnSeed.lean) are independent coordinates. A [product of prepared cells](../distinctions-lean/Distinctions/Observer/ReturnExact.lean#L84) attains the same cost at both ends. That is why the claim needs a strict inequality.

## Where the physical question begins

A [thermal balance](../distinctions-lean/Distinctions/Observer/ReturnHeat.lean) requires the ratio of the two reference weights to be $\exp(-\beta Q)$ on each history. Under that hypothesis, a difference in endpoint costs measures mean energy transfer in the chosen direction. A physical interpretation still needs a bath, explicit work accounting and a model that supplies those reference laws.

The path proofs use definite classical readouts. A quantum station may admit several incompatible measurements. Extending the information bound to that setting requires a separate argument.

A returning letter can also clear its own report. Read [when that saves storage](Echoes.md) and [how far the gate must reach](ReturningRecords.md). A [two-visit return](Home.md) gives an example with a prepared launch. Can the same encounters repair the preparation and keep the inherited job alive?
