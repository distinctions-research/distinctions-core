# When a repaired pair loses its advantage

Two jobs meet with their quantum channels intact. Watch the same two jobs, even if they swap places. Which pair is more likely to meet again two ticks later?

| What the observer has checked | Difference 1 | Difference α |
|---|---:|---:|
| At the opening | **13/32** | 12/32 |
| Three further reunions, both channels back | 47/128 | **48/128** |
| Also require both original marks | **13/32** | 12/32 |

The ordering flips in the middle row. Both jobs recovered their channels. They even recovered the original difference between their marks. Yet the *particular marks* carrying that difference have changed. This is enough to change what happens next.

## Follow the marks

In this gas each mark is two bits, written as 0, 1, α or η. Addition is XOR. A low mark is 0 or 1. A central encounter sends the two jobs out to opposite sides. They meet again in two ticks if both side encounters reflect them. Count only consecutive reunions and stop at the first miss. At each round take the sixteen ordered pairs of flank differences to be equally likely given the past. The first mark is initially uniform at fixed difference.

For difference 1, a low pair leaves the center high. Each side can then reflect in two ways, giving four successful flank pairs. A high pair leaves low, giving nine. For difference α one job leaves low and the other high, giving six either way.

After three rounds the [complete census](../distinctions-lean/Distinctions/Observer/RallyLostAudit.lean) keeps only histories with both channels restored. Each row starts with $4 \cdot 16^3$ histories. Low and high refer to the first job at the final cut.

| Difference | Original, low | Original, high | Changed, low | Changed, high |
|---|---:|---:|---:|---:|
| 1 | 24 | 24 | 16 | 0 |
| α | 24 | 24 | 4 | 4 |

Those sixteen extra histories all leave the first pair on its weaker side. Its next chance is $(40 \cdot 4 + 24 \cdot 9)/(64 \cdot 16) = 47/128$. Requiring the original marks removes precisely that imbalance.

[The local law](../distinctions-lean/Distinctions/Observer/RallyLostGas.lean) tracks both marks and both Pauli exponents modulo phase. The invariant in `restored_gap` gives the original difference whenever both exponents vanish. [The third-round count](../distinctions-lean/Distinctions/Observer/RallyLostThird.lean) uses a shortcut. After two rounds there is exactly one candidate for the last two differences that can cancel both exponents. It must still pass the reflection test.

## How long does regeneration last?

Choose any positive round and keep only histories that return both marks and both channels at that round. You recover the original uniform distribution of the four ordered pairs. This also works if you exclude every earlier full return.

The [proof by reversal](../distinctions-lean/Distinctions/Observer/RallyLostReverse.lean) pairs histories at every length. A central encounter is its own inverse. So is a pair of successful flank encounters with the differences held fixed. Reverse the list of flank pairs, move the observation cut across the center and shift the two frame origins by the opening difference. Every legal step runs back, with the initial high bit flipped. An earlier full return would correspond to an interior full return in the opposite direction. Flipping both low bits supplies the other symmetry. Together these operations connect all four openings.

The conditioning event always has positive weight. For a one-round return, use the opening difference on both flanks. For a longer first return, use the other active difference on both flanks, wait at the displaced state by repeating the opening difference, then repeat the other difference once to come home. See `first_possible` in the census file.

## How many reunions before a miss?

Let $K$ count additional consecutive reunions. The [survival recurrence](../distinctions-lean/Distinctions/Observer/RallyLostRun.lean) gives $T_n = 4 \cdot 16^n \Pr(K \ge n)$. For differences 1 and α the first four counts are respectively $(4,26,160,1008)$ and $(4,24,148,932)$. Both obey

$$
T_{n+4} + 20 T_{n+2} + 32 T_n = 9 T_{n+3} + 24 T_{n+1}.
$$

The proof checks the first five columns at every state. The same linear transfer propagates the identity forever. The [finite mean bound](../distinctions-lean/Distinctions/Observer/RallyLostMean.lean) puts the mean through round $n$ below the limiting values $694/1045$ and $641/1045$ by at most $(983/1045)(9/16)^n$. These are counts of reunions, including those that recover neither channel.

## A separate three-port experiment

In [the three-port comparison](../distinctions-lean/Distinctions/Observer/RallyLost.lean), changing one parity relation raises the number of meetings through tick four from 14 to 18 out of 64. The six central meetings never restore both channels. The four added meetings can. With six fair free parities and eight independent fair colors, joint restoration rises from $1/32$ to $3/64$. The theorem `Pairing.coupled` also compares individual histories when the three early colors agree. The routing inequalities in the same file take the stated capacity constraints as premises.

The four-mark calculations assume the conditional law of flank differences. The independent finite light-cone replay reproduces the third-round totals in the supplied experiment. Deriving that law on an infinite field, detecting a return using only the jobs themselves and paying for the misses are separate questions.
