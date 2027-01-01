# When does a record come home?

Flip a single bit in a ring of six sites. Let neighboring records meet, exchange information and move on. At depth twelve the mismatch is back where it started. Look at the two records carrying it. **They have changed.** The initial pair returns at depth twenty-four.

Add a seventh site and try again. The full return now takes fifty-six visits.

[Follow the bit](../Reader/ring.html) · [Exact period theorem](../distinctions-lean/Distinctions/Observer/ReturnHomeSharp.lean) · [What a direct read would cost](ReturningRecords.md)

## The encounter

Each traveler carries two words of two bits each. Call the incoming pair $(a,x)$ and $(b,y)$. Write $+$ for bitwise XOR and $S$ for exchanging the two bits of a word. Every encounter uses the same rule.

$$
((a,x),(b,y))\longmapsto
((y,x+S(y+a)),(x,x+S(y+b))).
$$

The first output stays in column $i$. The second travels to column $i-1$, wrapping at the end. This is a coordinate system moving with the first traveler. A depth counts one update of all columns. A lap is $N$ updates on a ring of $N$ columns. The elapsed physical time can vary.

The rule is [invertible on all inputs](../distinctions-lean/Distinctions/Observer/ReturnHome.lean#L59). Its two outgoing first words reveal $y$ and $x$. Remove $x$ from each outgoing second word, exchange its bits and remove $y$. That recovers $a$ and $b$.

When $a=b$, the two new second words agree. Call the common word $K$. At the next meeting each copy changes hands. After one more step the copies arrive together as first words, in reverse order. The two new owners can each read $K$ before consulting the other.

```mermaid
flowchart TD
    A["One pair issues K twice"] --> B["First copy turns"]
    A --> C["Second copy turns"]
    B --> D["New pair reads K"]
    C --> D
    D --> E["XOR frees two bits"]
    E --> F["Next word issued"]
```

The equality gives the gate a way to borrow space. Replace $a$ by $a+b$. On an agreeing pair the result is zero. Write a two-bit signal by XOR and remove it the same way while the signal is available. Finish the exchange. [Lean verifies the factorization](../distinctions-lean/Distinctions/Observer/ReturnHomeCycle.lean#L17) even on unequal inputs, where the temporary word also contains the old discrepancy.

A [direct clearing gate](ReturningRecords.md) has to reach both old signs. This experiment changes the information available locally. Each turn moves a copy back toward its partner.

## What did the launch supply?

For a simple preparation, give both travelers at origin $i$ the same records $(0,W_i)$. At depth zero the first traveler meets the second from $i+1$. At a later meeting between origins $i$ and $j$, both travelers issue the alternating sum

$$
K=W_i+S W_{i+1}+W_{i+2}+S W_{i+3}+\cdots
$$

through $W_j$. The [closed form](../distinctions-lean/Distinctions/Observer/ReturnHome.lean) gives every incoming word. On an even ring a lap adds the same word again at each fixed column. Two laps cancel. [One lap suffices](../distinctions-lean/Distinctions/Observer/ReturnHomeCycle.lean) exactly when the alternating sum round the ring vanishes. On an odd ring the second lap exchanges the coordinates, so two laps suffice exactly when the sum has equal bits. Four always suffice.

Now allow any initial records. Let $e_i(n)=a+b$ at column $i$ and depth $n$. The crossed copies give an exact equation.

$$
e_i(n+2)=S e_{i+1}(n).
$$

A discrepancy travels one column and swaps its two bits. On a ring it can never disappear for good. **If every pair agrees at every sufficiently late visit, every pair already agreed at every earlier visit.**

To count how much preparation agreement needs, index the words by their origins before pairing. Alignment at every depth requires and suffices that $a_i=b_{i+1}$ and $x_i=y_i$. In the $8N$ available bits this leaves exactly $16^N$ launches. If the allowed states at distinct origins combine independently and neighbors are distinct, at most $4^N$ remain. The simple preparation attains that smaller count.

[Transport, alignment and the two counts](../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean)

## Why one word can certify a whole ring

On an even ring compare the entire array with itself two laps later. Three quantities have returned at every column.

| Quantity | Motion |
|---|---|
| $x+Sa$ | Stays in its column |
| $y+b$ | Moves one column and swaps its bits each step |
| $a+b$ | Moves one column and swaps its bits every two steps |

These three equalities leave a single two-bit difference $w$ per column. The four changes in $(a,x,b,y)$ must be $(w,Sw,w,w)$. Since $y$ becomes the next $a$, the difference stays constant in time. Since the next $b$ comes from the neighboring $x$, neighboring differences are bit swaps of one another.

Compare only $a$ at column zero with its value two laps later. If it matches, $w=0$ everywhere. **One local comparison certifies the return of the entire array at every depth.** If it fails, another two laps add the same difference again. XOR cancels it.

[The three quantities](../distinctions-lean/Distinctions/Observer/ReturnHomeOrbit.lean#L24) · [The one-word test](../distinctions-lean/Distinctions/Observer/ReturnHomeOrbit.lean#L108)

## How long can a return take?

| Launch | Even $N$ | Odd $N$ |
|---|---:|---:|
| Siblings start at $(0,W_i)$ | Returns by $2N$ | Returns by $4N$ |
| Arbitrary records | Maximum $4N$ | Maximum $8N$ |

For odd $N$, repeat the ring twice to obtain an even array of length $2N$. The same local update now gives the eight-lap bound. To see why it can take that long, start with a single $10$ in $a$ at column zero and every other word zero.

The defect starts at $10$. It visits the starting column every $2N$ steps and swaps its bits $N$ times along the way. When $N$ is odd the first visit brings $01$. Only the second brings $10$.

There is one more condition. The quantity $y+b$ stays zero, so the starting word $a$ updates by adding the current defect. On the first visit that restores the original defect, $a$ is still wrong. It is $00$ for even $N$ and $01$ for odd $N$. The next such visit restores everything. [The lower bound](../distinctions-lean/Distinctions/Observer/ReturnHomeSharp.lean) already follows by watching the complete pair at the starting column.

## What would repair require?

The return uses four bits per traveler and a specified pattern of meetings. It changes the sign dynamics. Requiring a particular visible answer to persist can cost much more. If $M$ distinct launches start outside a visible condition and all enter it for the next $L$ consecutive visits, one injective rule needs at least $LM$ hidden states whenever those visits share a single visible value. [Run the rule backwards](../distinctions-lean/Distinctions/Observer/ReturnHomeDefect.lean) to see why both the launch and its age must remain distinguishable.

Can a discrepancy itself redirect the next encounter, preserve the ongoing job and restore agreement? Any proposed rule must account for where the discrepancy goes, including a change of route or timing. The [renewal problem](Frontier.md) also asks who supplies the preparation and how the system pays for it.
