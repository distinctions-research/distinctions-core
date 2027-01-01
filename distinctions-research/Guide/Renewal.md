# Five chances to meet

Two trains pass each other. Each car carries a job and shows a black or white mark. At every crossing, two cars showing the same color may trade jobs. Every car must trade at least once in any five crossings.

Now ride along with a job. The car you ride in has a partner called a **core**. At the crossing the car goes straight and the core bounces back with the other car. If you trade cars, you keep the same core. If you go straight, you change cores. The job needs a core it has **never met before** at least once in every five contacts.

Can all the cars make their deadlines while a job misses its own? **Yes.** In the construction below it happens in every block, on every cycle. The failure survives any change to the trade decisions that still meets the cars’ deadlines. To escape it, the extra routing has to reach beyond the moving pair or change another part of the experiment.

[Try the crossings](../Reader/sweep.html) · [Inspect the obstruction](../distinctions-lean/Distinctions/Observer/RenewalTrace.lean) · [See what remains open](Frontier.md)

## Follow the job

Call the cars *shells* from here on. Number the two streams so upper shell $i$ meets lower shell $j$ on stroke $i+j$. The lower colors repeat 0, 1, 1 with a zero at index 0. Upper shells 11 and 14 stay at zero. One mark moves from 12 to 13 just after stroke 12.

Watch a zero job arrive on upper 11 at stroke 9. Only lower 0 can take it during the five crossings with lower shells −2 through 2. Upper 11 has to trade there. Lower 0 then sees the one at 12 and the very same one at 13. Both trades are forbidden. Upper 14 has to take the job at stroke 14 for the same reason upper 11 had to give it up.

| Stroke | Incoming shell | Core rank | Seen before in this trace? |
|---|---|---|---|
| 9 | Upper 11 | −14 | First appearance |
| 10 | Upper 11 | −13 | First appearance |
| 11 | Upper 11 | −12 | First appearance |
| 12 | Lower 0 | −12 | Yes, at 11 |
| 13 | Lower 0 | −13 | Yes, at 10 |
| 14 | Lower 0 | −14 | Yes, at 9 |
| 15 | Upper 14 | −14 | Yes, at 9 |
| 16 | Upper 14 | −13 | Yes, at 10 |

A rank names a core. At $(i,j)$ the incoming ranks are $j-i-1$ on the upper shell and $j-i$ on the lower. For example, the trade on stroke 11 sends the job from rank $0-11-1$ to lower 0. On stroke 12 that shell meets upper 12 and its rank is $0-12$. The core has stayed with the job.

The last five entries all repeat the first three. This argument needs no information about the job before stroke 9. Even swapping the two upper jobs at 12 and 13 cannot help. Our job rides below them.

The [general proof](../distinctions-lean/Distinctions/Observer/RenewalTrace.lean) uses a rightward move at position $p$ after meeting a lower zero $j$. Subtract $j-p$ from the ranks and the same eight entries read $-2,-1,0,0,-1,-2,-2,-1$. It permits any extra relocation of upper jobs after each crossing that fixes $p-1$ and $p+2$. The lower stream has no such relocation. The proof concerns these discrete transfers of whole jobs.

## Why move the mark?

Suppose a station must give up a bit of working memory until the next visit. Two passing packets each have three possible settings. They arrive in the **same** setting $x$. The station advances one packet by one step around the three settings. Which packet moves records the bit.

| Resident bit | Arriving packets | Departing packets | Resident after launch |
|---|---|---|---|
| 0 | $(x,x)$ | $(x,x+1)$ | 0 |
| 1 | $(x,x)$ | $(x+1,x)$ | 0 |

On the next visit the same operation restores the equal pair. Exchanging the packets in transit toggles the recovered bit. In symbols the answer is $b\oplus s$ where $s$ is the exchange bit. Recovering the original $b$ needs the order information. A separate [cancellation identity](../distinctions-lean/Distinctions/Observer/RenewalCell.lean) says what an independently available matching bit can clear.

Each packet on its own can arrive in any setting. Together they use three of nine possibilities. That is where the spare room comes from. The packet exchange is supplied separately from a trade between crossing shells.

## How the clock works

The [short layout](../distinctions-lean/Distinctions/Observer/RenewalTrain.lean) fits a station every 25 positions. A gap of five marks the start. Each packet stores a setting by putting the long gap in one of three places among gaps 3, 3 and 4. A simultaneous update preserves every five-site spacing test, including windows spanning two blocks. This proves a fact about each picture.

A reader sees one position per stroke. Move a mark from 13 to 12 just **after** stroke 13. Lower shell 1 visits site 12 at stroke 13 and site 13 at stroke 14. It misses the mark both times. In the window from 10 to 14 every other position is blank. Each frozen row passes all the static tests. [No compatible schedule can save this scan.](../distinctions-lean/Distinctions/Observer/RenewalDeadline.lean)

The [longer layout](../distinctions-lean/Distinctions/Observer/RenewalLayout.lean) sets the left ends of its four moving pairs at offsets 12, 27, 42 and 57 in a block of 69. Fourteen marks stay put. Each pair contributes one more. The start sees a lower zero every third stroke. After that crossing the station acts. This time the reader passes both ends before the setting can change.

- A lower shell seeking a one has $j$ indivisible by three. At a left endpoint $p$, the stroke $p+j$ is also indivisible by three. No update intervenes before the next site. Every five-site window contains a fixed mark or both ends of a pair. A shell seeking zero can always use a fixed vacancy.
- An upper shell sees a complete three-stroke interval between updates in any five consecutive strokes. Its color stays fixed for those three visits and it sees both lower colors.

The actual [gate](../distinctions-lean/Distinctions/Observer/MotionRankGate.lean) compares two flags. Each asks whether both following marks differ from the current one. On this stock the flags disagree exactly when the incident colors agree. The [cycle theorem](../distinctions-lean/Distinctions/Observer/RenewalCycle.lean) puts the trigger, the gate, the station density and the packet receipt on the same schedule. The [locality proof](../distinctions-lean/Distinctions/Observer/RenewalShift.lean) covers shifted prepared rows. To update site $i$ one need only inspect positions $i-68$ through $i+57$.

## Why every cycle fails the stronger test

Each trit uses two moving pairs. Its three settings are left–right, right–left and right–right. A launch changes a setting. The return undoes that change. Somewhere on this round trip a mark moves to the right. Every candidate pair has permanent zero neighbors on both sides. And every left endpoint meets a lower zero on the update stroke.

[Every cycle](../distinctions-lean/Distinctions/Observer/RenewalStale.lean) therefore contains the eight-contact trace above, translated in space and time. Its five repeated contacts can straddle the cycle boundary. The theorem counts a witness in each block and cycle. It makes no assertion that witnesses are distinct jobs.

~~~mermaid
flowchart TD
A["Legal spacings"] --> B["Static flag comparison"]
B --> C["Trades on both streams"]
D["Three-stroke timing"] --> C
D --> E["Reversible packet cycle"]
E --> F["A rightward move"]
C --> G["Two forced trades"]
F --> G
G --> H["Five old cores"]
~~~

The model supplies synchronous crossings, the lower pattern, equal initial packets and the possible packet exchanges. It checks the number of marks in a block separately from the resident bits. It leaves the physical preparation of those relations open.

[What could change the outcome?](Frontier.md) · [The cost of borrowing a register](Access.md) · [Inspect all eight arrivals](../Reader/sweep.html#trace)
