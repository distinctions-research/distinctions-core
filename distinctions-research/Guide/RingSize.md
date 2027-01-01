# When must the ring be ready?

A camera watches three cells on a line for ten steps. Each cell reads at most one cell away. At each step an experimenter can look at the camera and change the rule for everyone.

A ring of **23 cells** can always reproduce the recording. If every selected rule has an inverse that also reads at most one cell away, **13 cells** suffice for a given run. Ask for the ring before the experimenter chooses which way to look and the worst case returns to **23**.

[Try both constructions](../Labs/Twin.html) · [Read the exact size theorems](../distinctions-lean/Distinctions/Observer/RallySize.lean) · [Check the order of choices](../distinctions-lean/Distinctions/Observer/RallyBlind.lean)

## Why the middle matters

Number the dates 0 through 10. At date 5 the three cells in view and five neighbors on each side contain everything the camera can see in the next five steps. They also contain everything it saw in the previous five, provided we know which rules to undo.

Copy those 13 cells onto a ring. Run the first five rules backward in reverse order. Start the experimenter in the original state at date 0 and let the experiment run normally.

Could changing the unseen cells make the experimenter choose differently? At the first date when that happened the experimenter would have exactly the same memory and exactly the same view. Hence the same choice. The [rewind proof](../distinctions-lean/Distinctions/Observer/RallyMidpoint.lean#L45) constructs the launch and proves the decisions agree together.

## The exact comparison

Write $w>0$ for the window width, $r$ for the radius and $T$ for the deadline. The record includes every window and controller state from date 0 through $T$. The ring uses the same rule, alphabet and controller as the line. Its starting cells may be chosen freely.

| What a ring must reproduce for every protocol in the class | Least sufficient number of sites |
|---|---:|
| [One run, arbitrary local updates](../distinctions-lean/Distinctions/Observer/RallySize.lean#L27) | $w+2rT$ |
| [One run, local updates and local inverses](../distinctions-lean/Distinctions/Observer/RallySize.lean#L46) | $w+2r\lceil T/2\rceil$ |
| [Every controller start on one ring launch, even with local inverses](../distinctions-lean/Distinctions/Observer/RallyBlind.lean) | $w+2rT$ |

An inverse is required for each fixed decision. The controller may forget. It can broadcast the chosen local rule. If the inverse has radius $s$, [cutting after $k$ updates](../distinctions-lean/Distinctions/Observer/RallyMidpoint.lean#L99) gives the upper bound $w+2\max(ks,(T-k)r)$. The exact comparison above uses equal radii.

## Why a shorter ring can fail

For arbitrary updates, let each cell carry a source bit and several tracks. Copy nearby source bits onto the tracks, then carry them toward the window. By the deadline the record [determines the source bit at every site in the initial cone](../distinctions-lean/Distinctions/Observer/RallyTwinSharp.lean#L71). Put one 1 at its left edge and zeros everywhere else. Every shorter ring identifies that 1 with a required 0.

A reversible source cannot simply overwrite occupied tracks. Try a window of one site, radius one and a deadline of three. The formula requires five sites. A shift can show you sites 0, 1, 2 and 3 in succession. A single 1 at the origin rules out ring lengths 1, 2 and 3. What about length 4?

Send one probe left and one right. On the middle step each probe adds the next outward source bit modulo two. Bring both home. Comparing the first and last probe readings cancels whatever was in the probes at launch. It reveals the two source bits at $-2$ and $+2$. On a ring of length 4 those are the same cell. On the line they can differ.

The [general probes](../distinctions-lean/Distinctions/Observer/RallyOdd.lean) carry several offsets at once. The [lower bound](../distinctions-lean/Distinctions/Observer/RallyOddSharp.lean) includes every width and deadline. A [time-independent version](../distinctions-lean/Distinctions/Observer/RallyOddStatic.lean) stores a separate layer for every date. It pays for removing the clock with a larger alphabet.

## One wave works at every deadline

A [second construction](../distinctions-lean/Distinctions/Observer/RallyOddWave.lean#L33) needs just **four bits per site at radius one**. Each cell stores two consecutive values of a binary wave. Its other two bits toggle whenever the neighbor on the corresponding side is 1. Compare two consecutive pictures. The toggles tell you the neighbors’ earlier values even if the initial toggle bits were arbitrary.

The next wave value equals the XOR of the previous value and the current values one step left and right. Knowing three of those four bits gives the fourth. Each additional pair of dates therefore [recovers another layer](../distinctions-lean/Distinctions/Observer/RallyOddWaveSharp.lean#L30) on both sides of a middle picture.

At radius $r$, keep two wave values and one toggle for every nonzero offset. A single [traveling pulse](../distinctions-lean/Distinctions/Observer/RallyOddWaveSharp.lean#L91) forces the full reversible bound for **every window and deadline**. The law and launch stay fixed. The alphabet uses $2r+2$ bits per site. Whether fewer bits suffice remains open.

## A coin the builder never sees

Return to a single visible cell. Set just the bit at $-2$ to 1. A private coin selects two shifts in a row, both in the same direction.

| Sites read | Line record | Three-site ring constraint |
|---|---|---|
| $0,-1,-2$ | 001 | Site $-2$ must contain 1 |
| $0,1,2$ | 000 | Site 1 must contain 0 |

Each row alone fits on three sites. The two rows together require five. On three sites, $-2$ and 1 coincide. On four sites, $-2$ and 2 coincide.

With a fair coin, at least one of the two directions exposes a preselected three-site ring. Give the line and ring equal prior probability. Guess “line” exactly when the recording matches the predicted line. The guess succeeds at least three times in four. The [finite replay](../tools/flagships.py) checks every launch on rings of one through five sites.

## What are the best possible odds?

Fix a proposed ring size $n$. The experimenter chooses the rule, the launch on the line and $k>0$ possible controller starts. The ring builder commits to a placement and contents. Now draw a private start uniformly and give the two worlds equal prior probability. The experimenter knows which start was drawn.

Let $M=w+2r\lceil T/2\rceil$ and $L=w+2rT$. The [exact game theorem](../distinctions-lean/Distinctions/Observer/RallyChoices.lean#L151) counts mistakes among all $2k$ pairs of world and setting.

| Ring size | Optimal worst-case errors | Best guaranteed success |
|---|---:|---:|
| $n<M$ | 0 | 1 |
| $M\le n<L$ | 1 | $1-1/(2k)$ |
| $n\ge L$ | $k$ | $1/2$ |

Below $M$ the wave exposes every ring. At $L$ a single copy of the launch can answer all possible questions. In between, the builder can always match at least one setting by copying the middle. That forces one error because the tester sees the same record in both worlds for that setting.

Why only one? Give the settings distinct binary words. Run a separate shift track for each position in the word. A bit selects one of two queries that must coincide on the short ring and have opposite answers on the line. The ring contents fix a single possible word of answers. Hence [at most one setting](../distinctions-lean/Distinctions/Observer/RallyCodes.lean) can fool a tester who compares the whole record with the line prediction. Four settings give $7/8$ success in this range, at the price of two tracks. The theorem allows that increase in local storage.

This test compares a known line launch with a specified ring size. It cannot decide whether an arbitrary passive history came from an infinite world. For the different task of detecting a faulty local preparation, see [the transaction test](BoundedTests.md).
