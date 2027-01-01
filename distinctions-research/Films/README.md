# How often will it say yes?

[Watch the film](ball.mp4) · One minute · Silent with on-screen text · [Source](ball.py)

[![The marked state lies on an orange disk halfway from the equator to the upper pole. Every state in this disk gives a 75% chance of yes.](ball.png)](ball.mp4)

Pause at 30 seconds. The dot sits 60° from the top of the ball. Before moving on, imagine turning the test another 60° away from the dot. What happens to the chance of a yes?

## Descriptive transcript

| Time | What happens |
|---|---|
| 0–5 s | A translucent ball turns into view. A ring marks one state of a memory. Every point inside or on the surface is also an allowed state. |
| 5–11 s | An arrow points to the upper pole, where the test always says yes. The ring travels straight down the axis to the opposite pole. The chance of a yes drops from 100% to zero. |
| 11–16 s | Toss a fair coin to choose which pole to prepare. If we keep no record of the toss, the mixture sits at the center. The test says yes half the time. |
| 16–22 s | The ring slides from the center to the equator. The chance stays at 50% throughout the highlighted disk. A single test cannot distinguish these states. |
| 22–27 s | The state climbs the surface. Each new slice through the ball groups together states that give the same probability. The gauge rises in proportion to the height. |
| 27–33 s | Seen from the side, the state makes an angle of 60° with the arrow. The radius is one, so the height above the center is the cosine of 60°, or one half. |
| 33–39 s | A ruler runs from zero at the lower pole to two at the upper pole. The dot sits at one and a half on this scale, three quarters of the way up. That gives a 75% chance of a yes. |
| 39–47 s | Hold the state fixed and turn the test 60° away. Now the angle is 120°. Its cosine is negative one half. The chance of a yes falls to 25%. |
| 47–52 s | The dot product of a unit test axis and a state gives the signed height above the central plane. Add one and divide by two to get the probability. |
| 52–60 s | The camera moves around the ball. Under the book’s registration, residual trace and spectator assumptions, the memory can have one or three independent coordinates. |

## Why height measures probability

The chance of a yes is **affine**. If a coin chooses between two preparations, the resulting probability is their weighted average. On a ball that makes the probability a constant plus a dot product, $p(v)=c+a\cdot v$. Here $v$ is the state, with $\|v\|\leq1$.

A sharp test answers yes with certainty on one preparation and no with certainty on another. On the unit ball, the largest and smallest values of $p$ occur at opposite ends of the diameter along $a$. Hence

$$
c+\|a\|=1,\qquad c-\|a\|=0.
$$

Both $c$ and $\|a\|$ must equal one half. Write $u=2a$ for the unit vector pointing to the certain yes. Then

$$
P(\mathrm{yes}\mid v,u)=\frac{1+u\cdot v}{2}.
$$

The cosine shortcut in the film uses a point **on the surface**. For a point halfway out along the same 60° ray, the height is only $1/4$. The probability is $5/8$.

[Lean proof of the formula](../distinctions-lean/Distinctions/Memory/RoundEffects.lean#L31) · [Every unit direction has a reader](../distinctions-lean/Distinctions/Memory/RoundEffects.lean#L76)

## Where the ball comes from

The drawing begins with the ball. Chapters 6 and 7 of [What a World Must Remember](../Books/What_a_World_Must_Remember.pdf) start earlier. The memory can distinguish two messages perfectly. It cannot distinguish three without error. For every boundary preparation a reversible interaction with a blank second memory can record which of two calibrated inputs arrived. The model also specifies how preparations mix, how two memories combine and which operations can act on them. The [registration hypotheses](../distinctions-lean/Distinctions/Memory/Operational.lean#L23) and [proof guide](../distinctions-lean/MEMORY_GEOMETRY.md) spell out these conditions. They force [a ball in suitable coordinates](../distinctions-lean/Distinctions/Memory/Geometry.lean#L59).

To count the coordinates, two more conditions matter. At least one reader must leave **different states on the original memory** for its two certain outcomes. And the [spectator condition](../distinctions-lean/Distinctions/Memory/Spectator.lean#L20) lets the specified local operations run alongside an untouched memory under the stated channel rules. The [dimension theorem](../distinctions-lean/Distinctions/Memory/Selection.lean#L41) then leaves an interval or a three-dimensional ball. These dimensions count state coordinates of a single memory. Physical space is a separate question.

## Draw the film again

The [renderer](ball.py) constructs each state, plane and circle in three dimensions. An orthographic camera projects them onto the page. Each circle is split at the projected limb so the rear arc can be drawn more faintly. The gauge reads the dot product before projection, independent of the camera angle. All graphics are generated locally.

From the repository root, run these commands with Python 3, NumPy, Pycairo and FFmpeg with libx264. The reference render used Python 3.13, NumPy 2.2, Pycairo 1.27, FFmpeg 7.1 and a little-endian host. Install Noto Serif Display, Lato and Liberation Serif to match the lettering. Different font or encoder versions may change the rasterized output.

~~~sh
python3 Films/ball.py --out build/film
python3 Films/ball.py --at 36 --width 1280 --out build/frame
~~~

The first command writes a poster and a 1,600 × 900 H.264 video at 24 frames per second. The second draws just the ruler example.

Use `python3 Films/ball.py --check` to check the endpoint probabilities, each frame’s projection, the stationary dot during the tilt, and the layout of every scene without writing media.
