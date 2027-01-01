# How many signals does the lamp need?

You are downstairs. Two switches are upstairs. A lamp comes on if either switch is up. You can flip the first switch by remote control, but you have no way to see the lamp.

A friend will look at the switches just once and send you one message before leaving. You want to know whether the lamp is on now. You also want to be able to answer that question after any number of flips, without calling back.

How many messages does your friend need to choose from?

## Make the smallest useful table

Use 1 for up and 0 for down. Write the remote switch first. A second press of the remote puts both switches back where they started. Two columns of answers will carry us as far into the future as we like.

| Switches | Now | After one press |
|---|---|---|
| 00 | Off | On |
| 10 | On | Off |
| 01 | On | On |
| 11 | On | On |

Try sending just “on” or “off.” The trouble starts with “on.” In the second row the very next press will leave you in the dark. In the last two rows the lamp will stay on.

Any message that stands for two different rows of **answers** will let you down. Either the rows disagree now or they disagree after one press. There are three distinct answer pairs, so any working system needs at least three messages.

## Put the table away

Your friend can say *dark*, *precarious* or *safe*. Each press swaps dark and precarious. Safe stays safe. As long as you remember the current word, you can report the lamp and update the word yourself.

![The first switch exchanges 00 and 10. Flipping it also exchanges 01 and 11, which both stay in the safe group.](../Reader/switch.png)

That gives a working system with exactly three messages. The fourth switch setting has disappeared from the display. Can we get it back?

Give the remote a second button, wired to the other switch. Press it once in the two safe settings. The lamp goes out in 01 and stays on in 11. All the old distinctions still matter, and now we need a fourth message.

## The theorem hiding in the table

Imagine a column for every finite sequence of buttons you might press, including the empty sequence. Record the answer after each sequence. Group states whenever their rows agree everywhere. This gives the *coarsest* exact display, the one that merges every pair it can safely merge.

Why can we keep it up to date? Suppose two rows agree. Press button A. Every question we can now ask corresponds to an old column whose sequence began with A. The new rows must still agree. That makes the update unambiguous, even when the table has infinitely many columns.

This is a theorem about deterministic operations and exact answers. It says which states we can merge. Finding an efficient way to store the rows is a further problem.

| Step | Lean proof |
|---|---|
| A message determines an answer precisely when equal messages imply equal answers | [factor_iff](../Lean/Distinctions/Observers.lean#L26) |
| The complete row admits an update for every command | [future_stable](../Lean/Distinctions/Observers.lean#L119) |
| Every exact display with an update rule determines the complete row | [future_coarsest](../Lean/Distinctions/Observers.lean#L128) |

[Do three messages save a bit?](../Books/What_a_World_Must_Remember.md#a-useful-trap) · [How the question arose](../Books/How_the_Question_Changed.md#the-day-a-command-went-missing) · [Choose another problem](README.md)
