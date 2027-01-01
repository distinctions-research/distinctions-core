# Sixty accepted commands

The first order was lost on the third command.

The machine had five chances. Button four made one unit of an ingredient. Button two used three of those units to make the requested item. Button six sent the item out. After 192 commands in this workshop, the learner already had all three rules.

It pressed four, then four, then one, then one, then zero.

Every command was accepted. Nothing went out. The same thing happened on the next order, and the next. Twelve orders expired. Sixty commands, sixty successes according to the machinery that was supposed to tell the learner when to reconsider.

The decisive experiment was to go back to the saved state after the first two presses. Supply **one** different command. Make the third press a four. Then give control back.

<!-- figure fork -->

The learner pressed two and six on its own. It knew how to finish.

The control that waited for a rejected command never intervened. It saved no orders. A control that waited for a failed order could save eleven. A search started from the beginning could save all twelve. On another installation the learner lacked a dispatch rule. Searching over what it knew could save none.

This workshop was selected after inspecting the results. It earns its place here because it tells us exactly where to put a finger to change an outcome. The larger comparison tells us how often that was useful. Across 240 installations at the 192-command checkpoint, supplying search raised delivery from 83.47 to 95.76 percent, at an additional cost in computation.

There were three plausible places to look for the failure. The machine could have lacked a rule. It could have failed to choose the right rule in time. Or it could have had no way to notice that its successful actions were taking it toward failure. Each diagnosis asks for a different repair.

This is a good place to enter the story, although it is not where the work began.

## How this history was reconstructed

The dated papers, successive problem statements, paired experiments and current proofs give us several kinds of evidence. Where an earlier paper asks a question and a later one answers it, the direction is clear. Elsewhere the investigations overlapped. I have grouped the work by the problem that changed rather than assigning an imaginary sequence to discoveries made in parallel. The experimental decisions and numbers below are documented. Connections between separate investigations are an interpretation of that record.

The mathematics has its own volume. This one tries to preserve something a polished proof tends to remove. What made the previous question stop being good enough?

*Opening evidence.* *The Third Command*, pp. 1–2 and the comparison across installations. The diagram follows the recorded button sequence. The intervention fixes a single action, holding the earlier learning history fixed.

# The advantage that disappeared

At lesson twenty-four, a learner could find all fifteen pairs of groups it needed. Eight lessons later it could find none. Its test score fell from 93.53 percent to 52.16. The chart showing who belonged together was still in memory.

This was one of 32 returns to a familiar school in a computer experiment reported on 15–16 December 2026. The pupils were 24 numbered switches in six groups of four. On the return visit, one switch in every group had traded places with another. The learner had to work out the new seating plan. Nobody told it that the school had come back.

Each lesson picked two groups in secret. Each group gave a yes or no according to a new rule. The final answer might be yes when both groups said yes, or when exactly one did. Starting from a hidden setting, flip the first switch, record the answer and put the switch back. Repeat for each of the others. The learner got a row of 24 answers. Sometimes the entire row was reversed. Each entry also had a four percent chance of being wrong.

Over many lessons the switches whose effects kept appearing together gave clues to the groups. How much did the earlier visit help? Each learner had a twin whose switch names had been scrambled on that visit alone. Both saw exactly the same evidence on return.

At each check a separate reader took the proposed groupings, learned from 48 examples of each new problem and answered 1,536 more cases. The score gave equal weight to getting yes right and getting no right. Always saying no would earn 50 percent.

Across the 32 pairs, after sixteen lessons the intact learners averaged 82.43 percent and their twins 52.44. At lesson 128 both averaged 95.18 percent.

<!-- figure twins -->

A final exam would have missed the head start. Recording the first good score could make it look more durable than it was. By lesson sixteen, 26 of the 32 intact learners had reached 80 percent at least once. Only 13 scored that well at sixteen and every later check.

Go back to the learner that lost all fifteen pairs. Its search had started from a different chart. Give it the same evidence at lesson thirty-two and let it start from the chart it had used at twenty-four. All fifteen pairs return. Its score rises to 93.35 percent.

That sounds like a recipe for recovering a memory. Try it on the learner whose score had just climbed to 93.10 percent. It falls to 52.65. Changing the starting point had been how this learner found the right chart.

Six learners lost more than thirty points at that step. Going back to the earlier chart raised their mean from 56.86 to 89.32 percent. Those six were picked after the scores came in. Across all 32 histories the mean rose from 81.23 to 85.20. How could the learner tell when to go back, with only the evidence it had at the time?

## A claim with three alibis

The same field guide poses a puzzle about checking a claim. A shop has three kinds of stickers. Each box must carry either none or exactly two. A customer claims to have all three.

Ask about the first two stickers and the customer can point to a legal box with both. Ask about the other pairs and there is a box for each of them. No legal box carries all three.

If you know the box is legal, two yeses force a no. If you have to check the customer's claim, every pair of answers passes inspection. What matters is whether the same box can answer all three questions. Later, the price of running an entire network would depend on a similar freedom to change examples between inspections.

## A branch that stayed separate

Another problem from that week began with seven arrows of unit length in a plane. For each ordered pair, including an arrow paired with itself, charge the absolute value of the inner product raised to a power $p$. Arrows on the same line cost one. Perpendicular arrows cost zero. Raising $p$ makes partial overlaps cheaper.

Put four arrows on one line and three on a perpendicular line. Their total cost is $4^2+3^2=25$. At $p=2$ a suitable arrangement on three lines costs just 24.5. How far can we raise the exponent before the two-line arrangement loses its advantage?

For odd $N\geq 3$, let $p_N$ be the last exponent through which splitting the arrows as evenly as possible between perpendicular lines remains optimal. The proof checked in Lean shows that adding two arrows strictly raises this threshold and that the thresholds approach two. These are the two claims of Ben-Av and coauthors' Conjecture 3.3. The proof also gives the rate, $N(2-p_N)\to 1/\ln 2$.

## Why the date matters

The manuscript on arrows is dated 16 December. Its Euclidean plane was there from the first line. In the later work on a physical memory, even the roundness of the space of possible states would need explaining. The planar result supplies no premise for that argument.

The earlier field guide put the two mathematical puzzles and the returning learners between the same covers. The question that matters for the next episode comes from the boxes. Two objects that agree on everything we have asked so far might part company the moment we let someone do something to them.

## Evidence and further reading

*What a learner keeps*, pp. 2–3 and 7–11, gives the sticker puzzle, paired histories and search replays. The two individual learners are 51051 and 51038. See *When does it pay to repeat a direction?*, p. 1, and *Distinctions Mathematics*, p. 1, for the threshold and the seven-arrow example. In the planar Lean project see **ben_av_conjecture_3_3** and **critical_first_order**.

# The day a command went missing

Suppose you could replace a component by a table giving its answer to every question the rest of the machine could ask. Two components with identical tables would be interchangeable. The second edition of the framework, dated 18 December, opens by asking what happens when someone reaches inside the replacement.

Try it on a machine with three legal settings, $00,01,10$. A reader sees only the first bit. It gets the same answer from $00$ and $01$. Now allow a command that exchanges $00$ and $10$ and leaves $01$ alone. Give the command, then read the first bit. The same sensor can now tell the two starting settings apart.

The repair was to give the table a column for every sequence of permitted actions followed by a reading. When two rows agree everywhere, they agree in particular on all sequences beginning with any one command. So after that command the new rows still agree. You can throw away the original settings and operate on the rows themselves. Chapter 1 of the monograph gives the proof.

Then a reviewer took a command away.

## Three counts part company

Start with two freely writable bits. Call the first the flag and the second the payload. We can set either one to zero or one. Remove just the command that sets the flag to zero. Once the flag closes, it stays closed.

Which facts about the machine can we remember using only the previous summary and the latest command? With all four commands there are four ways to group the settings. Keep neither bit, either one alone or both. Losing one command makes a fifth summary possible. While the flag is open, keep the payload. Once the flag closes, forget it.

Writes to a forgotten payload are harmless. Restoring the missing command would break the scheme. Reopening the flag would require a value we threw away.

Now count what a procedure can do. Give it one slot in which to run any sequence of commands, including the empty sequence. Test the final state from every possible start. For each bit the procedure either leaves it alone, sets it to zero or sets it to one. Only the last write matters. That gives $3\times3=9$ different procedures. With the flag unable to reopen, only $2\times3=6$ remain.

Finally, build a simulator in which each command can be undone. It must start with one prepared state for each visible setting and reproduce the two visible bits after any sequence of up to eight commands. How many states must it have in all?

Look at a destination with payload zero. Setting the payload to zero brings in two possible predecessors, one with each old payload. A reversible simulator must keep those predecessors distinct. The same argument works at every destination by writing its required payload. Starting with one state per setting, the minimum number needed at each setting doubles with every step.

Eight steps therefore require at least $4\times 2^8=1{,}024$ states. Eight spare bits suffice. Start them blank. On each command take the first spare bit, flip it if the requested value is one, swap it with the bit being written and move it to the back of the queue. Every operation can be reversed. The first eight writes each draw a fresh blank.

The payload alone forced that cost. Removing the flag's reset gave us one more safe summary, three fewer procedures and exactly the same bill for reversibility.

<!-- turn -->

## The same classes in a different code

Even after choosing which settings to group together, we still have to choose how to write down their names.

Put three switches beside a lamp. A setting is legal if at least one switch agrees with the lamp. Start with everything off. Our goal allows a lit lamp with either a mixed panel or all three switches on. Prefer a change if it touches a strict subset of the positions another change would touch. Turning on one switch and the lamp beats turning on everything.

Now describe the panel by one variable with three values, all off, mixed or all on. Keep the lamp separately. Both ways of reaching the goal change the panel variable and the lamp. They tie.

Try two questions about the panel. Is any switch on? Are all switches on? These distinguish exactly the same three categories. The mixed choice changes just the first answer and the lamp. Turning everything on changes both answers and the lamp. The preference is back.

The two codes tell us the same facts. They disagree about which edit is smaller. A learner that stores a rule will face its own version of this problem. What can it do with the form in which the rule survived?

## Evidence and further reading

*Distinctions*, second edition, opening question and §§1, 5, 7–9. *One missing command*, §§1–2, credits the two-switch counterexample to independent review and gives the three counts. *What can a distinction do?*, §5 and Appendix C.1, gives the lamp example and finite checks. In this example the lamp may take either value when the switches disagree. The lamp at the start of the monograph has a fixed response rule.

# What was the learner carrying?

Return to the workshop. We know how to rescue an order when we can replay the failure and choose the button. How could the learner tell when to spend time searching for a better plan?

In a later simulation the workshop allowed eight commands per order. On the fifth order two copies of the learner spent two commands apiece on a search. Both missed the sale.

The planner had learned to consult one bit of history. Did I choose to think last time? On order six the intact planner could see that it had. It let the ordinary controller act, and the order went out.

In the other copy the experimenter cleared that bit whenever the planner looked up what to do. The rest of the machine kept its full history. The altered planner asked for a search on each of the next six orders. Over twelve orders the intact copy shipped ten and the altered copy shipped four.

That workshop was picked after the runs were inspected. The same edit was then tested on 600 new installations, each at three planning speeds. Across 21,600 orders per branch, search requests rose from 667 to 1,840. Deliveries fell by 98, about 0.45 percentage points.

The selected workshop showed how one bit could change a decision. The wider test told us how much that decision mattered on average for this trained planner. A separate comparison even found a simple rule based on failure and planning speed that outperformed it. How often would training from scratch discover the useful bit?

## A deletion with no effect

In another experiment, a learner built rules from sensor readings taken at particular delays. It could combine two available inputs at a time. Think of exclusive or, written XOR, as a question about two bits. Do they disagree? The answer is one if they do and zero otherwise.

The learner combined $A$ and $B$ by XOR, then combined that answer with $C$. Call the result the triple. By its fifth acquisition the learner was using the first pair inside a new rule that never called the triple. A tidy archive might have thrown the triple away.

The experimenter did exactly that. When asked for the old triple again, the learner eventually recovered it in all 48 staged histories. Relearning took longer, but a final score would have shown no loss.

Now ask for the triple combined by XOR with one new reading, $G$. The intact learner can try those two inputs together. The other learner has to rediscover an intermediate step before the harder question rewards it.

Under the original search budget the intact learner solved 48 cases out of 48. Deleting the triple gave zero. Giving it the wrong delay gave one. Success required at least 80 percent accuracy in each of two consecutive blocks of 512 decisions.

A 24-bit description containing two input addresses and a truth table restored all 48 successes. Other rules could use its output even though the learner could never select it directly as an action. A larger executable record also sped up relearning the old task.

There was another way to get all 48 back. Give the learner permission to try a hypothetical intermediate and combine it with another input in the same update. The enlarged search had 1,152 possible intermediates to consider. We could now name the calculation the old record had spared it.

<!-- turn -->

## A full archive and a moving bottleneck

Eight other controllers each had 576 slots for ordinary logic gates. All the slots were occupied by the ninth cycle through the tasks. Across the final 7,061,707 decisions there was no insertion or eviction. Yet the computations feeding the answers still included stored gates in 1,914 of 1,943 later blocks.

The older controllers struggled on two unfamiliar tasks. One asked for the last binary cue through a stretch of silence. The other asked for the XOR of two of three displayed bits. The controls were blank learners given the same age on their internal counters and matched settings for exploration.

In a follow-up over 2,048 decisions the older learners trailed those controls by 5.69 and 3.18 percentage points. Clearing the action models, including their gates and evidence, left gaps of 5.19 and 2.42. Clearing the planner's table, stored experience and history-based lookup keys instead shrank the gaps to 0.99 and 0.06.

A full store was easy to see. Finding the source of the loss took two different resets. The more useful place to look was now the planner, where even a single bit of history could send the same request to a different entry.

## Evidence and further reading

*When Triad Stops*, pp. 1–2, describes the paid orders and the unrestricted lookup edit. *What the last rule forgot*, pp. 1 and 4, in *Recovering Abstractions*, gives the deletion and the wider search. See *What can a distinction do?*, §§13–13.3, for the success criterion, the two stored forms and the separate continuing-controller study. The experimenter selected the dormant rule and the moment of deletion. How a learner could choose what to keep in advance remains open.

# The review that moved the clock

A learner doing better after two lessons than after either one alone seems like a good reason to teach them in order. How much of that advice would survive a faster computer?

Lesson $X$ teaches a rule about two inputs. In one family it asks whether both are on. In the other it asks whether they disagree. Lesson $Y$ combines that answer with a third input by XOR. The target adds a fourth in the same way. Give the learner both lessons, either one or neither. Replace each missing lesson with an unrelated task of the same duration.

Score all 80 decisions while the learner adapts to the target. Let $a$ denote accuracy, with the subscript naming the earlier lessons. How much more do the lessons buy together than the sum of their separate gains? The interaction is

$$
a_{XY}-a_X-a_Y+a_{\varnothing}.
$$

In an independent follow-up, the learner could search pairs of inputs and reuse old solutions. With those tools the interaction was 43.24 percentage points. Now let it scan larger templates. Each check tries a candidate formula using three or four inputs. The extra scan starts after fourteen steps without a commitment.

At a limit of 500 additional checks per eligible step, the interaction shrank to 0.51 points, with an estimated 95 percent interval from $-0.53$ to $1.56$. At 1,000 checks, the learner given only $Y$ reached 94.50 percent. The learner given both lessons reached 94.51.

It looked as if extra search could replace lesson $X$. Where had the machine spent it?

## Which side of the boundary?

An independent review of the fourth manuscript caught a problem with the counter. It had been running throughout. The learner might have solved the final task from scratch. Or the work might have bought a useful rule during the earlier lessons.

The 25 December addendum kept the $Y$-only history and separated the two periods. Turn the additional scan on before the target and off during it. Then reverse the schedule.

<!-- figure timing -->

With the same allowance of 1,000 checks per eligible step, the late-search learner tried an average of 65,266 extra templates. The early-search learner tried 21,047. The late learner spent more than three times as many checks and reached 58.46 percent. The early learner reached 94.50.

Raise the late learner's allowance to 30,000 per step and it reaches 94.00 percent. The earlier work had made a useful computation affordable under a tighter deadline. The comparison held the per-step limit fixed within each test. Total work and elapsed time could differ.

## Transplant the suspected cause

A longer search early on might change what a learner believed, which observations it took seriously or what it kept for later use. Could the stored rules alone carry the gain?

Stop two copies at the start of the target. Exchange just their arrays of stored rules. Leave each recipient's current rule, recent observations, prediction history and other state alone. Switch off the extra scan and let ordinary learning continue.

With the wider archive, the narrow-search learner matched all but one of the wider learner's 15,360 target decisions. The reverse transplant dropped the wider learner to 50.96 percent.

Keep only the rules with more than two inputs and the gain survives. In 190 of 192 cases that left a single rule. Now keep the number and size of the rules fixed and shift just the input addresses on the larger ones. The narrow learner falls to 50.44 percent.

An experiment about the order of lessons had identified a particular array worth moving. Anyone trying to reuse it now had a reason to check the wiring first.

## A reason to keep the losing comparison

The competitive games offered a harder test of what a learner had gained. Two branches of one training history valued proposed additions differently. One rewarded improvements in squared prediction error. The other used simulated payoffs to reward a proposal when it changed a choice for the better. A more accurate forecast could leave the player's move untouched.

The two branches played 6,144 matches in each of eleven games. A win earned one point, a draw half and a loss zero. The branch rewarded for changed decisions scored 50.57 percent overall. In *Lakes* it scored 90.14 percent. Across the other ten it averaged 46.61.

In *Lakes*, players harvested five renewable stocks. Ordering a harvest from a depleted site could close it and incur penalties. The decision-based players placed fewer orders on closed lakes and harvested more. Had they invented new computations that gave them this advantage?

Refit both players using only outputs they already had at the start of this phase. The score in *Lakes* was still 90.26 percent. Each player had kept its own training history. Earlier discoveries could have changed the games it played and the weights it learned. The direct votes of the new outputs were dispensable in this final duel. When the advantage first appeared remains unknown.

## Evidence and further reading

*What can a distinction do?*, §§11–11.1, 20 and 24–25.1. The 43.24-point baseline belongs to the follow-up in §11.1. The earlier experiment in §11 used a different learner. *When does search pay off?*, §§1–4, gives the timing, transplant and game comparisons. The learning replays reused 96 seeds and two families per seed. The experimenter supplied the task boundary. The matches measure one training lineage.

# A page of questions that aged well

Ada has one bit and wants Ben's. Ben has one bit and wants Ada's. A sender sees both. One public answer is enough. Say whether the bits disagree. On a yes, each reader flips the bit in hand. On a no, each keeps it. Sending the answers privately would cost two bits.

Now imagine 502 switches and 202 lights. Each light has a reader who must say whether it is on. We can wire each switch directly to at most one reader. A sender sees all the switches and broadcasts one message to everyone. We get to choose the wiring and the code. How many public bits do we need to get every light right on every setting?

*Local evidence and global computation* built two machines. Choose any two lights. You can relabel the switches so that the two lights respond identically on both machines for every setting. The technician gets to choose the relabeling again for the next pair. Remember the customer with the stickers.

With independent fair switches both machines give 202 bits of joint output entropy. Both cost 102 bits if the sender has to pay for private messages. With a common broadcast the first costs one bit and the second costs 101.

How could the gap be that large? In the first machine one shared parity, the XOR of a list of switches, lets many readers finish with local corrections. In the second there are 101 special switches. Change any nonempty subset of those alone and more lights change than switches. As long as the broadcast stays the same, only readers whose own switches changed can react. Every setting of the 101 special switches therefore needs a different message when the rest are fixed.

## The last bit survives a thousand repetitions

In a different task each of 201 readers holds one bit and wants the parity of a specified list of bits. Repeat the task $n$ times. Let each reader pool its own bits across all the repetitions and use the whole broadcast. The shortest message that always works costs $117n+1$ bits. The first job costs 118 bits. A thousand cost 117,001.

Could a practical operator simply drop the last bit? The same paper showed that a budget of $117n$ forces at least one wrong answer on at least a quarter of uniformly random inputs, however large the batch.

The question came back when the wiring got sparser. This time each reader's list held at most three entries and each bit appeared on at most three lists. An exact price was known. Would dropping a bit still cause errors often enough to notice as the batch grew?

Section 12.1 of *Composition and the entropy cone* left that question on the page beside two others. Could the complicated shape of a price surface show up in a mixture of just two batches? And if we knew only the prices of experiments, how much could we learn about the machine inside?

## Two answers and a smaller target

*What interactions reveal* gave two batches on 102 readers. Vary the proportion $t$ of the second batch and look at the limiting price per batch. Near zero, the price departs from its straight-line approximation by an amount that shrinks faster than $t$ but more slowly than $t^{1+\epsilon}$ for every fixed $\epsilon>0$. A positive departure described by finitely many polynomial equalities and inequalities would have a leading power. This one has none. A subsequent construction brought the reader count down to 30.

The sparse question also got an answer. In the 9,111-reader example the exact price is $5467n+1$ bits. At $5467n$ every protocol fails on at least one input in 32,768 under uniform sampling, for every positive batch length. That is a lower bound. How good can the best short code actually be?

Take just two copies and give the sender 10,934 bits. Now every reader holds a two-bit word. The proof reduces the best success probability to a surprisingly small tally. Three starting words, called roots, each take one of four values, $00,01,10,11$. There are $4^3=64$ possible triples.

The rest of the network has to compute signals from those three words. Some signals are required to be recoverable by several different routes. Count a triple only if all the rules work for it. The same choice of functions has to serve every triple counted. The paper proves that the largest fraction of triples one can keep is exactly the best chance that every reader gets both answers right.

Rules built from XOR and constants can keep 32 triples. A later bound lowered the ceiling for arbitrary rules from 48 to 40. Can a nonlinear choice keep a thirty-third?

## When the instrument costs more than the answer

There is a difference between knowing the machine and deciding which test of it to buy. Consider a table of old responses, one distinct pattern of eight bits at each of 37 sites. Somebody might have shuffled the patterns among the sites. Can we certify that every pattern is still in place?

One probe picks a site and asks for the parity of any selection of its eight bits. A more elaborate instrument can also use products of pairs of bits in the same question. How much does that extra operation save?

*What rank misses about an audit* gives two tables with exactly the same number of independent questions at every polynomial degree. With parity probes the optimal audits cost 64 and 65 readings. Allow the quadratic questions and both prices fall to 36. We can test for the exact old pattern at each of 36 sites. If all pass, only one pattern is left. Leave two sites untested and they could have traded places.

Even allowing a randomized audit and charging only the expected number of probes on the worst input leaves those prices unchanged when errors are forbidden. The formal proof allows the number of probes to vary without a fixed upper limit.

For a learner with a stored rule the audit could settle whether the old input addresses still work, given this model of a shuffle. A failed audit leaves another job. Where have the inputs gone? Finding a new assignment requires a different experiment.

## The value of leaving a question on the page

The page of questions lets us tell quite precisely what changed. A complicated price curve became visible by turning one dial. A lower bound on the probability of failure now holds for every batch length in the sparse example. And a reader looking for an open problem can still ask which 33 triples could share a single set of rules.

## Evidence and further reading

*Local evidence and global computation*, §§1–2.1. *The last bit of a shared computation*, §§16–17. *Composition and the entropy cone*, §12.1. *What interactions reveal*, §§4–6. *Small networks and the entropy cone* gives the 30-reader construction. *A five-eighths bound for two repetitions*, §§1–2, gives the reduction and the rules for the triples. These are manuscript results. For the audit see *Learning Which Tests to Buy*, §10, *What rank misses about an audit*, §§1–2, and the Lean theorem **expected_prices** in **Fifty.Expected**.

# What counts as one memory?

Two distant laboratories each have two buttons, labelled zero and one. Each laboratory presses one button and records a sign. The choices are independent of the source, and neither laboratory can get its choice to the other in time to affect the result. Later the records can meet.

The experiment rewards matching signs on three pairs of buttons and opposite signs when both buttons are one. For each pair, average the product of the two signs. Add the first three averages and subtract the last. This is the CHSH score.

Try writing down in advance which sign each button will give. If the first three pairs agree, all four signs must be the same. One pair has to disappoint us. Even a lottery over such lists can score at most two. Quantum mechanics allows $2\sqrt{2}$. A perfect score would be four.

What stops a physical memory from recording the perfect answers? In *When Observers Compare*, the observers could acquire a common reference, keep records, interact and even reverse their measurements. A constructed theory with all those abilities scored four. Each laboratory still saw a fair sign on its own.

The paper added a demanding experiment. Partway through a reversible comparison, toss a hidden fair coin. Either wait or apply one fixed pulse. Require the average effect on every later comparison to be just what would survive if only a calibrated sign passed through the interruption. With compatible local implementations the quantum bound returned.

Then came an objection. One way to make that pulse work required control over the whole joint preparation. What could the observers establish if the source arrived sealed?

*One Local Probe* gave the extra work to one laboratory. It could repeat a reversible pulse, change the orientation of the apparatus and count rare clicks in a detector that usually stayed dark. Its partner just chose a setting and recorded an outcome. The paper specified how the click rates in many such experiments had to agree with the original table and with one another.

If the data admit that calibrated extension, the two sets of measurements can be represented by operators that commute across laboratories. A further condition on the number of independent patterns in the entire limiting comparison gives a representation on separate finite-dimensional quantum systems. Counting rows in the original table cannot establish that condition.

## Was that one click or two?

A new difficulty appeared in the click record itself. In one version of the pulse experiment the bound follows if repeated insertions of a move produce at most four independent patterns across all allowed comparisons, with the prescribed calibration and return toward darkness. Five patterns can already accommodate a score of four.

Suppose we see five. Have we found an extraordinary memory?

Start with two ordinary quantum devices. Each clicks with probability $\sin^2 t$ at pulse angle $t$. Wire the counter to report a click only when both independent devices click. Its probability is

$$
\sin^4 t=\frac{3-4\cos(2t)+\cos(4t)}8.
$$

Near zero this begins like $t^4$. Count the constant and both signs of the two frequencies and there are five modes. An ordinary coincidence has produced the very signature that looked so interesting. The counter has one light. How many memories did we give it?

*What a Memory Must Do* took up that question by specifying the operations available on one memory. Suppose it can carry two perfectly distinguishable messages. An interval, a disk and a square all pass that test if the probabilities of answers average under mixing. Can all three support a reversible reader?

Picture the square. Its two upper corners can be told apart by reading left versus right. Their equal mixture is the midpoint of the top edge. Require a reader for every boundary point, including that midpoint. It must put a definite mark on a blank pointer, and there must be an opposite input giving the other mark.

Both upper corners must give the first mark. Otherwise their mixture could sometimes give another answer. Under the rules for the two memories, the certain pure pointer can be read and put back exactly. Reverse the reading and we can still distinguish the two corners. The other pointer mark identifies the opposite input. That makes three perfect messages in a memory supposed to hold only two.

The square is gone. Getting all the way to a ball took considerably more work.

## The place the proof could have gone in a circle

Ask a technician for a reader calibrated at a particular boundary point. Now shift the request slightly. The technician might bring back a completely different instrument. A working reader at every point gives us no assurance that the choices vary smoothly.

Yet the proof needed to know which directions a small motion of the apparatus could produce. Assuming we could smoothly tune a reader along the entire boundary would have granted much of what we hoped to explain.

The way out was to start with a single successful calibration. Run the reader, keep the branch with the chosen mark, put the known pointer back and undo the gate. At calibration this procedure filters the input down to one state whenever it succeeds.

There were two ways to follow that state nearby. One solves for a state the normalized filter leaves unchanged. At calibration the derivative of the equation in the unknown state reduces to the identity, so a local smooth solution exists. The other applies the filter twice to a preparation containing some of every possible input, then divides by the chance of success. The two constructions have the same first derivative at calibration. That was enough for the argument about motion.

Turning this local fact into a result for the whole boundary still required the restrictions on how memories combine and how many pointer designs are available. In dimension two or higher, an analytic quantity stationary along all the reader motions could take at most countably many values on the connected boundary. Even two distinct values would force every real number between them. So it had to be constant.

Applied to a suitable squared length, this result put the boundary on an ellipsoid. A change of coordinates gave a ball. Applied again to the possible motions, it showed how to approach any boundary point from any other.

## Which dimensions did the proof exclude?

How many directions can the ball have? A reader could simply swap the memory with a blank. The pointer would get everything and the original memory would always end blank. Require just one reader that leaves different states behind for its two certain answers. Also require that the specified local operations can run on one member of a pair with the other standing by, under the closure rules of the model.

The last page of *Why Three Directions?* asks for a proof in Lean starting with those operational assumptions and the rules of registration. The proof had to construct the interaction and its rotations without being handed a candidate map or three preferred axes.

The current **Selection** module does this. The ball has either one direction or three. In one direction it is an interval, the state space of an ordinary bit with uncertain value. If the memory admits at least two independent directions of variation, three remain. The resulting ball and its sharp readings have the representation of a single qubit.

Those directions belong to the memory. The geometry of an array of memories still needs its own assumptions. So does the geometry of the room.

## Evidence and further reading

*When Observers Compare*, §§1–2 and 10–17, and *One Local Probe*, §§1–15 and 22B. *What a Memory Must Do*, §§2–12, gives the coincidence and registration arguments. Compare the outstanding steps on p. 11 of *Why Three Directions?* with **Registration.bit_or_three**, **Registration.dimension_three** and **Registration.qubit** in the shared Lean library. See also **Memory.Branch**, **BranchSelector**, **CriticalConstrained** and **Coverage**. Chapters 6–8 of the monograph give the assumptions for one memory and explain what changes for a pair.

# The detector that stayed dark

A technician has flipped a bit and shifted a phase on one half of a pair of quantum memories. Which came first? In the experiment in Chapter 8 of the monograph, either reader alone sees the same random answers in both cases. Let the two readers compare one carefully chosen sign apiece and the order is certain.

That comparison takes us out of the room. If the readers are far apart, how soon can a choice made here change a reading there?

It was natural to put a detector at the far end and wait for its flag to flip. In one construction the chance of seeing a flipped flag tends to zero as the apparatus grows. Yet a listener can learn which way the signal was launched before the predicted arrival time.

The listener keeps two wave amplitudes side by side. One supplies a reference. The other interacts with the flag. The flag is almost always empty, yet that interaction changes the phase of the second amplitude. The two launches produce different phase shifts. Tune the coupling for a chosen early time and the shifts can differ by half a turn. Recombine the two paths and the listener can read the choice with an error tending to zero.

How did the information get there? The model had already supplied an interaction comparing the moving record with a reference. The two launches affected that comparison differently even before either reached its destination. A speed limit established by watching the flag alone would have missed a route built into the apparatus.

## Starting with blanks

What had the experimenter installed before starting the clock?

In *The Observer Builds a Listener*, the cells can start independently. The machine builds the histories it compares and the phase effect survives. It still begins with an input giving the direction, synchronized clocks and the interaction that performs the comparison.

A separate calculation asks how quickly a machine could put even one mark on a large supply of blanks. Give it a fixed finite controller and $N$ slots. Let $k$ slots serve as seeds. Every other slot starts in the same pure blank state. Use a nonnegative energy operator built by averaging bounded interactions of fixed order over choices of slots, with the paper's overall factor of $N$. The initial mean energy may grow at most in proportion to $k$.

Keep the number of seeds fixed. On times much shorter than $\sqrt N$, even the probability of finding a change anywhere among the original blanks tends to zero. A theory of how fast an instrument can run still owes us an account of how it gets ready.

## Keeping two accounts

A second way to lose sight of an interaction is to add up the bills too soon.

Consider two signs. Give the machine energy $+1$ when they agree and $-1$ when they disagree. Start with both signs positive and let Ada and Ben take turns flipping their own sign. Ada, Ben, Ada, Ben. The machine ends exactly where it started.

Each of Ada's moves lowered the energy by two. Each of Ben's raised it by two. One account gained four units and the other lost four. The total was zero.

*What Two Observers Owe* extended this idea to a finite quantum machine with two controllable ports. Let the controls at the two ports fire independently at random times, sampling each port's allowed operations uniformly. Keep separate accounts of the energy changes. Under the specified sampling rule, a positive long-run rate of growth of the mean square of one account is equivalent to the possibility of signalling between the ports in a separate experiment. Some preparation and some reading have to reveal the signal. Any particular choice can miss it.

Even the units tell a story. This rate has units of energy squared per time. It would take a different experiment to measure cooling power.

A more detailed experiment kept the signs and timing of the transfers. In the finite network model, suppose we have reconstructed the action at two times whose ratio is irrational. Run the corresponding matrices forward and backward in calculations. Integer combinations of the two times come arbitrarily close to any time we want. Continuity fixes the rest.

The short proof in Lean begins after a demanding piece of experimental work. Both matrices must already be expressed in the same coordinates. Two laboratories calibrating their instruments separately could give different meanings to the same entries. And tiny errors in the two matrices can spoil the reconstruction.

A workshop experiment gives a useful comparison. The six output positions of a machine could rotate between visits. Across 256 paired training histories, a learner forced to use the old coordinates needed about 872 probes per fault when the rotation was redrawn at each workshop. A learner allowed to test the six possible rotations needed about 455. One given the answer needed about 353. All found every fault eventually. The price of finding it depended on who supplied the alignment.

## A speed limit with a faster packet

Suppose we can now measure a wave's speed accurately enough to draw a map. Will the first message arrive when the map says it should?

In one model a wave can hop by one site or three. The paths interfere. A long wave near the crossing at zero momentum travels at a speed close to $5/8$. A packet made of waves clustered around momentum $\pi/3$ can travel at nearly $7/8$. The same material and the same links allow a packet to move almost forty percent faster than the map predicts.

Could the crossing speed be made adjustable while keeping every packet within it? At the crossing the frequency had to vanish and the velocity had to be stationary. With two hop lengths those requirements used up the available phase adjustments. Allow hops of length five as well and one adjustment remained free.

The new construction bounded the speed over the entire band. Then came the other half of the problem. Could a real packet in the model get there on time? In the limit of a finer mesh, with the freedom to adapt the launch to the mesh, a freely moving packet could reach the receiving region by any deadline later than the predicted travel time. Chapter 10 gives the calculation.

A correction elsewhere exposed a different gap in the map. Even a complete set of radial journeys left a transverse factor undetermined in a proposed argument for flatness. The stronger argument needed assumptions about rays in all directions.

By now an observer could map a great deal of a world that was already there. Travel times alone still left open the rate of a clock standing still. And the equipment needed to make all these measurements might be heavy. What happened to the world when the equipment was brought into the room?

## Evidence and further reading

*Where a History Can Go*, §§3–4, *The Price of a Front*, §§16–19B, *The Observer Builds a Listener*, §§1–17, and *What Two Observers Owe*, §§1–4 and 29–33. The workshop figures in *Memory after change*, pp. 7–8, cover target workshops two through eight under redrawn rotations. The velocity correction is in *The Geometry of Possible Interactions*, §§40–50. The radial correction is in *When different measurements see different geometries*, §4.

# A force the bill could not predict

It is possible to do an impressive amount of work on gravity while leaving open whether anything gravitates.

One route began with a pulse deliberately designed to be dark. Combine three settings so that two transverse shear readings cancel. There are three coefficients and two equations. At a fixed frequency the cross product of the two rows supplies a candidate combination. That part is elementary. The difficulty is showing that the cancellation does not also silence everything the experiment was meant to detect.

The subsequent proof developed a surviving witness on an open patch of each relevant spectral shell. With nonnegative charges, adequate support and explicit hypotheses about what a zero charge means, exact total silence would exclude the tested extra channels. Here the shell is the set of frequencies and wave vectors allowed for a given mass. The experiment only had to expose a patch where the charge could detect that mode. One duration could supply the patch. A different experiment combines four legs of a fixed square into a frequency filter. Each chosen size has zeros where that filter loses the signal. To recover every frequency, the fixed-square reconstruction required four sizes, and any three positive sizes could share a blind frequency. The numbers were different because one experiment needed to recover every point and the other needed to expose some open patch.

There was still an objection. What guarantees that the apparatus's measured energy actually acts as a gravitational source?

## A zero that had to stay in the answer

In *One Collision and the Field Equation*, strong assumptions about local response and scattering constrained the form of a source. They allowed the coupling to be zero. The result said something important about the possible shape of a law while leaving the existence of a force unsettled.

In *What a Record Weighs*, the pressure argument required a correction of its own. Supporting matter can compensate an unequal pressure. Inferring equal axes from the pressure of a subsystem makes the support disappear at precisely the moment its contribution matters.

Another route tried to start farther back. Could the cost of making and keeping the records that reveal geometry furnish the gravitational response? The late work produced an unusually simple rule. In a sample of three events, keep a record when the primary pair cannot communicate. Also keep a record whenever one port has a second receipt to handle.

In four spacetime dimensions, for the specified sampling and equal exposure, the dependence on the laboratory's time direction cancels at the first curvature order. The scalar part survives. This was close enough to the desired form of a gravitational action to make the missing step particularly easy to overlook.

## How to split a promising result in two

A dissipative recorder pays for repair over time. A conservative device can exert a force even while it is sitting still. To get from the first statement to the second one needs a rule for what an energy load does to the apparatus.

The new work built a conservative register that realizes the static response. It also built driven machines with the same probability law for every unloaded observation and different response to a load. Put these two results next to each other. There is a way to make the response happen. The observations proposed up to that point cannot force it to happen.

A separate approach asked what two descriptions of local time must have in common. Suppose the little advances of a clock array are applied in either order. Remove the motion common to both sequences. If the residual choice is hidden, the number of residual moves performed becomes uncertain. After many rounds, states that began one move apart can become indistinguishable. What could a memory protect through that uncertainty?

Under a repeatable compensation and a demanding retention condition, the protected readings must agree around the loop. If the readings are rich enough to describe the fields in the apparatus's own coordinates, the residual change can amount only to a common relabeling. The later argument allows the apparatus to retain noisy traces of the choices. It identifies the accumulated uncertainty that matters. A single well-chosen global parity check can defeat a bound based only on independent local marks.

This is a much sharper question to ask about an observer than whether it has memory. Which aspects of its own update history can it afford to preserve? Which must it survive losing?

## Where the two approaches meet

Inside a specific canonical model the clock condition tightly links spatial curvature to the rate at which the geometry changes. The record channels take part in the source. The model starts with smooth space, canonical fields, a common duration, restricted derivatives and enough independent local variations. Those are major commitments. Relaxing even the derivative restriction can admit a different theory.

There is now a comparison that could fail. Change a real conservative price per receipt throughout a calibrated family. Fit $\alpha$ as the negative of the spatial-curvature coefficient in the static generator. Use a time-independent geometry with unit lapse and zero shift so that the spatial and spacetime curvatures agree. Independently fit the inertia of a volume-preserving shear. With the coordinate in Chapter 13, the inertia should change by four times the change in $\alpha$. The numerical factor reflects that coordinate choice. The further prediction is the absolute change per unit price, which the receipt experiment fixes independently. A change in the refrigerator's electricity bill has no such implication.

The outstanding task is to realize the two experiments in one physical model. The machine that builds and pays for the records has to be the machine that can perform the clock comparison. Its hidden routing choices, work supply and compensation must be accounted for. We cannot give it an independent calibration for each half of the test and then celebrate their agreement.

<!-- turn -->

## What to keep

It is tempting to preserve only the successful constructions. If we had done that in the workshop, we would have retained a controller that completed an order in five presses. The interesting fact would have disappeared. The controller that failed already knew the last two moves. A change at precisely the third command made that knowledge usable.

There are now several places in the mathematics where we know almost as precisely what to change. Alter the command set. Transplant just the dormant rule. Let the detector retain a phase. Preserve one bit of global routing history. Put a load on two machines with the same distribution of unloaded histories.

That is why this history belongs beside the proofs. A theorem records what survived the test. The history records how to find the next test.

## Evidence and further reading

*From a Dark Pulse to Gravity*, *What a Record Weighs*, p. 24, and *One Collision and the Field Equation*, pp. 1 and 19. See **Radiation.Silence** and **Flight.Minimum** in Lean for the different quantifiers. *The Cost of Measuring Geometry*, §§2–16, 17–27, 34 and 40–42, supplies the two arguments. Episode 9 explains a limit on finite clock advances. Chapters 11–13 of the monograph include the conditional routing calculation and its global parity exception. Those chapters are research arguments, separate from the checked Lean results.

*On the record.* The dates in this history refer to the documents available through 29 December 2026. The sequence follows explicit questions, controls and corrections where possible. It leaves publication priority and independent experimental validation open.

# The word that changed the answer

For a moment the easiest experiment seemed decisive. Cover one qubit of a connected box. Demand a classical bit that can be read perfectly at any time in an open interval. In the generic networks of *What One Bit Forces*, even giving the reader the exact time will not save that bit.

Change *perfectly* to *with very small error*.

In a hundred-qubit version of that very box it is possible to store fifty label bits, lose any one known qubit and recover the label with error below two parts in a trillion. The estimate holds at every time. We still only ask to read once. Preparing the label and making a global measurement on the remaining ninety-nine qubits might be far beyond the resources of an observer built inside the box.

The natural temptation after the first result was to give the observer access to everything it needed on the grounds that partial access was hopeless. The second result took that argument away. A realistic tolerance could leave the observer with much more memory than the proposed test demanded.

## Keep all the material and lose the schedule

A different question survived. Return every site to the reader. Let one extra interaction start and stop while the box runs. Nobody saves the timing. Can the box retain even one bit without error?

One way to make that possible is for the contact to change only the speed of the original evolution and add a common phase. Energy labels survive either change. The surprise is the converse. For a generic connected network of at least seven qubits with free one-site and pair terms, those are the only contacts built from one-site and pair terms that permit such a perfect bit under the open timing uncertainty in Chapter 14. The experimenter can choose the contact after seeing the whole network.

There were two very different obstacles. One was mathematical. The argument needed to control all the ways a designer could arrange for selected transitions to vanish. Testing a thousand randomly chosen contacts would barely touch that problem. The proof uses exact rank checks on the eleven seven-site trees and a mathematical argument that carries the result to larger connected networks. The finite calculations can be repeated independently of the argument that extends them.

The other obstacle was physical. Who starts the extra interaction and then conveniently forgets when it happened? *The Cost of Returning Ready* describes a moving cursor in a fixed apparatus. The cursor's position affects the contact. At readout the cursor is inaccessible. Almost every design in the prescribed family works for every pair of generators of the chosen dimension and every positive observation time. The price is a large additional system. A machine that gets to inspect the cursor has a different opportunity.

If the contact never acts at all, the bit survives. The theorem permits that answer. An argument for gravitational response still has to explain both why this experiment is relevant and why the response is nonzero.

## The day the clock came home

The order test from the previous episode needed a correction. Take flat spacetime. Advance a line of clocks by a uniform amount, then tilt their time slice. Exchange the order. After comparing at the same positions, the difference can be cubic in the step size. The second-order calculation misses it. Demanding perfect equality at every finite step would have rejected a flat world.

Another idea was to have a rotor take the system out and back. At the end of each turn the observed fields are exactly where they started. Look instead at the oscillator that helped make the excursion. With the prescribed phase locking its momentum can accumulate the same impulse on every turn. Twice as many turns cost four times the stored energy. This test sees a mismatch precisely where inspecting the returning fields cannot. It also makes the new premise plain. The oscillator has to feel the right load.

## What did the survivor actually compare?

Let a packet choose neither route exclusively. Split it, recombine it and return the sum to the entrance. The difference escapes. If nothing escapes on the first lap we know the routes agreed on one input. If nothing escapes on the second, we have learned something else, provided the first lap sent the packet somewhere new.

This was a way to let an experiment choose its own sequence of questions. It even tells us when the experiment has asked enough. The returning states must span the space on which we want to certify agreement. The Lean proof singles out that span. A thousand passes around one unchanged ray can miss the very next direction.

In the more general model a carrier emits a message and a second carrier can accept it or lose it. When the emission thoroughly mixes the first carrier, a persistent joint state forces the receiving operation to be the stationary reverse in a suitable frame. The result came with a particularly useful check. In an earlier formula, a two-level receiver could return probability **two** from a normalized input. The matrices were individually normalized, but the operation used the adjoint on the wrong side. Writing out the accepted projection made the error visible. Chapter 15 keeps the failed example beside the repaired calculation.

The workshop learner at the beginning knew how to finish an order. The proposed receiver here had passed a familiar normalization test. In both cases the most useful evidence came from running one specific input all the way through.

## Evidence and further reading

*What One Bit Forces*, §§2–10 and 13–23. *The Cost of Returning Ready*, §§32N–T. *What the Clock Gives Back*, §§34–35 and 38–41. Chapters 14 and 15 of the monograph separate the spectral argument, the cursor and the returning packet. The finite loss and dark-port bounds can be found under **Observer.ReturnLoss** and **Observer.DarkPort**. The corrected projection law, persistent receiver and failed convention are formalized in **Observer.Receiver**. The programs for the network proof verify finite cases. The induction and the physical interpretation require separate review.
