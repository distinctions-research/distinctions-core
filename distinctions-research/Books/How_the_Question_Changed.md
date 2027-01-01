# Before there was an object

We began with a question about arithmetic tensor geometry. It was a question about the cost of sharing information in a calculation. When several parts of the calculation need the same quantity, where should it live?

Within a few minutes we were wondering how much of mathematics one could approach through the study of computation. Then we found a question we could try on paper.

*How much of a theory of computation could we build if we began with the possibility of telling two things apart?*

There is a small difficulty in the last four words. We seem to have granted ourselves the two things.

Ordinarily we put an object on the table and ask what we can learn about it. On 15 December 2026 we tried reversing that order. We would write down the questions first. We would say which answers could go together. Then we would see what there was to put on the table.

## Three questions without a subject

Call the questions $a$, $b$ and $c$. Leave their meanings blank. Each takes yes or no for an answer. There is one rule. The number of yeses must be even.

<!-- figure possibilities -->

Read along a row. There is a way for every question to have an answer, all at once. Read down a column. A single question divides the four possibilities into two pairs. Exchanging the words *yes* and *no* on that column would leave the division intact, provided we translate the rule along with the names.

This was the first sense in which we could speak of an object. It was one complete, consistent way of answering the questions.

<!-- turn -->

Now cover the last column. All four objects are still there, each recognizable from its first two answers. Cover a different column and the same thing happens. Any two questions suffice.

Here is the curious part. Suppose the entire record of our world has survived in three books. One gives every pair of answers ever allowed for $a$ and $b$. The others do the same for $a$ and $c$, and for $b$ and $c$. From those books alone, how many objects would we know there were?

Every book contains all four pairs. A world with eight objects, admitting every triple, would leave exactly the same three books.

The archivist has kept enough to identify any object in the world, given its law. The law itself has gone missing.

## A place for the reader

Someone who can ask only $a$ lives with a further ambiguity. On hearing no, that reader must keep both $000$ and $011$ in play. For every purpose available to this reader, the two can take each other's place. A colleague who can ask $b$ sees the difference at once.

So even in this little world, two questions about identity have come apart. Which arrangements are possible? Which of them would make a difference to somebody here?

The reader still enjoys a considerable privilege. We give her a question and let her ask it whenever she likes. Much later we would have to find room in the world for her instrument, for the record it leaves and for the means of asking again.

First we owed her something more elementary. She could tell us which of four things lay before her. She could not yet say what any of them could do.

## Evidence and further reading

The opening recalls the questions that led to the project. The first dated mathematical account is *Distinctions and computation*, version 1.0, 15 December 2026, pp. 1–5. It specifies the questions and their joint constraints. The three books illustrate the parity example on p. 2. The vocabulary, the compatibility rule and the logic used to reason about them are inputs. The dates here follow the project record in UTC. Where investigations overlapped, the episodes follow one question at a time.

# What survives a change of names?

Leave the four rows on the table. Make a second copy of the table and lay it beside the first. A line from one row to another can now say something new. If we start here, we may go there.

We could draw a line from each row to itself. We could send every row to $000$. We could send the four round in a circle. Each proposal respects the rule about even numbers of yeses. One leaves everything alone, one forgets where it started and one could keep time.

The first rule had given us a collection of possibilities. To get a computation going we had to specify which transitions were allowed, how to choose one and in what order to apply them.

## The search for an invariant

Imagine that I have built one of these machines. You ask to see the drawings. I send them, having taken the precaution of changing the name of every internal state. On the panel I leave the buttons and lights exactly as they were.

How could you tell that I had changed anything?

You could ask me to start the machine in a particular condition, press a sequence of buttons and read a light. You could choose another sequence and have me start again. For every starting condition, imagine writing the answers side by side, leaving a column for the light as it stood before the first press.

This is the table we were looking for. If $x$ names the starting condition, $w$ the sequence of presses and $g$ the light we read, its entry is

$$
H(x,w,g)=g(F_w(x)).
$$

Here $F_w$ means carrying out the presses in order. Rename the starting condition, follow the renamed arrows and read the same light. Every answer survives. Only the names at the left edge of the table have changed.

<!-- turn -->

Now let two rows agree all the way across. Press the same button on each machine. Could the new rows disagree somewhere?

If so, put that button in front of the sequence that exposed the disagreement. We would have found a difference in the original rows. When the table includes every finite sequence, the argument works after any button.

We had begun by asking what could replace an object in a description. We now knew when one state could replace another in a machine that was still running.

## How many questions does a name cost?

A row of the table may run on forever. We can still give it a short name if there are few different rows. Consider nine. Four bits will name any one of them.

Suppose the machine has eight windows. You can open one at a time. In one design the windows are lit from the left up to some cutoff, possibly none. In the other, at most one window is lit. Again there are nine possibilities in either design.

<!-- figure windows -->

In the first machine open the fifth window. A light leaves four possible lengths, darkness five. Keep dividing the remaining range as evenly as possible. Four looks always suffice, and three looks could give only eight different histories.

In the second machine try to establish that every window is dark. As long as one remains closed there is somewhere for a light to hide. We may have to open all eight.

The name fits in four bits in either case. Imagine how helpful it would be if the machine could simply tell us its name.

<!-- turn -->

## One more button

For a while it seemed reasonable to blame the expense on our choice of windows. The first manuscript had a machine in which the reader could watch the very same light throughout. Changing one of the two buttons altered the number of independent predictions beyond recognition.

Put ten bits on a wheel. A lamp can be on or off. One press of the first button takes the bit under a pointer, flips the lamp if that bit is one, then advances the wheel one place. Watch the lamp before starting and after each of ten presses. Each change or lack of change tells us the next bit. With unrestricted starting states we need eleven bits to remember the entire wheel and lamp.

Give the second button the job of undoing the first. After nine presses in any order the wheel has moved by one of ten possible net amounts, from nine places back to nine places forward in steps of two. There are ten different predictions to keep.

Now give the second button a new job. It advances the wheel just like the first but consults the **next** bit instead. Each of the nine presses is a choice between neighbours. Two different sequences first disagree at some position. The bit under the pointer there enters one calculation and misses the other. No later press can reach back to it.

That gives $2^9=512$ different predictions. In fact, write a lit lamp as $+1$ and a dark one as $-1$. Over equally weighted starting states these predictions are mutually perpendicular. In the product of any two, reversing the bit at their first disagreement pairs every plus with a minus. The ten predictions on the old wheel are independent by the same cancellation.

Both wheels still need eleven bits. What jumped from ten to 512 was the dimension needed to recover all the nine-press answers by linear combinations of a common list of features. A reader allowed to turn the wheel can do the calculation as it goes.

What would a learner actually pass on to the next step of a calculation?

## Evidence and further reading

*Distinctions and computation*, §§4–7, gives the response table, the closure condition for updating a row and the general wheel calculation. The lower bound on memory uses all possible future lengths. The prediction comparison fixes the length at nine. *What a learner keeps*, p. 4, gives the two prices for identifying one of nine possibilities.

# Two ways to make 02

Try these additions from right to left.

$$
100+902 \qquad\qquad 101+901
$$

After two columns, stop. Both answers so far read $02$. There is no carry in either sum. To the left, waiting for us, are the same two digits, one and nine.

A network trained to add gave $1002$ for the first sum and $0002$ for the second.

The natural place to look was the carry. We could ask the network whether it had one. After two columns, on this test, it always got that question right.

## What the next column heard

Sixteen numbers went from one column to the next. A reader could extract the carry from them. The circuit that did the next addition was free to listen to all sixteen.

This time we could build the response table. Pause the network after two columns. Offer it each of the hundred possible pairs of next digits in turn, always returning to the same saved state. Write down the digit it produces and the overflow. Then do the same for another history.

For ordinary addition there are only two distinct rows. To see why, imagine having to finish somebody else's sum. They can cover up the two columns on the right as long as they leave you the carry.

Across sixteen trained networks, the smallest number of different rows found in any one network was 1,908. The largest was 2,759.

All those extra ways of remembering the past gave it extra ways to intrude on the next addition. What would happen if we let the next column hear only the network's estimate of the chance of a carry?

<!-- turn -->

## A longer sum

Both kinds of network had trained on sums at most two columns wide. At 128 updates the version with sixteen numbers got 99.65 percent of the short sums right. On sixteen columns it managed 2.84 percent. The version with the narrow channel got every sixteen-column example in that sample right.

Even a million correct sums would leave a question about the next one. Here an argument could go further. Draw a narrow interval around zero and another around one. Check that for each possible pair of digits, *every* message in the correct interval gives the right output digit and sends the next message safely into its own correct interval. Begin at zero. The length of the sum has disappeared from the argument.

The check succeeded for 32 saved feedforward models with the carry channel, under real arithmetic with the recorded coefficients and a disturbance allowance of $1/512$ between columns. We had given those models a remarkable hint. We knew in advance which single distinction would suffice.

## A lesson that never asked

Another experiment turned the difficulty round. Eighteen input bits determined six hidden features, $A$ through $F$. A learner was taught six questions about them. In one recorded world, only one of the six questions mentioned $A$. It asked whether $A$ was off and $B$ was on.

Hold $B$ off. Change $A$ without changing any other feature. All six correct answers remain as they were. Now ask whether $A$ and $C$ disagree. The answer has reversed.

A perfect record of the six old answers could be too poor a description of the input for the seventh task. The learner might still have kept the needed distinction somewhere inside. How could we find out?

One way was to arrange for a lesson to come round again, in circumstances just different enough to reward a learner for remembering what the old questions had in common.

## Evidence and further reading

*What a learner keeps*, pp. 5–6, records learner 41000, the one-column comparisons, the development curves at learning rate 0.009 and the interval checks. The two accuracies are sample means. The proof concerns the specified saved models. *Distinctions and computation*, §18, p. 19, gives the six original tasks and the new pair. It distinguishes the final binary answers from the real values a model might also retain.

# The advantage that disappeared

At lesson twenty-four a learner could find all fifteen pairs of groups it needed. Eight lessons later it could find none. Its score fell from 93.53 percent to 52.16. A search of its memory turned up the old seating chart, intact.

The school was a computer experiment, reported on 15–16 December 2026. Imagine 24 pupils sitting in six groups of four. The learner has been here before, though nobody announces its return. In its absence one pupil from each group has traded places with another. How soon can the learner find out who sits together now?

Each pupil is a numbered switch. A lesson secretly picks two groups. Each group gives a yes or a no according to a new rule for its four switches. The teacher might answer yes if both groups say yes, or if exactly one does.

To see what reaches the learner, start with the switches in some hidden setting. Flip the first switch, write down the teacher's answer and put the switch back. Do the same with each remaining switch. A lesson consists of those 24 answers. Sometimes the whole row is reversed. Each entry also has an independent four percent chance of being wrong.

Over many lessons certain switches keep affecting the same answers. The learner uses those coincidences to draw up possible charts. For each of 32 learners a twin had made the earlier visit with the names of the switches scrambled. On their return the two saw identical evidence. Any advantage of familiar names had to come from the earlier visit.

At each checkpoint a separate reader took the proposed groupings, learned from 48 examples of each new problem and answered 1,536 further cases. The score gave equal weight to getting yes right and getting no right. An unwavering no would earn 50 percent.

After sixteen lessons the learners with intact histories averaged 82.43 percent and their twins 52.44. By lesson 128 both groups averaged 95.18 percent.

<!-- figure twins -->

A final exam would have lost the entire advantage. The date of the first good score could be equally misleading. By lesson sixteen, 26 of the 32 learners with intact histories had scored at least 80 percent once. Only 13 managed it at lesson sixteen and every subsequent check.

Return to the lost seating chart. At lesson thirty-two the learner had begun its search from a different chart. Give it all the evidence available at thirty-two and just the starting point it used at twenty-four. All fifteen useful pairs come within reach again. Its score rises to 93.35 percent.

Before adopting this as a remedy, try the very same change on a learner whose score had risen from 52.71 to 93.10 percent. It falls to 52.65. Switching starting points was how this learner found the useful chart.

Six learners lost more than thirty points at that step. Going back raised their mean from 56.86 to 89.32 percent. We could pick out those six because we had already seen them fall. Across all 32 histories the mean rose from 81.23 to 85.20. A learner in the middle of a lesson would have to decide when to go back without even knowing it was on the thirty-second lesson of a return.

## What a learner would have to notice

Suppose we let the learner keep both starting charts. It would have to decide which one to try or how to divide a limited search between them. It might learn something useful from the order in which its own predictions began to fail. Judging that proposal would require another experiment. The replay gave us a choice worth offering, and a warning about choosing on the learner's behalf.

## A branch that stayed separate

Another problem from that week concerned seven arrows of unit length in a plane. For every ordered pair, including each arrow paired with itself, charge the absolute value of the inner product raised to a positive power $p$. Arrows on the same line cost one, perpendicular arrows zero. As $p$ rises, partial overlaps get cheaper.

Place four arrows on one line and three on a perpendicular line. The total is $4^2+3^2=25$, whatever the power. At $p=2$ we can do better. Place three arrows along the horizontal and two along each of two lines tilted equally above and below it, with the squared cosine of the tilt equal to $1/8$. The total falls to 24.5. Somewhere on the way to two, the advantage of repeating just two directions runs out.

For odd $N\geq 3$ let $p_N$ be the end of the initial range of powers for which the most even split between perpendicular lines is optimal. Adding two arrows strictly increases that threshold, and the thresholds approach two. The Lean proof establishes both parts of Ben-Av and coauthors' Conjecture 3.3 and gives the rate, $N(2-p_N)\to 1/\ln 2$.

## Why the date matters

The manuscript on arrows is dated 16 December. It begins with a Euclidean plane. In the later investigation of physical memory, even the roundness of the set of states will need an explanation. The arrow theorem supplies no premise for it.

The returning learner had its own reason to care about a change of description. Changing the starting chart could put a familiar computation out of reach. In the second edition of the framework we tried putting an even stronger demand on a replacement. What if somebody wanted to reach inside and change it?

## Evidence and further reading

*What a learner keeps*, pp. 7–11, gives the paired histories and search replays. The two individual learners are 51051 and 51038. See *When does it pay to repeat a direction?*, p. 1, and *Distinctions Mathematics*, p. 1, for the threshold and the seven-arrow example. In the planar Lean project see **ben_av_conjecture_3_3** and **critical_first_order**.

# The day a command went missing

Imagine sliding a table of answers into the space left by a missing part. For every question the rest of the machine could ask, the table gives the answer the part would have given. Where could the substitution go wrong?

On 18 December we returned to the response table. This time we wanted to know which of its columns we could afford to leave out.

Take a device with three legal settings, $00,01,10$. A reader can see only the first bit. We could give $00$ and $01$ a single entry in the table. Both show zero.

Now let the reader press a button that exchanges $00$ with $10$ and leaves $01$ alone. After one press the first setting shows one and the second still shows zero. The reader has learned to see the second bit without acquiring a new sensor.

The argument about putting a button in front of a test tells us how to protect the substitution. Include every sequence the user can perform. A more awkward question remained. How much of our conclusion depended on the particular buttons we had given the user?

Then a reviewer took a command away.

## Three counts part company

Begin again with two bits, this time allowing all four settings. The first bit is a flag, open at zero and closed at one. The second holds the payload. Four commands let us write either value to either bit. Take away the command that writes zero to the flag. Once closed, it stays closed.

First ask how many ways there are to summarize a setting if we must update our summary from the last summary and the new command alone. With all four writes we can keep neither bit, the flag alone, the payload alone or both. With one command missing, a fifth possibility appears.

Remember the payload while the flag is open. As it closes, forget the payload. No later write to that bit can trouble us. Restore the missing command and someone could reopen the flag tomorrow, expecting us to remember the value we discarded today.

Next give a procedure one opportunity to run a sequence of commands, possibly empty. Compare procedures by their final effect on *every* starting state. For each bit there are three possibilities. Leave it alone, write zero or write one. Only the last write matters. The four commands give $3\times3=9$ procedures. Without a way to reopen the flag, $2\times3=6$ remain.

For the third count, ask an engineer to make each command reversible. From one prepared state per visible setting, the simulator must show the correct two bits after any sequence of up to eight commands. How many states must the engineer provide in all?

Pick a destination with payload zero. Writing zero to the payload reaches it from either previous payload. If we are to undo that write, the two pasts must still be distinguishable somewhere in the simulator. The same argument works for every destination, since both payload writes remain available. At each step the lower bound on the number of states behind each visible setting doubles.

Eight steps cost at least $4\times 2^8=1{,}024$ states. Eight spare bits will do. Queue them up, all blank. Take the first spare bit, flip it if the requested value is one, swap it with the bit being written and move the spare to the back. An inverse operation can bring the old value forward and undo the swap and flip. For eight writes the front of the queue always supplies a fresh blank.

The missing command gave us one more safe summary and three fewer procedures. The engineer's bill stayed exactly where it was. The payload alone had already forced the full price.

<!-- turn -->

## The same classes in a different code

Suppose we agree on which settings belong together. Can we at least agree on the smallest change that will get us from one class to another?

Place three switches beside a lamp. A setting is legal if at least one switch agrees with the lamp. Start with everything off. We want the lamp lit, with either a mixed panel or all three switches on. Prefer one edit to another if it touches a strict subset of the positions the other would touch. Turning on one switch and the lamp beats turning on everything.

For a shorter description, give the panel a single variable with three values, all off, mixed or all on. Record the lamp separately. Now either solution changes the panel variable and the lamp. The two edits tie.

Write the panel down a third way. Is any switch on? Are all switches on? These two answers distinguish exactly the same three classes. From the dark starting state, a mixed panel changes just the first answer and the lamp. A fully lit panel changes both answers and the lamp. Our preference has returned.

A translation between the last two codes loses no fact about the three classes. It can still change a decision. Up to this point we had been choosing the questions and writing the codes. What if we put that choice in the hands of the learner?

## Evidence and further reading

*Distinctions*, second edition, opening question and §§1, 5, 7–9. *One missing command*, §§1–2, credits the two-switch counterexample to independent review and gives the three counts. *What can a distinction do?*, §5 and Appendix C.1, gives the lamp example and finite checks. In this example the lamp may take either value when the switches disagree. The lamp at the start of the monograph has a fixed response rule.

# Who chooses the questions?

A courier picks up a parcel. At the entrance to a tunnel a sign gives the destination. At the other end the road divides.

Stand at the fork. Everything the courier can see is the same whichever way the parcel ought to go. We know how to repair the description. Add a question about the last sign. We did much the same thing for the adder when we gave it a channel for the carry.

We were getting good at designing questions for machines whose work we understood. What would it take for the courier to find the question?

## Three jobs for a learner

The original division of labour gave Triad its name. One part learned distinctions in the incoming evidence. Another learned rules for acting on the answers. A third chose changes to the learner itself. A useful question might earn a place in memory. Two questions, once learned, could become the ingredients of a third. A question that used to matter might lose its place.

The experiments varied how much of that work we left to the learner. One version could choose up to eight questions about its past from a collection of 383. A later family could build new questions by composing small programs. We had to say each time what the learner was free to change.

In the courier experiment we could intervene quite precisely. Let the courier learn for 25,000 steps. Freeze learning and exploration. At the instant the planner consults its memory, reverse the first of the selected bits. The sign at the tunnel entrance stays as it was. So does the courier's experience up to the intervention.

Across 24 training runs, deliveries in 5,000 decisions fell from a mean of 998.7 to 96.2. In seventeen runs the first bit happened to be the comparison with the last destination cue. We found those seventeen by inspecting the trained couriers. In that group, reversing the comparison cost every delivery.

The learner had made a choice that mattered. We had written the question it chose.

<!-- turn -->

## Seven discoveries and a coin toss

In another trial Triad received a panel of sensor readings. Seven hidden pairs mattered. Each pair contributed a one if the two readings differed. The right action depended on whether the number of ones was odd or even.

After each choice the learner heard whether it was right and received a six-bit symbol. Knowing its own choice, it could reconstruct the right answer. Together that answer and the symbol uniquely identified the seven hidden contributions, in a code the learner was never given.

That made a small piece of detective work possible. Wait for the same complete report to recur. If some proposed contribution had changed between those two occasions, strike it off the list. For all seven real contributions the answers must have stayed the same.

In 64 fresh histories the median learner had admitted all seven by action 52. Over 65,536 actions per learner the mean score was 50.006 percent.

Why was it so hard to spend the discoveries? Pick any proposed rule that misses even one of the fourteen necessary inputs. Reverse just that input. Its partner stays put. One pair changes its vote and the right action reverses. The proposed rule gives the same answer as before. Under the fair independent inputs of this trial, one member of every such pair of cases will defeat it.

Of the 87,538 definitions created in those histories, none consulted all fourteen necessary current inputs. The argument accounts for the limitation of the proposals. The controller could also fall back on its own state. Its score had to be measured.

We could now ask a question that would have sounded peculiar when we began. Suppose the learner had already discovered everything it needed. Could we let it keep the discoveries and change only the way it read them?

<!-- turn -->

## The control that nearly settled it

The notebook of 21 December records a separate replay of 128 histories. Stop at action 96. Let several readers inspect the same evidence, then give them 512 new cases each. Nobody receives another lesson.

The ordinary reader scored 50.31 percent. A reader fitted to predict the answer by taking the parity of a selection of the discovered bits scored 99.78 percent. It looked as though we had found an extraordinary use for the seven discoveries.

Then someone tried fitting the same kind of rule directly to the original inputs. It got every case right.

Of course it did. Taking the parity of seven pairwise parities simply counts the parity of all fourteen readings. We could throw the seven pairs away.

Change four of the seven pairs. Make each of those four contribute a one only when **both** its readings are one. Now a contribution can depend on a coincidence. No choice of individual readings to count modulo two will reproduce that rule on all inputs. Hold one member of a pair at zero and its partner has no effect. Hold it at one and the partner matters every time.

The fit on raw inputs abstained, leaving the fallback reader at 49.96 percent. Applied to the discovered bits, the same fitting procedure scored 100 percent.

We had supplied a particularly fortunate way of reading the discoveries after seeing the puzzle. A richer reader could have searched for products of inputs from the outset. What the comparison established was how the questions available to a reader could put a computation within its reach.

In a workshop the reader could pay for a better calculation by spending a little more time. By the time the need for it became obvious, there might be no time left.

## Evidence and further reading

*What can a distinction do?*, §10 and §10.1, distinguishes the implementations of Triad and reports the courier controls. The planner and the temporal tests were supplied. *The Third Command*, pp. 3–4, separates the 64 fresh histories from the 128 histories per family used for the frozen comparisons. The coded reports provided supervision. The learner received no decoding table.

# Sixty accepted commands

By the time the first order expired, the workshop had accepted all five commands. It accepted the next five too. At the end of twelve orders the machine had done everything the learner asked of it, sixty times in succession. The dispatch tray was empty.

Here is the first order. Button four makes one unit of an ingredient. Button two takes three units and makes the item. Button six sends it out. In its first 192 commands at this workshop the learner had discovered all three rules.

It pressed four, four, one, one, zero.

Stop after the first two presses. There are two units on the shelf and three moves left. We can still make the third unit, assemble the item and ship it. One press spent making another ingredient, however useful that ingredient might be tomorrow, will put this order beyond reach.

Go back to the saved state. Keep everything the machine has learned. Change **one** command, the third, to a four. Then give the learner back the controls.

<!-- figure fork -->

It pressed two and six.

The last two moves of a successful plan had been there all along. What could have told the learner that it needed help with the third?

A planner allowed to search the recorded rules from the outset filled all twelve orders. Waiting until an order expired saved eleven. Waiting for the workshop to reject a command saved none. The signal that should have summoned help never came.

On another installation the learner had yet to discover which button dispatched the goods. Searching the rules it knew saved no orders there either.

These workshops were chosen after the results came in. To judge the value of the extra computation we need the whole comparison. Across 240 installations at the same 192-command checkpoint, allowing search raised the share of orders delivered from 83.47 to 95.76 percent.

For a better average, we might invest in search. To rescue the next order, we would like to know which difficulty we face. Is a rule missing? Can the learner bring it to bear before time runs out? How will it recognize the need to reconsider a move that worked exactly as intended?

## The value of a second look

An earlier paper on observers had isolated the timing problem in two ticks of a clock.

A machine gives a cue with probability one in a hundred at each tick, independently. Somewhere on the bench is another machine, identical except that it marks its second cue with a different sound. We get one tick to listen. In one trial out of a hundred we can afford to stay for a second tick.

The first sound tells us absolutely nothing about which machine we have. When should we stay?

Choose our longer trials by lottery. To hear the special sound in a trial with the second machine, we have to win the lottery and get two cues. That happens once in a million trials on average.

Stay whenever we hear a cue. We spend exactly the same fraction of trials listening longer, on average. This time both cues suffice. We hear the special sound once in ten thousand trials.

A hundredfold improvement from a clue that tells us nothing about the answer. It tells us when an answer might be within reach.

The workshop gave that calculation an awkward twist. Either way we used our second look, a customer was waiting. We would have to charge the time spent deciding against the time left to act.

## Evidence and further reading

*The Third Command*, pp. 1–2, gives the recorded sequence and the comparison across installations. The single forced press and the policy of allowing search throughout are distinct interventions. *How long until a difference matters?*, p. 3, and *When should an observer keep looking?*, §1, give the two-tick model. The rule for continuing is supplied. Both rules give the same distribution of listening times under either hypothesis.

# What was the learner carrying?

We know when to intervene in the first workshop because we have seen the order expire. How much of its own past would the learner need to decide when to stop and think?

In a later workshop each order allowed eight commands. Searching for a plan used up two of them. On the fifth order, two copies of the learner both chose to search. Both missed the sale.

The sixth order began with a question the planner had learned to ask of its history. *Did I choose to think last time?*

For one copy the answer was yes. It let the ordinary controller act, and the order went out. The second copy had precisely the same experience to draw on. Whenever the planner looked up what to do, however, the experimenter cleared that one bit of the address. The rest of the machine kept the complete history.

The second planner asked for a search on each of the next six orders. Of twelve orders, the intact copy shipped ten and the altered copy four.

That workshop, too, came to light after inspection of the runs. A fresh test repeated the edit on 600 new installations at three planning speeds apiece. Across 21,600 orders per branch the number of search requests rose from 667 to 1,840. Deliveries fell by 98, about 0.45 percentage points.

One case lets us watch a particular bit change the course of a day in the workshop. The wider test tells us the average cost of losing that bit for this trained planner. A separate comparison found a simple rule based on failure and planning speed that did better still. How often a new round of training would discover the useful question remains open.

## A deletion with no effect

Another learner built rules from sensor readings taken at particular delays. It could combine two available inputs at a time. One operation, exclusive or, gives one when the two inputs disagree and zero when they agree. We will call it XOR.

The learner took the XOR of $A$ and $B$, then the XOR of that answer and $C$. Call the resulting rule the triple. By the fifth acquisition the learner was drawing on the old pair to make a new rule that never used the triple. Suppose a careful keeper of the archive made room by discarding that apparently idle rule.

The experimenter did so. When the old triple came up again the learner took longer to recover it, but eventually succeeded in all 48 staged histories. An examiner who came in at the end would have found no damage.

Now ask a question the learner has never answered. Take the XOR of the triple and a new reading, $G$.

With the triple still available, the learner can offer it and $G$ as its two inputs. Without the triple it must discover an intermediate calculation before the new task will reward it. Success meant at least 80 percent accuracy in each of two consecutive blocks of 512 decisions. Under the original search budget, the intact learner succeeded in all 48 histories. The learner with the deletion succeeded in none. Restoring the rule at the wrong delay gave one success.

A 24-bit description containing two input addresses and a truth table brought back all 48 successes. The learner could never select that description directly as an action. Having it available *inside another rule* was enough. A larger executable record also sped up relearning the old task.

There was a way to restore all 48 successes while leaving the triple out of the archive. Let the learner propose an intermediate calculation and combine it with a further input in the same update. The expanded search offered 1,152 possible intermediates. We could now describe exactly what work the old memory had saved.

<!-- turn -->

## A full archive and a moving bottleneck

In a longer experiment eight controllers each had room for 576 ordinary logic gates. By the ninth circuit of the tasks every slot was full. Over the final 7,061,707 decisions no gate entered or left those stores. Yet in 1,914 of 1,943 later blocks, at least one stored gate still contributed to the answers.

Two unfamiliar tasks gave these experienced controllers trouble. In one they had to remember the last binary cue across a silence. In the other they had to give the XOR of two of three displayed bits. For comparison, blank learners began with the same ages on their counters and matched settings for exploration.

Over a follow-up of 2,048 decisions the older learners trailed by 5.69 percentage points on the cue and 3.18 on the XOR. If the crowded stores were the problem, clearing them ought to help. A reset of the action models, including their gates and evidence, left shortfalls of 5.19 and 2.42 points.

Keep the action models. Clear the planner's table, its stored experience and the history it uses to address the table. The gaps fall to 0.99 and 0.06 points.

The full archive had been visible for millions of decisions. It took two different resets to send us back to the planner, where changing a single bit could direct a familiar request to a different place.

## Evidence and further reading

*When Triad Stops*, pp. 1–2, describes the paid orders and the unrestricted lookup edit. *What the last rule forgot*, pp. 1 and 4, in *Recovering Abstractions*, gives the deletion and the wider search. See *What can a distinction do?*, §§13–13.3, for the success criterion, the two stored forms and the separate continuing-controller study. The experimenter selected the dormant rule and the moment of deletion. How a learner could choose what to keep in advance remains open.

# The review that moved the clock

How much of a good education could we replace with a faster computer?

Two lessons made it possible to ask that question quite narrowly. Lesson $X$ teaches a rule about two inputs. In one family the rule asks whether both are on. In the other it asks whether they disagree. Lesson $Y$ takes the XOR of that answer with a third input. The final task, called the target, adds a fourth input in the same way.

Teach both lessons in order, either one alone or neither. Fill the time of each missing lesson with an unrelated task. Once the target begins, count all 80 decisions, including the ones the learner spends finding its way.

Let $a$ stand for accuracy, with the subscript recording the lessons the learner received. To find out how much more $X$ was worth to someone who also received $Y$, compare the gain from $X$ in the two circumstances. Subtracting gives the interaction

$$
a_{XY}-a_X-a_Y+a_{\varnothing}.
$$

An independent follow-up began with a learner that could search pairs of inputs and reuse old solutions. The interaction was 43.24 percentage points. Give that learner one more facility. After fourteen steps without settling on a rule, it may begin scanning larger templates, each check trying a candidate formula on three or four inputs.

At 500 additional checks per eligible step, the interaction fell to 0.51 points, with an estimated 95 percent interval from $-0.53$ to $1.56$. At 1,000 checks the learner given only $Y$ scored 94.50 percent. Its classmate with both lessons scored 94.51.

The extra work seemed to have taken the place of lesson $X$. An independent reviewer of the fourth manuscript asked when the learner had done that work.

## Which side of the boundary?

The counter had been running throughout. The same tally could have described a learner that solved the target from scratch or one that had arrived with a useful rule already in hand.

The addendum of 25 December replayed the histories with $Y$ alone. Allow the extra scan during the earlier lessons, then switch it off as the target begins. In a second run, do just the reverse. Both learners keep their ordinary search.

<!-- figure timing -->

With the same allowance of 1,000 checks per eligible step, the learner obliged to wait for the target tried 65,266 extra templates on average. Its classmate had tried 21,047 before the target and none after. The late starter did more than three times the work and scored 58.46 percent. The early starter scored 94.50.

There was a price at which the late starter could nearly catch up. Raise its allowance to 30,000 per step and it reached 94.00 percent. The comparison fixed the rate limit within each test, leaving both total work and elapsed time free to differ. Having time to look earlier had made a calculation affordable when time was scarce.

## Transplant the suspected cause

An early search might alter hundreds of later choices. It could change which observations the learner took seriously, what it predicted and what it kept. Could we pick up just the part of that experience responsible for the gain and hand it to another learner?

Stop two copies as the target begins. One has had only the narrow search, the other the wider one. Exchange their arrays of stored rules. Let each keep its current rule, recent observations, prediction history and every other part of its state. Switch off the extra scan and let ordinary learning continue.

The narrow learner with the wider archive reproduced all but one of the wider learner's 15,360 target decisions. The wider learner with the narrow archive fell to 50.96 percent.

Keep only the rules with more than two inputs and the gain survives. In 190 of 192 cases that leaves a single rule. We can even leave the number and size of all the rules untouched and destroy the gain by shifting just the input addresses on the larger ones. The narrow learner's score falls to 50.44 percent.

A comparison of two courses of instruction had come down, in most cases, to a rule small enough to move by itself. We also knew one way to ruin the gift. Deliver the right rule to a learner whose inputs have different names.

## A reason to keep the losing comparison

In competitive games we could ask whether the learner had acquired something worth using against an opponent. Two branches of one training history assigned credit for proposed additions differently. One rewarded a reduction in squared prediction error. The other used simulated payoffs to reward a proposal when it changed a choice for the better. A player can improve its estimate of the likely score without moving a single piece differently.

The two branches played 6,144 matches in each of eleven games. A win earned one point, a draw half and a loss zero. The branch rewarded for better decisions took 50.57 percent of the available points. Set aside one game, *Lakes*, and its average across the other ten fell to 46.61 percent. In *Lakes* it scored 90.14.

In that game players harvest five renewable stocks. An attempt to harvest a depleted site can close it and incur penalties. The players trained on decisions made fewer requests at closed lakes and harvested more. Did they need the new computations they had invented to play this well?

Refit both players using only outputs available at the start of this phase. The score in *Lakes* was still 90.26 percent. The new outputs could be denied a direct vote in the final duel. Each player, though, had kept its own history. An earlier discovery could have changed the games it got to play and the weights it learned from them. We still do not know when the advantage first appeared.

We had spent a long time following a useful question from one lesson to the next. An adviser could also pass it to several learners at once. What could one communication do for a whole room of people who knew different things?

## Evidence and further reading

*What can a distinction do?*, §§11–11.1, 20 and 24–25.1. The 43.24-point baseline belongs to the follow-up in §11.1. The earlier experiment in §11 used a different learner. *When does search pay off?*, §§1–4, gives the timing, transplant and game comparisons. The learning replays reused 96 seeds and two families per seed. The experimenter supplied the task boundary. The matches measure one training lineage.

# A page of questions that aged well

Ada has one bit and wants Ben's. Ben has one bit and wants Ada's. A sender who sees both could send two private bits. Allowed to speak once to the room, the sender need only say whether the bits disagree. On a yes, each reader flips the bit in hand. On a no, each keeps it.

Imagine 502 switches and 202 lights. Each light has a reader who must report its state. We can wire each switch to at most one reader. A sender sees all the switches and broadcasts one message. How short can we make it, choosing the wiring and code to work on every setting?

*Local evidence and global computation* built two machines. Pick any two lights. A technician can rename the switches so that those lights respond identically on both machines for every setting. Pick a new pair and the technician may choose fresh names. Think of the three books of pairs. Each volume can be explained on its own. Can we give one explanation that works for them all?

With independent fair switches, both machines have 202 bits of joint output entropy. Both cost 102 private bits. A common broadcast costs one bit on the first and 101 on the second.

On the first machine a single parity, the XOR of a list of switches, lets many readers finish with local corrections. On the second, 101 switches have a peculiar property. Flip any nonempty subset of them and more lights change than switches. If the message stays the same, only readers whose own switches changed can react. There are too few of them.

Fix the remaining switches. The $2^{101}$ settings of those 101 must all have different messages. The freedom to rename switches between inspections has concealed a hundred bits.

## The last bit survives a thousand repetitions

In a different task each of 201 readers holds one bit and wants the parity of a specified list. Repeat the task $n$ times. Let each reader pool its own bits and use the whole broadcast. The shortest reliable message costs $117n+1$ bits. One job costs 118. A thousand cost 117,001.

What if the operator drops the last bit? At $117n$ bits at least one answer must be wrong on at least a quarter of uniformly random inputs, however large the batch.

In a sparser task each list had at most three entries and each bit appeared on at most three lists. An exact price was known. Would losing a bit still hurt as the batch grew?

Section 12.1 of *Composition and the entropy cone* set two questions beside this one. Could mixing just two batches reveal the complicated shape of a price surface? How much could prices tell us about the machine inside?

## Two answers and a smaller target

*What interactions reveal* gave two batches on 102 readers. Turn one dial, the proportion $t$ of the second batch, and follow the limiting price per batch. Close to zero the excess over its straight-line approximation shrinks faster than $t$ but more slowly than $t^{1+\epsilon}$ for every fixed $\epsilon>0$. A positive excess described by finitely many polynomial equalities and inequalities would have a leading power. This one fits in the gap between a linear term and *every* higher power. A later construction brought the number of readers down to 30.

The sparse question also had an answer. In the 9,111-reader example the exact price is $5467n+1$ bits. At $5467n$ the first bound guaranteed failure on at least one input in 32,768 under uniform sampling, for every positive batch length. A later stability argument raised that guarantee to one percent. How well can the best short code actually do?

Take two copies and give the sender 10,934 bits. Each reader holds a two-bit word. The whole problem reduces to three starting words, called roots. Each takes one of four values, $00,01,10,11$, giving $4^3=64$ triples.

The network computes signals from the three words, some recoverable by several routes. Choose one set of functions. Count a triple if every rule works for it. The largest fraction we can keep is exactly the best chance that every reader gets both answers right.

Rules built from XOR and constants keep 32 triples. The ceiling for arbitrary rules fell from 48 to 40. Can a nonlinear choice keep a thirty-third?

## When the instrument costs more than the answer

Return to the transplanted rule. Suppose we have a copy of the old responses, one distinct eight-bit pattern at each of 37 sites. Somebody might have shuffled the patterns. Can we certify that every one is still in place?

One probe asks for the parity of any selection of bits at one site. A costlier instrument can include products of pairs of bits in the same question. How many readings does it save?

*What rank misses about an audit* gives two tables with the same number of independent questions at every polynomial degree. Using just parity, one table costs 64 readings to certify and the other 65. Allow quadratic questions and both prices drop to 36. In these tables a quadratic question can single out the expected pattern at each site. Test 36 sites. If all pass, the last pattern has nowhere else to go. Leave two sites untested and they could have traded places.

Even a randomized auditor allowed an unbounded number of probes pays those prices in expectation on the worst input if errors are forbidden. The formal proof covers that freedom to stop at different times.

Under this model of a shuffle we could decide whether the old addresses were safe to use. If the audit fails, there is a new job to pay for. Where have the inputs gone?

## The value of leaving a question on the page

A single dial reveals the difficult price curve. The sparse example exacts a penalty at every batch length. One remaining problem fits on a sheet of paper. Which 33 triples could live together under one set of rules?

## Evidence and further reading

*Local evidence and global computation*, §§1–2.1. *The last bit of a shared computation*, §§16–17. *Composition and the entropy cone*, §12.1. *What interactions reveal*, §§4–6. *Small networks and the entropy cone* gives the 30-reader construction. *The success probability of a sparse broadcast*, p. 1, gives the one-percent bound. *A five-eighths bound for two repetitions*, §§1–2, gives the reduction and the rules for the triples. These are manuscript results. For the audit see *Learning Which Tests to Buy*, §10, *What rank misses about an audit*, §§1–2, and the Lean theorem **expected_prices** in **Fifty.Expected**.

# How far apart are two answers?

We have come back, by a long route, to the question of sharing a calculation. The price of an answer can depend on who is able to hear it. In the broadcast problems we were free to draw a line around a room and say that everyone inside would hear the same message.

Who put them in the same room?

It would make a tidy history to say that the work on communication led us to physics. The dates tell a more interesting story. A note of 18 December was already trying to recover a geometry from distinctions. The study of the third command in the workshop is dated the 21st. The paper on paying once for several readers came on the 25th. For a time, the word *distance* was doing different work in different parts of the investigation.

## The distance a learner travels

Imagine a lesson in which a teacher chooses one question uniformly from a list of six and gives the answer for a hidden object. A rival object disagrees on two questions. It has a chance of two in six of being ruled out today.

Call the fraction of disagreements $D$. After $k$ independent lessons the chance that this particular rival is still in contention is $(1-D)^k$. Add those chances over the rivals and we know how many we should expect to have left.

The entire table of distances would be a splendid thing to find in a learner's notebook. Could it tell us how soon a sufficiently clever learner could finish?

The note constructed two lists of eight objects with all the same distances. Give the learner the choice of the next question after every answer. With one list it could always finish in three questions. With the other, even the cleverest learner might need four.

<!-- turn -->

## Where the extra question went

Here are the two lists. You can play by choosing a row in secret and letting somebody else point to one column at a time.

<!-- figure lessons -->

The last three rows in each list have two marks apiece. Compare any two of those rows and exactly one mark is shared. Compare one of them with row E and both marks coincide with marks in E. With the first four rows they have no marks in common. This accounts for every distance that might have changed.

On the left, the first column divides the eight rows evenly. A no leaves four rows which the last two columns separate. A yes leaves four which the second and third columns separate.

On the right, try to find a first question that leaves just four possibilities either way. The first column has one mark. The next three have three apiece. The last two each have two. Whatever we ask, one answer will leave at least five rows. Two further yes-or-no questions can distinguish at most four.

Four suffice. Ask the second and third questions. Two noes leave the first four rows. Two yeses leave E and H. The mixed answers pick out F and G individually. We know how to finish in every case.

You can see what the distance table lost. On the left, three pairs of marks have one place common to all three. On the right each pair of rows meets in a different place. The learner would dearly like to ask about the common place. The table cannot tell it whether there is one.

<!-- turn -->

## Sending a difference across a room

There is a more immediate difficulty in using this distance to draw a map. Moving a red cup to the far end of a table might alter just one entry in a description. Painting it blue might do the same.

The early guide *From distinctions to spacetime* made a proposal. Change something here. Find out where that change can be made to matter next.

In the simplest model, a site holds a bit. Every site updates at once. We can prepare two copies which differ at just one site. If the next answer at a second site can differ between the copies, draw an arrow from the first to the second. Repeat over possible preparations. We have drawn a graph by doing experiments.

Follow a difference back one tick. Change the disagreeing inputs one at a time until the output changes. One of those inputs must have an arrow to this output. Repeat backwards. In $t$ ticks a difference can travel at most $t$ arrows.

The graph might connect every site to every other. And the circumstances needed for the first arrow to carry a signal might prevent the second from passing it on. We could guarantee passage along a shortest route by allowing an experimenter to reset the surroundings at every step. It would be easy then to mistake the experimenter's work for a property of space.

## Three clocks

Let the sites themselves relay messages. Assume fixed travel times, the ability to wait and clocks that run at the same rate. At each of three stations send a pulse to a neighbour and have it returned immediately. Every round trip takes six ticks. We can draw an equilateral triangle, with a distance of three units of travel time on every side.

Now send a pulse all the way around.

<!-- turn -->

On one network the fastest clockwise leg takes two ticks and the reverse leg four. On another, every leg takes three. On either network, going the long way round can never beat the direct route. Our measurements of six ticks were sound.

On the first network the pulse comes home in six ticks one way round and twelve the other. On the second it takes nine either way. We have found two worlds with identical rulers in which a traveller can tell the difference by carrying a single clock.

Could we have set the clocks wrongly? Move the zero at station B forward by an hour. A journey ending there gains an hour and a journey starting there loses one. On any closed journey the changes cancel. The six ticks of disagreement between the two directions around the first triangle are safe.

Even the converse is pleasant. Suppose two complete travel tables agree on all round trips and on all trips around triangles. On an edge, call the discrepancy between tables the extra time. The return edge must have the opposite extra time. Choose a home station and write beside each station the extra time to reach it from home. The triangle through home then tells us that the extra time on any edge is exactly the destination's number less the departure's. Those numbers are clock adjustments.

It was possible to tell quite precisely which part of a map we had invented by setting our clocks.

## A laboratory in the picture

All the while we had been sending messages between stations that knew how to keep time, distinguish a pulse from silence and preserve a result until another station could compare it. For the learner we had asked how such capacities could be acquired. We had allowed the laboratory to possess them from birth.

What, at a minimum, would we have to put in each laboratory to enable the comparison?

## Evidence and further reading

*What can a distinction force?*, 18 December, §§1–2, gives the lesson law and both tables. *Who needs to see which inputs?* is dated 25 December. *From distinctions to spacetime*, pp. 2–4, separates a distance on descriptions, a graph of influence and a travel time. The guide assumes the permitted edits, a time order and the relay conditions. The triangle example makes no assumption of a continuum or a gravitational field.

# What counts as one memory?

Two laboratories, too far apart to consult each other in time, each have a choice of two buttons, zero and one. Each presses one button and records a sign. The choices are independent of the source. Later the records can meet.

The experiment rewards agreement on three pairs of buttons and disagreement when both laboratories press one. For each pair, average the product of the signs. Add the first three averages and subtract the last. This is the CHSH score.

See how far we can get by writing the signs on the buttons in advance. Agreement on the first three pairs would make all four signs the same. The fourth pair would then agree too. Whatever we write, we disappoint the experiment at least once. A correct pair contributes one and a wrong pair costs one, so even a lottery over such lists scores at most two. Quantum mechanics allows $2\sqrt{2}$. Perfect play would score four.

What keeps a pair of physical memories from recording the perfect answers? In *When Observers Compare*, the observers could acquire a common reference, store records, interact and even undo their measurements. A constructed theory let them do all of this and score four. In either laboratory, examined alone, the sign was as fair as a coin toss.

The paper introduced a more demanding interruption. Partway through a reversible comparison, toss a hidden fair coin. On one outcome wait, on the other apply a fixed pulse. Require the average effect on every subsequent comparison to be exactly what would survive if only a calibrated sign had passed through the interruption. With compatible local implementations of this test the quantum bound returned.

One way to arrange the pulse required control of the joint preparation. Suppose the source arrived sealed. What could the two laboratories find out from their own ends?

In *One Local Probe* a single laboratory took on the extra work. It could repeat a reversible pulse, change the orientation of its apparatus and count rare clicks in a detector that usually stayed dark. Its partner simply chose a setting and wrote down the result. The paper specified how the click rates across these experiments must agree with one another and with the original table.

If the data admit that calibrated extension, the measurements have a representation by operators that commute across laboratories. In such a representation we can apply the two laboratories' operators in either order. A further condition on the number of independent patterns in the *entire limiting comparison* gives a representation on separate finite-dimensional quantum systems. Counting rows in the original table cannot settle that condition.

## Was that one click or two?

The click record itself now deserved a closer look. In one version of the experiment the quantum bound follows when repeated insertions of a move produce at most four independent patterns across all the permitted comparisons, with the required calibration and return toward darkness. Five patterns already leave room for a score of four.

Suppose we find five. How unusual is the device in front of us?

Take two ordinary quantum devices. At pulse angle $t$ each clicks with probability $\sin^2 t$. Run them independently and wire a lamp to light only when both click. The chance of seeing the lamp is

$$
\sin^4 t=\frac{3-4\cos(2t)+\cos(4t)}8.
$$

Near zero it rises like $t^4$. Count the constant term and both signs of the two frequencies. There are five modes. An ordinary coincidence has produced the signature we were ready to find remarkable. There is one lamp on the counter. How many memories did we connect to it?

*What a Memory Must Do* began with the operations we would ask of **one** memory. Let it carry two perfectly distinguishable messages, with the probabilities of answers averaging under mixing. An interval, a disk and a square can each do that much. Which of them can support a reversible reader?

Picture the square. A reading of left or right distinguishes its two upper corners. Their equal mixture lies midway along the top edge. Ask for a reader calibrated to that midpoint, as the model requires for every boundary point. It must put a definite pure mark on a blank pointer. An opposite input must give the other mark. The technician must choose the device before we bring in the unknown specimen.

Each upper corner on its own must produce the first mark. Otherwise their mixture could never yield that pure pointer. Under the rules for combining memories, we can read the pointer, put the known pointer back and run the reader in reverse. On that branch a reading of left or right will still distinguish the corners. On the other branch the mark itself identifies the opposite input.

We have just sent three perfectly distinguishable messages through a memory that was allowed two. Asking for a reader *halfway along the edge* has ruled out the square. There are still any number of curved shapes to consider.

## The place the proof could have gone in a circle

Ask the technician for a reader calibrated a little farther along the boundary. How much will the apparatus change? The technician has every right to return with a completely different design.

The proof needed to learn which directions a small motion of the apparatus could produce. It would have been convenient to turn a dial and follow the calibration smoothly along the boundary. Such a dial would already give us much of the freedom we were trying to explain.

Instead take one successful calibration. Run the reader, retain the branch with the chosen mark, replace the known pointer and undo the gate. At calibration this procedure acts as a filter. Whatever we put in, whenever it succeeds it returns one and the same state.

Hold the template fixed and vary the gate near that setting. There are two ways to follow the returned state. One seeks a state that the normalized filter leaves unchanged. Write the equation as the state minus its filtered value equals zero. At calibration its derivative with respect to the unknown state is the identity, so a smooth local solution exists.

The other way begins with a preparation in which every possible input can occur with some positive weight. Apply the filter twice and divide by the probability of success. The two constructions have the same first derivative at calibration. That was all the proof needed to learn about motion there.

To get from one calibration to a whole boundary requires the rules for combining memories and a limit on the variety of pointer designs. With at most countably many templates, the argument shows that an analytic quantity stationary along every reader motion can take at most countably many values on the boundary. In dimension two or more the boundary is connected. If the quantity took even two different values it would have to take every real value in between. It must therefore be constant.

Apply this reasoning to a suitable squared length. Every point on the boundary has the same length, putting the boundary on an ellipsoid. In new coordinates the body is a ball. A second application, now to the motions, shows how to approach any boundary point from any other.

## Which dimensions did the proof exclude?

A perfectly serviceable reader could swap a memory with a blank. The pointer would receive the whole message. What would be left behind on the first wire? The same blank every time.

Ask for just one reader that leaves different states behind for its two certain answers. Also require that the specified local operations can run on one member of a pair while the other stands by, under the model's closure rules.

The last page of *Why Three Directions?* asks for a Lean proof starting with those operational assumptions and the rules of registration. The proof would have to construct the interaction and its rotations without being given a candidate map or three preferred axes.

The current **Selection** module does this. The ball has one independent direction or three. In one dimension it is an interval, the state space of an ordinary bit whose value may be uncertain. Allow at least two independent directions of variation and the only possibility left is three. The ball and its sharp readings then have the representation of a single qubit.

These are directions in which a memory can change. To learn how memories can be arranged, or how many directions there are to walk in the room that holds them, we need further assumptions.

## Evidence and further reading

*When Observers Compare*, §§1–2 and 10–17, and *One Local Probe*, §§1–15 and 22B. *What a Memory Must Do*, §§2–12, gives the coincidence and registration arguments. Compare the outstanding steps on p. 11 of *Why Three Directions?* with **Registration.bit_or_three**, **Registration.dimension_three** and **Registration.qubit** in the shared Lean library. See also **Memory.Branch**, **BranchSelector**, **CriticalConstrained** and **Coverage**. Chapters 6–8 of the monograph give the assumptions for one memory and explain what changes for a pair.

# The detector that stayed dark

A technician flips a bit and shifts a phase by a quarter turn on one half of an entangled pair. Which operation came first?

In the experiment in Chapter 8 of the monograph, either reader alone sees exactly the same statistics in both cases. Give the readers one sign apiece from suitably chosen measurements on the *same trial*. When they bring those two random signs together, their product tells the order with certainty.

There is a journey hidden in that sentence. How soon can something done in one room make a difference to a reading in another?

It seemed natural to put a flag at the far end and wait for it to flip. In one construction, as the apparatus grows, the chance of seeing the flag up tends to zero. Meanwhile a listener can learn which way the signal was launched before its predicted arrival.

The listener keeps two wave amplitudes side by side. One supplies a reference. The other interacts with the flag. Though the flag is almost always empty, the interaction changes the phase of the second amplitude. The two launch directions produce different shifts. Tune the coupling for a chosen early time and the shifts can differ by half a turn. On recombining the paths the listener reads the choice with an error tending to zero.

The route becomes visible once we ask what sets the phase. The apparatus already contains an interaction comparing the moving record with a reference. The launches affect that comparison differently while both are still on the way. A speed limit based on watching the flag would have missed a means of communication built into the listener.

## Starting with blanks

How much of the listener was present before we started the clock?

In *The Observer Builds a Listener*, the elementary cells can start independently. The machine builds the histories it compares, and the phase effect survives. It begins with an indication of direction, synchronized clocks and the interaction that makes the comparison possible.

A separate calculation asks how soon a machine could put even one mark on a large stock of blanks. Give it a fixed finite controller and $N$ slots. Let $k$ slots serve as seeds and start all the others in the same pure blank state. Take a time-independent, nonnegative energy operator formed by averaging a bounded interaction of fixed order over choices of slots, with the overall factor of $N$ in the paper. Allow the initial mean energy to grow at most in proportion to $k$.

Hold the number of seeds fixed. On times much shorter than $\sqrt N$, the probability of finding a change *anywhere* among the original blanks tends to zero. We have to allow time for the instrument to become ready as well as time for it to run.

## Keeping two accounts

There is another way for a working connection to disappear from our measurements. We can add up the bills too soon.

Give a machine energy $+1$ when two signs agree and $-1$ when they disagree. Start with both signs positive. Ada flips her sign, then Ben flips his. Each repeats the move once in the same order. The signs return to the start, and so does the energy.

Ada's two moves each lowered the energy by two. Ben's each raised it by two. The total of zero has concealed a transfer of four units.

*What Two Observers Owe* kept separate accounts in a finite quantum machine with two controllable ports. Let the controls fire independently at random times, sampling the allowed operations uniformly at each port. Follow the mean square of the running balance in one account. Under the prescribed sampling rule, its long-run growth rate is positive exactly when the ports can signal to one another in a separate experiment. Some preparation and some reading must reveal the signal. Any particular choice can miss it.

The rate is measured in energy squared per unit time. Anyone wishing to know how much cooling power to install still has a measurement to make.

A further experiment kept the signs and times of the transfers. In the finite network model, suppose we have reconstructed the action at two times whose ratio is irrational. Run those matrices forward and backward on paper. Integer combinations of the two times come arbitrarily close to any time we please. Continuity fixes the motion in between.

The Lean argument is short because a great deal has already happened by the time it begins. Both matrices must be known in the same coordinates. Laboratories that calibrate their instruments separately may mean different things by the same entries. Even tiny errors in the entries can spoil the reconstruction.

We met the cost of alignment in another workshop. A machine had six output positions that could rotate between visits. When the rotation was redrawn at each workshop, a learner forced to use the old coordinates spent about 872 probes per fault across 256 paired training histories. A learner allowed to try the six rotations spent about 455. One given the rotation spent about 353. All found every fault eventually. The cost depended on who had to discover how the old names fitted the new machine.

## A speed limit with a faster packet

Suppose we can measure a wave's speed well enough to draw a map. Will the first message arrive when the map says it should?

In one model a wave can hop either one site or three. The paths interfere. A long wave near the crossing at zero momentum travels at close to $5/8$. Make a packet from waves near momentum $\pi/3$ instead and it can travel at nearly $7/8$. The same links in the same material permit a journey almost forty percent faster than the map predicts.

Could we vary the crossing speed and still keep every packet within it? At the crossing the frequency had to vanish and the velocity had to be stationary. With two hop lengths those two requirements spent the available phase adjustments. Allow hops of length five as well and one adjustment remained free.

The resulting construction bounded the speed across the entire band. Could a packet actually make the journey in the allotted time? As the mesh grew finer, with freedom to adapt the launch to the mesh, a freely moving packet could reach the receiving region by any deadline later than the predicted travel time. Chapter 10 gives the calculation.

A separate correction revealed another omission from a proposed map. Even a complete set of radial journeys left a transverse factor undetermined in an argument for flatness. The stronger argument needed assumptions about rays in all directions.

By then an observer could measure a great deal about the world through which a signal travelled. Travel times alone still left open the rate of a clock standing still. And all the equipment we had carried into the room might be heavy. What happened to the room when we brought it in?

## Evidence and further reading

*Where a History Can Go*, §§3–4, *The Price of a Front*, §§16–19B, *The Observer Builds a Listener*, §§1–17, and *What Two Observers Owe*, §§1–4 and 29–33. The workshop figures in *Memory after change*, pp. 7–8, cover target workshops two through eight under redrawn rotations. The velocity correction is in *The Geometry of Possible Interactions*, §§40–50. The radial correction is in *When different measurements see different geometries*, §4.

# A force the bill could not predict

It is possible to do an impressive amount of work on gravity while leaving open whether anything gravitates.

This time the experimenters *wanted* a detector to stay dark. They had three pulse settings to combine and two transverse shear readings to cancel. At a fixed frequency, put the three responses of each detector in a row. The cross product of the two rows gives a candidate combination. The difficulty begins once both detectors fall silent. Have we also silenced everything we hoped to hear?

To test for an extra mode of a given mass, consider its spectral shell, the set of frequencies and wave vectors allowed for that mass. The proof found a patch of each relevant shell on which a signal survived. With nonnegative charges, adequate support and explicit assumptions about what a zero charge means, complete silence could then exclude the extra channels under test. A single pulse duration could expose such a patch.

In a related experiment the four legs of a square together act as a frequency filter. For any given size of square, some frequencies go unheard. Any three positive sizes still have a common blind frequency. Four well-chosen sizes suffice to remove every common zero for the specified square.

How can a single duration be enough in one experiment when three sizes fall short in the other? To detect a mode, the first experiment needs somewhere to listen. To recover every frequency directly, the second can leave nowhere unheard.

A further question remained even if we could identify all the modes. What guarantees that the energy we measure in the apparatus acts as a gravitational source?

## A zero that had to stay in the answer

In *One Collision and the Field Equation*, strong assumptions about local response and scattering constrained the form a source could take. Zero coupling satisfied those constraints. We could learn something about the shape of a possible law and still have no force.

An argument about pressure in *What a Record Weighs* needed a correction for a related reason. Supporting matter can compensate an unequal pressure. If we infer equal axes by considering only the pressure of the subsystem, we have left the support out of the calculation at precisely the moment it bears the load.

Could the cost of keeping the records that reveal geometry contribute to the response of geometry itself?

Take three events. Draw an arrow for every possible directed transmission, even when a relay could do the job. Choose a primary pair. Charge one slot if neither can reach the other. Charge another each time a port needs a second incoming or a second outgoing receipt.

Sample the events independently and uniformly in a small causal interval in four spacetime dimensions. At first curvature order both charges depend on the laboratory's time direction. Give them equal exposure and weight. The directional terms cancel exactly. The scalar curvature terms almost cancel.

Such a small remainder could easily have been overlooked. So could the distance between measuring a curvature and causing one.

## How to split a promising result in two

A recorder pays for repairs over time. A conservative device can exert a force as it sits still. To connect the two, we need to know what an energy load does to the apparatus.

The new work built a conservative register with the desired static response. It also built two driven machines that agreed on the probability law of every unloaded history. We could watch either machine for as long as we liked, timing the jumps, keeping their labels, saving the entire record. No analysis of those observations could tell us which machine we had. The slopes of their responses at zero load could differ by a factor of four.

The register established that the response was possible. The pair of machines showed why our observations could never force it.

Now advance an array of clocks in either of two orders and undo the motion common to both. Hide the choice. The apparatus has lost count of how often the residual move was made. After many rounds two states that began one move apart can become indistinguishable.

Suppose the compensation can be repeated and the apparatus must retain a specified family of readings through this uncertainty. Under the retention condition in the paper, those readings have to agree around the loop. If they are rich enough to describe the fields in the apparatus's own coordinates, all that can remain of the difference is a common relabeling.

A later argument identified which uncertainty had to accumulate when noisy traces of the choices survived. A single bit recording the parity of the whole route can defeat a bound based on independent local marks.

Which of its movements can an observer afford to record? Which must it survive forgetting?

## Where the two approaches meet

In a specific canonical model the clock condition ties spatial curvature to the rate of change of geometry. The record channels contribute to the source. We assume smooth space, canonical fields, a common duration, restricted derivatives and enough independent local variations. Relaxing the derivative restriction alone admits other theories.

Suppose that, across a calibrated family, the price per receipt perturbs the conservative generator that advances the clocks, with no other price-dependent curvature term.

First fit the coefficient of spatial curvature in the static generator. Call it $-\alpha$. Use a time-independent geometry with unit lapse and zero shift, so the spatial and spacetime scalar curvatures agree. A momentary pause in the motion would leave the acceleration of the geometry unknown.

Then measure the inertia of a volume-preserving shear. In the coordinate of Chapter 13 its change should be four times the change in $\alpha$. This four reflects the choice of coordinate, quite independently of the fourfold response of the driven machines.

The stronger prediction concerns the *absolute* change. Fix the proper density of samples $\rho$ and the duration $\ell$ of the intervals independently. At zero price, the predicted slope of $\alpha$ with respect to the conservative price per receipt is $\rho\ell^2/11025$. The two measurements could have exactly the right ratio and both miss that slope. A change in the refrigerator's electricity bill would tell us neither number.

We still need a single machine that makes and pays for the records and performs the clock comparison. We must account for its hidden routing choices, work supply and compensation. Two independent calibrations could manufacture the agreement.

<!-- turn -->

## What to keep

Suppose the only workshop record we had saved was the successful order. We would know a way to make the item and ship it in five moves. We would have lost the fact that the learner that failed could already perform the last two moves. We would have lost our reason for intervening on the third.

The most useful records in this history often come in pairs. A learner with its own archive and the same learner carrying another's. A detector watched for a click and the same detector allowed to retain a phase. Two machines whose unloaded histories obey the same law, waiting for someone to put a weight on them.

A proof can tell us which conclusions survived an experiment. Side by side, the two records can tell us where to put a finger next.

## Evidence and further reading

*From a Dark Pulse to Gravity*, *What a Record Weighs*, p. 24, and *One Collision and the Field Equation*, pp. 1 and 19. See **Radiation.Silence** and **Flight.Minimum** in Lean for the different quantifiers. *The Cost of Measuring Geometry*, §§2–16, 17–27, 34 and 40–42, supplies the two arguments. Episode 14 explains a limit on finite clock advances. Chapters 11–13 of the monograph include the conditional routing calculation and its global parity exception. Those chapters are research arguments, separate from the checked Lean results.

# The word that changed the answer

Close a box of a hundred interacting qubits. Let the person sending a message know exactly how the box works and choose how to write the message. At the end cover one qubit. Tell the reader which one.

Can the sender leave a single classical bit that the reader can recover *perfectly* whenever asked during an open interval of time? For the generic connected networks of *What One Bit Forces*, even telling the reader the exact time cannot save that bit.

Change *perfectly* to *with very small error*.

In the very same box the sender can now store fifty label bits. Any one known qubit can be lost. The probability of a wrong label is below two parts in a trillion, at any chosen reading time.

In both experiments we ask to read just once. The fifty-bit construction may require a preparation and a joint measurement on the remaining ninety-nine qubits far beyond the resources of an observer inside the box. Still, it takes away a tempting argument for granting that observer unrestricted access. Even the tiny allowance for error here leaves room for much more than the single bit we wanted.

## Keep all the material and lose the schedule

Give the reader back every site. While the box runs, let one extra interaction turn on and off. The delay and duration vary over an open range, independently of the message. Nobody keeps the times. Can the reader recover even one bit without error?

One way is to let the extra contact change only the rate of the original evolution and add a common phase. The energy labels survive both changes. The surprise was how little choice the designer had.

Take any connected network of at least seven qubits with free one-site terms and pair terms along its edges. For generic coefficients, the only contacts made of one-site and pair terms, up to a scalar, that permit a perfect bit under the timing uncertainty of Chapter 14 are those changes of rate and common phase. The designer may inspect the whole network first and even put a pair term between two sites that had no direct link before.

The proof had to cover every way of choosing terms to make selected transitions vanish. A thousand random trials would scarcely touch the question. The argument uses exact rank calculations on the eleven seven-site trees and a proof that carries the result to larger connected networks. We can repeat the finite calculations independently of the extension argument.

The physical difficulty is easier to state. Who turns on the contact and then obligingly forgets when it happened?

In *The Cost of Returning Ready* a cursor moves through a fixed apparatus. Its position affects the contact, and at readout the cursor is inaccessible. For almost every design in the specified family, at every positive observation time and for every pair of generators of the chosen dimension, a perfect bit survives precisely when both generators preserve the same nontrivial division of the working space into two orthogonal parts. The network result then tells us which contacts can leave such a division intact.

The cursor supplies a physical source of uncertainty at the cost of a large additional system. Give a reader access to the cursor and we have a different experiment. Leave the contact idle and the bit survives too. As with the earlier attempt to infer a gravitational response, we must still explain why the experiment should apply and why the response should be nonzero.

## The day the clock came home

The order test from the previous episode needed a correction. In flat spacetime advance a line of clocks by a uniform amount, then tilt their time slice. Repeat in reverse order. When we compare at the same positions, a difference can remain that is cubic in the step size. A calculation through second order will miss it. Requiring the clocks to agree exactly after every finite step would have ruled out a flat world.

Another experiment uses a rotor to take the system out and back. At the end of each turn the observed fields are exactly where they began. Look at the oscillator that helped them make the journey. With the prescribed phase locking it can receive the same impulse on every turn. Starting at rest, it stores four times as much energy after twice as many turns.

The clock has come home, and one part of it is still paying for the trip. A test of the returning fields alone would miss the discrepancy. To see it in the oscillator we have to arrange for that oscillator to feel the right load.

## What did the survivor actually compare?

Split a packet between two routes and recombine the two amplitudes. Send their sum back to the entrance and let the difference escape. Keep the escaped parts out of the experiment. If nothing escapes on the first lap, the routes agreed on the packet we sent in. On the second lap the apparatus tests the packet that came back.

Here is a way to see how much that matters. Give the packet three positions to visit in a cycle. Let the two routes agree on the moves from the first and second positions. On the move from the third, let one route reverse the sign. Starting at the first position we see two perfect returns. On the third lap the entire packet escapes.

Each return can put a new question to the apparatus. The Lean proof tells us just how many answers the silence certifies. The routes agree on the span of the states that have reached the entrance. To certify the whole space we must visit enough independent directions to span it. A thousand passages along one unchanged ray can miss the very next direction.

In a more general model one carrier emits a message and a second can accept it or lose it. If the emission mixes to a unique full-rank state and the carriers have equal dimension, a joint mode that persists up to a phase forces the receiver to implement the stationary reverse of the emitter, up to a change of frame and a common phase.

An earlier version of that calculation passed a familiar normalization test. Then someone ran a two-level example all the way through. From one normalized input the receiver appeared to return with probability **two**. Both sets of matrices satisfied their normalization equations. The update had used the adjoint on the wrong side for that convention. Writing down the projection onto the accepted part exposed the mistake. Chapter 15 keeps the failed example beside the repair.

At the workshop we could have inspected every command in isolation and found that each had worked. Here we could have checked each set of matrices and found it in order. What we needed in both places was a single input we could follow from the moment it arrived to the moment something was supposed to come out.

<!-- turn -->

## The ring that passed while standing still

In the workshop, sixty accepted commands had seemed an excellent sign until someone looked in the dispatch tray. Much later, a calculation on a ring of sixteen cells gave us a number that deserved the same second look.

The ring carried a bit. Its contacts could move. A second bit served as a witness, changing as the first bit changed and returning with it. At four appointed times we could ask whether the witness had the right value. The calculated probability of four correct answers was 98.50 percent.

Hold every movable contact fixed. Try again.

The probability was still 97.80 percent.

We could read the clock almost as well with every path held still. Had we seen just the four answers we would have learnt very little about the motion of the paths beneath them.

We could ask more. Had every movable claim found a recipient different from the one it started with by the fourth reading? In the moving apparatus the probability of that event together with four correct readings was 91.82 percent. Ask for the change of recipients and a honeycomb neighbourhood two steps deep around the excitation at *each* of the last three readings. With the same demand on the bit, the joint probability was 21.84 percent.

Those numbers belong to separate experiments. Checking a quantum system along the way can change what happens later. In the final experiment we asked only whether the conditions held, leaving undisclosed the position at which they held.

## The cost of asking again

Take $N=n^4$ cells for even $n$. Spread one excitation coherently over the black sites, linked to the records as specified in the paper. The bit changes and returns $n$ times. At every inspection from halfway on, ask for complete reassignment since launch and a honeycomb around the excitation. Its radius may grow, provided it grows more slowly than $n$. The probability of passing every test tends to one.

We supplied the cyclic order and set the inspection dates. We also slowed the work. Double $n$ and the wait between returns grows thirty-twofold at the same vacancy rate. Could we keep both rates fixed?

Keep one excitation. Start with the same order and a known witness bit, the parity of the odd records. Read only that bit at every fastest half-cycle. At the last reading, does every mobile claim have a different recipient from the one it had at launch?

<!-- turn -->

## How sure do we want to be?

Ask for ninety-nine chances in a hundred of passing the *whole* test. First allow enough time for turnover, in units of $N/\kappa$, where $\kappa$ is the vacancy rate. Then choose a small positive work rate $h$. Keep both rates fixed. On large even rings we can meet our target with a number of checks proportional to $N$, spaced $\pi/(6h)$ apart.

We could have asked for any confidence short of certainty. But once we fix a positive ratio $h/\kappa$, even the best choice of the last reading leaves a risk that survives as the ring grows.

Where does the risk begin? Shape the excitation into a sine wave on the middle half of the ring. The free vacancy front travels a quarter-ring to reach it, at speed $2\kappa$. For the parity checks alone, the chance of any failure by time $T$ tends to zero for $\kappa T/N\le 1/8$, including equality. At any larger fixed ratio it stays bounded away from zero.

Leave the reassuring answer where it is. Take away the thing we thought it proved. That was how a workshop with an empty dispatch tray and a ring with its contacts held still came to belong in the same investigation.

## The fourth book

Imagine finding a fourth volume beside the three books of pairs we left on the table. It says that all three answers were taken from the same object, and it gives them together. At the beginning that seemed a modest thing to ask of an archivist.

Now we know what to ask of the archivist's world. How did the three answers reach one place? What held the first until the last arrived? How could somebody who came later tell that they belonged together?

We began by wondering whether we could start with questions and let the objects emerge. One of the objects we had left to explain was the person keeping the books.

## Evidence and further reading

*What One Bit Forces*, §§2–10 and 13–23. *The Cost of Returning Ready*, §§32N–T. *What the Clock Gives Back*, §§34–35 and 38–41. See Chapters 14–15 and **Observer.ReturnLoss**, **Observer.DarkPort** and **Observer.Receiver** for the loss bounds and the corrected receiver. The network programs check finite cases. The induction and interpretation need separate review.

*Geometry, Phase, and Operational Time from Local Reversible Service*, Theorem 5 and §7, gives the sixteen-cell replay and the growing chart at $h/\kappa=n^{-5}$. *The Price of a Perfect Return*, Theorem 1 and §§6–10, is a written argument under review. The ceiling covers the uniform and sine waves launched at table zero. A separate final test can require a chart of any fixed radius.
