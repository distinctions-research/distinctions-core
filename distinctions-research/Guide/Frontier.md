# Can one encounter prepare the next?

A traveler falls behind unless a partner arrives with a usable memory. The partner has a job of its own. A repair that merely hands the problem to that partner can look perfect if we stop watching after the first delivery.

**Open.** Can the same bounded local interaction supply replacements as fast as a positive density of overlapping requests consumes them? The experiment should work without assigning permanent client and station roles, selecting a stroke from outside, or handing out fresh prepared pairs. A lower bound that forces a growing shortfall under precisely those conditions would settle the negative direction for that model.

[Watch the first failed route](../Reader/sweep.html#trace) · [Read the proof](Renewal.md) · [Machine-readable status](../maps/renewal.tsv)

## How far can a mixture of strangers get?

[One reversible exchange](Recruitment.md) gets through startup, turnover and paid service when any two compatible peers will do. The bound covers a finite window and a specific uniform mixer. Two shortages survive the calculation. A closed stock of charge cannot maintain service. A compatible stranger also cannot answer [which earlier partner](Places.md) held a particular sign.

A stronger experiment would have a failed route change the chance of meeting a specific partner again. Charge both the successful and the wasted searches to the same population. The [second-trip calculation](Reunion.md) gives one explicit tariff that cannot pay for the wait.

## Can the work supply the experiment?

The [four-question proof](FourQuestions.md) prepares equally weighted orientation sectors. The [exchange test](Resident.md) varies an intervening job and prepares independent residents. A working population may reach only a small fraction of those inputs. Derive the actual preparations from the same encounters, then check whether any two histories with identical reports can lead to different service. [See the proposed experiment](Synthesis.md#the-experiment-i-would-run-next).

## Three tests for the next encounter

The [six-visit construction](SecondEncounter.md) gives every label a break from readiness. It starts with control over permutations inside spin sectors. Can adjacent physical gates implement them within the available time?

In [two traffic rules](Partners.md) a job meets a new opposing job within five contacts. Only one rule compels a trade at a first meeting. In the [loan construction](Lending.md) two crossings can lend at once. What supplies those pairings when the traffic itself has to organize them?

The [angular experiment](AngularRecord.md) checks whether the same correlations arrive. Replacing a record while preserving both local distributions can spoil the next trade. A proposal should specify which joint tests a replacement must pass.

The [source balance](Orientation.md) also asks what enters with each new record. The finite permutation proof allows correlations. To select an incident end, derive a floor on the outgoing information and exhibit a physical preparation below that floor.

## What a proposed answer has to explain

1. **Who meets whom?** State the local rule, the allowed inputs and how they transform under translation. Include the clock, handedness, boundary conditions, labels and any correlations in the incoming stock. Explain how the rule locates a candidate and how two nearby requests share the material.
2. **Which work continues?** Follow individual histories. In the five-contact experiment a job needs fresh shells and fresh cores. Each shell and each core also needs fresh jobs. A repeated encounter can pass a color test and fail all the novelty tests that depend on its past.
3. **Where does the displaced state go?** Count the states that leave, the ones held between contacts and the space left for independent messages. Check conservation during a write as well as at departure. A quantum claim has to survive entanglement with an untouched reference.
4. **How often can this happen?** Use the same population, cuts and units for incoming disturbances and completed renewals. Check the worst permitted spacing when there is a deadline. Extend the argument to arbitrarily many cycles or state the finite horizon.

For a constructive result, give the transition and prove that its hypotheses hold again at the next required contact. For an impossibility result, quantify over the admissible alternatives. A failure at one choice of gates rules out only that choice.

## Results that narrow the search

| Question | Checked result | What the next argument would have to change |
|---|---|---|
| Can one encounter supply its own echo? | [Two turns](Home.md) return matching records to new readers. A mismatch circulates indefinitely. | Change the routing in response to damage and account for where the mismatch goes. |
| Can a report be used twice? | [A reversible pair of records](MakingRoom.md) supplies a fresh comparison under three conditional tests. | Prove that the resulting long-range correlations are compatible with the service. |
| Does an encounter always use a blank? | [A return at the last required read](Echoes.md) can avoid exports. | Derive the [reachable view](ReturningRecords.md) and the arrival time together. |
| Can a moving display meet both shell deadlines? | [Yes, a station every 69 sites](Renewal.md#how-the-clock-works). | Explain the lower pattern and the initial equality of the two packets. |
| Can any compatible schedule save the job in that layout? | [No, if extra upper routing fixes the flanks](Renewal.md#why-every-cycle-fails-the-stronger-test). | Reach a flanking job, change the lower motion or choose a different layout. |
| Is there space to store a bit in an occupied pair? | [The order of access matters](Access.md). An unknown exchange further limits the space. | Prove that nearby borrowers can use their allotted directions simultaneously. |
| Can a response succeed while its old work degrades? | [The writer and the hidden port](Access.md#three-ways-to-inspect-the-old-work) give two separate fidelity tests. | Compare the returned state to the right reference, including a run with the same missing contact. |
| Can an observer tell how much independent information the group sees? | [A path through the grid](#one-traveler-cannot-count-the-innovations) can look fair under every mixture of parity patterns. | Test joint records and the information available before a decision. |

### Counting temporary space

Take every old input $x$ in a finite set $X$. Suppose it might carry any combination of $r(x)$ **independent** pending bits. Give the output all the old slots and $H$ helper settings. [The exact dimension test](../distinctions-lean/Distinctions/Observer/RenewalCut.lean) is

$$
\sum_{x\in X}2^{r(x)}\le H |X|.
$$

With $H=1$ and every old slot occupied, even one extra alternative for one input breaks the inequality. The moving packet example starts in a much smaller subset. A bit that can be recovered from a surviving partner also changes the count. [The density bound](../distinctions-lean/Distinctions/Observer/RenewalCutSites.lean) applies when the independence assumption really holds.

### One traveler cannot count the innovations

Put one bit at each of nine crossings in a square. Fix the parity of each small square, the XOR of its four corners. The top row and left column have five free bits. The remaining four bits are forced, one corner at a time.

Take any fixed path from the upper left to the lower right, stepping right or down. It sees five bits. With the five boundary bits uniformly random, **all 32 possible readings occur exactly once**, for any prescribed parities. That includes the case in which the fourth corner of every square is predictable from the other three.

On a square of side $n+1$, the [boundary count](../distinctions-lean/Distinctions/Observer/RenewalParity.lean) is $2^{2n+1}$. [The path proof](../distinctions-lean/Distinctions/Observer/RenewalParityPath.lean) gives a bijection for each fixed parity array and counts completions for any subset of visits. A mixture preserves the fair readings if the boundary remains uniform conditional on the array. The result concerns fixed monotone routes. A reader who chooses the next observation from extra information needs a separate argument.

## How to check a future claim

Run these commands from the checkout root.

~~~sh
python3 -B tools/check_renewal.py --json
python3 -B tools/check_renewal.py --require-closure
~~~

The second command deliberately returns status 2 while the central question is open. A normal [verification run](Verification.md) can pass with open mathematics. The checker looks up each public theorem and follows the specified dependencies in the compiled proof graph. It cannot judge whether a theorem states the intended physical claim.

Before changing that status, compare the proposed statement against the four questions above. Write down the weakest hypotheses actually used. Link the precise theorem and any required dependencies in the ledger, rerun the [kernel replay](Formalization.md), then check that the guide and the [open problems](../maps/PROBLEMS.md) describe the same scope. Keep the counterexamples available for the next reader.

The writer’s continuous action, anonymous returns over a finite window and the information available to an intervention remain separate proof obligations. A resolution of the renewal problem would still leave the origin of the initial correlations and the dimension of physical space to be explained.
