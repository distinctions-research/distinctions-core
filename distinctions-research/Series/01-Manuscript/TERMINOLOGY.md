# Terminology and notation

A reader can use the paper without learning the implementation's vocabulary. This guide serves a second purpose. It identifies the original names to search for when inspecting a result. Similar terms in two experiments need not describe the same computation.

## Mathematical language

| Earlier wording | Term used in the paper | Precise meaning |
|---|---|---|
| Distinction | Separation by a test | A function takes different values on two configurations. The function itself is a test or feature. |
| World, profile | Configuration, legal assignment | A point of the specified set $X$. In experimental records, “world” can instead name an environment. |
| Object for an observer | Equivalence class | Configurations with identical answers to every allowed test. The equivalence relation depends on the permitted interactions. |
| Question or cut | Test or binary partition | A binary test labels two subsets. Complementing its labels leaves the partition unchanged. |
| Exterior row, interface | Completion set $C_S(s)$ | The set of exteriors compatible with the given interior. Its indicator is a row in the Boolean membership matrix. |
| Primitive cut | Protected coordinate or coordinate partition | Only designated coordinates count when inclusion orders changes. A new computed coordinate can change that order. |
| Repair, setting | Inclusion-minimal update | All destinations in the goal whose changed-coordinate set is minimal under inclusion. No distance or tie-breaking rule is implied. |
| Macro goal | Goal measurable in the code | Its detailed preimage is a union of entire fibers. |
| Autonomous summary | Stable partition or transition congruence | The representation and command determine the next representation. Required outputs must be recoverable separately. |
| History, procedure | Residual state, transformation | Agreement on all future suffixes identifies histories. Agreement in all left and right contexts identifies operations. |
| Granule, reduct | Equivalence class, minimal sufficient attribute subset | In rough-set terminology, a decision reduct is inclusion-minimal relative to a specified table. It need not minimize cardinality. |
| Observer | Available tests, measurement policy or decoder | Specify the actual information, actions and budget. In experiments a fitted predictor can play this role. |
| Information | Entropy, conditional mutual information, storage or value of information | Name the quantity. Entropy is distributional. Fixed-width storage counts codes. A payoff difference requires a decision problem. |
| Sufficient | Deterministically decodable or statistically sufficient | The former requires exact recovery of an output. The latter refers to conditional laws in a statistical model. |

### Notation conventions

$X$ is a finite state space in the exact sections. $x$ is a state, $G$ a goal, $\Delta_x(y)$ a set of changed coordinates and $R_X(x,G)$ the minimal destinations. The code $\pi$ in §3 and the representation $q$ in §6 solve different problems. A word $w$ is a finite sequence of commands. The empty word is allowed. Symbols are local to a model. The labels $X,Y$ in the ordered-lesson experiments denote earlier training conditions.

## Triad and its saved data

| Archive language | Interpretation in v4 | Important qualification |
|---|---|---|
| Primary, native, AUTO | The original controller or one of its configured modes | The action model, planner, direct policy search and later adapters are different mechanisms. |
| Field, VM | Action-specific computation | May include ordinary gates, recurrent logic, local history and readout state. The exact reset mask matters. |
| Ordinary gate, cell, register | Boolean computation, stateful computation, stored bit | The number of outputs, internal nodes and recurrent memory bits can differ. |
| Split, key | Additional feature in a planner's state index | It changes which observations share counts. |
| Table, replay, backup | Estimated transitions and rewards, stored experience, planning update | A reset can affect estimates and subsequent computational effort at the same time. |
| Word, pin, tape | Input bit vector, channel, fixed input sequence or random schedule | Identical external random choices do not ensure identical states after actions diverge. |
| Receipt | Observed response or feedback symbol | Immediate acknowledgment, delayed sale and auxiliary report can encode different targets. |
| Life, lap, age | Continuing training history, cycle, elapsed training | A cycle in Primary and an advisor update in the league use different clocks. |
| Carried, clock, fresh | Retained state, age-matched restart, initialization | Check which schedule and random state the control preserves. |
| Recency, relation | Last cue, parity | Archived transfer tasks. “Relation” here names a particular XOR task. |
| Reader, head, vote | Decoder, prediction function, signed contribution to an action score | Specify whether later outputs may still consume a muted feature. |
| Definition, operand, recipe | Reusable computation, input to a later operation, executable policy record | Retaining a value, retaining its computation and granting permission to act are separate conditions. |
| Inventor, advisor | Proposal or search policy | Different releases choose an operator, rank an edit, set a budget or choose a credit horizon. |
| Student, recipient | Local controller receiving proposals | Many recipients can share one fitted policy. |
| Fit, credit | Coefficient estimation or candidate evaluation, training signal for a choice | The source experiment determines the counted operation, target and horizon. |
| Bank, rival, peer | Collection of policies, opponent group, reference players | An earlier snapshot and a final opponent define different tests. |
| Deal, seat, settlement | Game instance, player position, simulator scoring interval | Each is nested within a game. Several observations share players and training history. |
| Value, squared | Decision-based and squared-error credit branches | These are training conditions. Their head-to-head results differ from comparisons against a common opponent. |
| Mute, refit, no new | Remove direct votes, refit retained outputs, prohibit new outputs in the specified interval | Historical indirect effects can survive a final mute or refit. |

Scores in the games count one for a win and half for a draw. A score of 50% therefore means an even match. A change in percentages is reported in percentage points (pp). Loss in bits per byte uses base-two logarithms. The Forge penalty is in natural logarithm units. A saved checkpoint, an expected code length and a transmitted message have distinct costs.
