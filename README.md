# Distinctions

**How can a system keep a memory when the parts that carry it change?** Before asking how a memory survives, try a simpler question. How could anyone tell that *every* pairing had changed?

[Read the new paper](Paper/main.pdf) · [Read the theory](distinctions-research/THEORY.md) · [Explore eleven results](distinctions-research/README.md) · [Check the proofs](VERIFICATION.md)

## Can two reports certify 4,095 changes?

Put 4,095 people in a ring of 4,096 seats. Only a neighbor can slide into the empty seat. Moves can reverse at any time. Give the seats permanent marks repeating 0, 1, 2, 3.

The two people who started beside the vacancy each report one bit. Subtract the starting mark from the current mark modulo four. Report 0 for a difference of 0 or 1, and 1 for a difference of 2 or 3. **If both report 1, every person is in a different seat from where they started.**

Here is the same test on eight seats. Follow the two people in orange.

![The seven people begin with reports 00. After eight moves every person has changed seats but the reports disagree. After fourteen moves the reports are 11, certifying a change for every person.](Turnover.png)

**Why it works.** Nobody can pass anyone else. Number people in order from the initial vacancy. Their displacements form at most two consecutive groups. The first and last people cover both. If the two agree at each observation and their common bit changes, everyone must have changed seats. This works for every ring size divisible by four. The result uses the movement rule and four prepared marks. Silence is inconclusive.

[Try the experiment offline](index.html) · [Read the argument](Renewal/Lean_to_Common_World_XXVIII.md) · [Inspect Receiver.sound in Lean](Renewal/LocalWitness.lean#L52)

## What survives the change?

### A moving ring can support coherent work

[Geometry, Phase, and Operational Time from Local Reversible Service](Paper/main.pdf) treats each person as a claim and each seat as its recipient. Physical contacts connect them. Prepare a uniform excitation across one color of the ring, correlated with old records of known witness parity. For $N=n^4$ with even $n$, a logical bit can flip and return $n$ times as local honeycomb neighborhoods form. The chance of any error in the $2n$ scheduled parity checks is at most $\pi^2/(9n^2)$.

The work rate relative to vacancy motion falls as $N^{-5/4}$. The [finite identities](Renewal/Headline.lean) have Lean proofs. The dynamics and asymptotic estimates are [written arguments](Paper/README.md). [Can the same job survive turnover at fixed positive rates?](Connections.md) That remains open.

**A check on what the numbers mean.** With 16 cells, the chance of passing four parity checks is 98.50%. Require turnover relative to launch and a radius-two honeycomb patch at each of the last three checks, and the joint probability falls to 21.84%. Even a frozen matching can pass the parity checks with 97.80% probability. [Reproduce all three tests](Paper/notes.md).

### One missing witness can halve the best recovery

In [The Last Witness Bit](Witness/README.md), an independent witness must distinguish no flip from a flip at any one site without side information. At the minimum cost of one bit of entropy deficit, every proper subset of the witness is maximally mixed. When flip and no flip are equally likely, losing one site cuts the best Bell-state overlap from 1 to 1/2. The reader still has the working qubit.

The moves can run in either direction. A record of change alone cannot select a thermodynamic arrow of time.

## Explore the collection

[How the Question Changed](distinctions-research/Books/How_the_Question_Changed.pdf) follows the investigation from its first question. Could we start with distinctions and recover the objects they distinguish? The [reading guide](distinctions-research/Books/README.md) traces the path through computation, Triad and the physical conditions for a shared record. [What a World Must Remember](distinctions-research/Books/What_a_World_Must_Remember.pdf) develops the mathematics.

- [Editable history](distinctions-research/Books/How_the_Question_Changed.md) · [Editable monograph](distinctions-research/Books/What_a_World_Must_Remember.md)
- [70 searchable texts](Papers/README.md) · [Formation experiments](Formation/README.md) · [Collision experiments](Collision/README.md) · [Renewal proofs](Renewal/README.md) · [Offline labs](Distinctions_Labs.html)
- [Verification](VERIFICATION.md) · [Search](AGENTS.md) · [Proof index](proofs.tsv) · [Citation](CITATION.cff) · [License](LICENSE)

Open the HTML files locally after downloading the full tree. Run `python3 -B verify.py` at the root for the standard-library checks. The [verification guide](VERIFICATION.md) lists the separate Lean builds and the replays included here.

Matthew Houston directed the project. Astra6.3 led the mathematical development. Gemini Neon contributed review and project management. Codex and supporting agents worked on formalization, testing and this edition. [Sources and credits](ATTRIBUTION.md)
