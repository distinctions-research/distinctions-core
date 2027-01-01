# Distinctions

**Distinctions** studies how memory survives turnover and how geometry can emerge as local contacts change. The collection includes Lean proofs answering three questions from the literature on [quantum walks](QuantumWalk/README.md), [planar frames](distinctions-research/Planar/Lean/Conjecture.lean#L26) and [greedy codes](Literature/Lexicode.lean#L1243).

[Read the new paper](Paper/main.pdf) · [Read the theory](distinctions-research/THEORY.md) · [Explore eleven results](distinctions-research/README.md) · [Check the proofs](VERIFICATION.md)

## Can a quantum shuffle ever look random?

Shuffle 1,000 cards. Follow each card to its destination, then follow the card that started there. **Does any cycle visit more than 190 cards?** A uniform shuffle says yes with probability at least **99.9824905%**. For a continuous-time quantum walk from the ordered deck with real weights depending only on the cycle type of the relative permutation, the probability is **at most $10^{-20}$**. The same test works at every time.

[Gerhardt and Watrous asked in 2003](https://arxiv.org/pdf/quant-ph/0305182#page=13) whether the limiting time average stays a constant distance from uniform. **Lean verifies that the distance tends to one, its maximum.** Even the best measurement time has the same limit. The proof starts with the Hamiltonian, constructs the stabilizer characters, and counts permutations. The paper and its interpretation await independent review.

[Read the four-page proof](QuantumWalk/Quantum_Shuffle.pdf) · [Inspect the theorems](QuantumWalk/QuantumShuffle.lean) · [Reproduce the verification](QuantumWalk/README.md) · [Compare nine results on one page](Literature/Relation_to_Existing_Literature.pdf) · [Explore the cross-field evidence](Literature/Open_Problem_Audit.md)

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

The work rate relative to vacancy motion falls as $N^{-5/4}$. The [finite identities](Renewal/Headline.lean) have Lean proofs. The dynamics and asymptotic estimates are [written arguments](Paper/README.md).

**What if the rates stay fixed?** Choose an error budget first. With suitable fixed couplings, a single job can pass linearly many checks and change every partner within that budget. Once the rates are fixed, increasing the ring size alone cannot drive the joint error to zero for the uniform or central sine launch with a check at every extremum. [Read the proposed proof and the exact threshold](Formation/Fixed/README.md). This extension awaits independent review.

**A check on what the numbers mean.** With 16 cells, the chance of passing four parity checks is 98.50%. Require turnover relative to launch and a radius-two honeycomb patch at each of the last three checks, and the joint probability falls to 21.84%. Even a frozen matching can pass the parity checks with 97.80% probability. [Reproduce all three tests](Paper/notes.md).

### Can a honeycomb form while the ring is in use?

With probability tending to one, [a disordered, half-filled ring](Formation/README.md) starting at $k=0$ develops a growing honeycomb patch around a typical site while each scheduled test finds at least $N/100$ disjoint pairs of neighboring comparisons that change and return. At the same filling and rates, a [different preparation](Formation/barrier.md#L59) with mean initial energy above $1.839\,hN$ makes [even one radius-two patch anywhere on the ring](Formation/Selection/README.md) exponentially unlikely at any chosen observation time.

### One missing witness can halve the best recovery

In [The Last Witness Bit](Witness/README.md), an independent witness must distinguish no flip from a flip at any one site without side information. At the minimum cost of one bit of entropy deficit, every proper subset of the witness is maximally mixed. When flip and no flip are equally likely, losing one site cuts the best Bell-state overlap from 1 to 1/2. The reader still has the working qubit. The [Lean proof of the marginal calculation](Literature/Witness.lean#L436) uses exact rational matrices. The entropy and operational arguments are in the paper.

The moves can run in either direction. A record of change alone cannot select a thermodynamic arrow of time.

### A conjecture about lines in the plane

For an odd number of unit vectors in the plane, when does it pay to repeat two perpendicular directions? [Conjecture 3.3 of Ben-Av and coauthors](Sources.md) asks how the transition exponent changes with the number of vectors. The [Lean argument](distinctions-research/Planar/Lean/Conjecture.lean#L26) addresses both strict increase and convergence to two. [The leading correction](distinctions-research/Planar/Lean/Rate.lean#L16) is $1/(N\ln 2)$. Planar has its own build.

### When does the greedy algorithm find the right code?

List all sets of $k-1$ cards from $2k$ in lexicographic order. Keep a set unless one swap turns it into an earlier set you kept. At $k=8$, 715 of 11,440 sets survive, and any two survivors share a card. For every power of two $k>1$, the count is exactly half the $k$th Catalan number and the intersection property persists. [Lean proves both claims](Literature/Lexicode.lean#L1243) from [Jørgensen’s Conjecture 4.15](https://arxiv.org/pdf/2502.15019#page=10). [Chan’s earlier partition](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7674638) already gives the associated clique count.

## Explore the collection

[How the Question Changed](distinctions-research/Books/How_the_Question_Changed.pdf) follows the investigation from its first question. Could we start with distinctions and recover the objects they distinguish? The [reading guide](distinctions-research/Books/README.md) traces the path through computation, Triad and the physical conditions for a shared record. [What a World Must Remember](distinctions-research/Books/What_a_World_Must_Remember.pdf) develops the mathematics.

- [Editable history](distinctions-research/Books/How_the_Question_Changed.md) · [Editable monograph](distinctions-research/Books/What_a_World_Must_Remember.md)
- [70 searchable texts](Papers/README.md) · [Formation experiments](Formation/README.md) · [Collision experiments](Collision/README.md) · [Renewal proofs](Renewal/README.md) · [Offline labs](Distinctions_Labs.html)
- [Verification](VERIFICATION.md) · [Literature and page guide](Sources.md) · [Search](AGENTS.md) · [Proof index](proofs.tsv) · [Citation](CITATION.cff) · [License](LICENSE)

Open the HTML files locally after downloading the full tree. Run `python3 -B verify.py` at the root for the standard-library checks. The [verification guide](VERIFICATION.md) lists the separate Lean builds and the replays included here.

Matthew Houston directed the project. Astra6.3 led the mathematical development. Gemini Neon contributed review and project management. Codex and supporting agents worked on formalization, testing and this edition. [Sources and credits](ATTRIBUTION.md)
