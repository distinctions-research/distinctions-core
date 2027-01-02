# How many observations make a comparison certain?

A reader sees six distinct marks. The writer used three roles, two spellings per role. The only rule each observed triple must satisfy is that exactly two of its marks have the same role. Can the reader recover the entire comparison without knowing the roles or even their number?

**For one particular sample, nine aligned triples suffice.** The general rank test needs at least twenty. These counts concern a certificate present in the data. Waiting for one in a random stream is a different problem.

## Read the certificate

Take three marks $a,b,c$. The triples $aab$, $aac$ and $bbc$ force them to have three different roles. For a fourth mark $x$, observing $xab$ means that $x$ matches either $a$ or $b$. Observing $xac$ leaves only $a$. Two tests in the same way place each remaining mark.

If the length three is known but the phase is hidden, the additional six marks $abb\,bba$ exclude both other phases. Each would have to treat $bbb$ as a complete encounter. [Traffic.phase](Spacetime/Traffic.lean) verifies the local obstruction. [traffic_check.py](traffic_check.py) checks the whole example against all 203 partitions of six marks at all three phases. It also checks 1,028 possible true partitions on three through seven marks with at least three roles, each against every rival on that alphabet.

For $n$ marks and $q\ge 3$ occupied roles, let $m$ be the minimum number of distinct valid triples in a sample determining the comparison among **all** assignments. Rival assignments may use fewer or more roles. The rule is noiseless and the triples are aligned. [Traffic.lower and Traffic.upper](Spacetime/Traffic.lean) give

$$
\binom q2 \le m \le \binom q2+2(n-q).
$$

Each observed triple uses exactly one pair of roles. If a pair never occurs, merging those roles keeps every observed triple valid. This proves the lower bound. For the upper bound, choose representatives, certify each representative pair and give each remaining mark two tests. The proof uses the true roles to construct a possible sample. The reader gets only the marks. The bounds coincide when every role has one spelling. The proof leaves the optimum open for general repeated spellings.

### Why a rank test can take longer

The general method counts unordered pairs of marks in each observed block, including self-pairs. With $p=n(n+1)/2$ columns, the stopping test seeks rank $p-1$ at the unique surviving framing. It therefore needs at least $p-1$ observations. The nine informative rows in the example have rank nine. Full support has rank twenty.

[RankReader.Counts](Spacetime/RankReader.lean) states the finite input explicitly. The rational measurement map $A$ satisfies $A\mathbf{1}=t\mathbf{1}$ and $AH=c\mathbf{1}$, with $t\ne0$, $c\ne t$ and one known diagonal value $H_a=1$. The vector $tH-c\mathbf{1}$ keeps the true framing alive. At rank $p-1$ every nonzero kernel vector $D$ satisfies $D_i=D_j$ exactly when $H_i=H_j$. This argument also works for nonbinary scores. The theorem about selecting a frame assumes all the other maps have full rank. Neither independence nor a law of eventual sampling is needed for soundness. Convergence and sample thresholds need additional arguments.

## What changes when the same answer must travel?

In the [neighbor model](Spacetime/G23.lean) each vertex carries two bits. One command flips the first bit at its vertex. It also toggles the second bit of each neighbor whose first bit is set. The job is to toggle the second bits at two distinct endpoints while restoring everything else.

At graph distance $d$, **the shortest command word has length $2(d+1)$**. Every greater even length works. No odd length works, and disconnected endpoints are impossible. [G23.Transport.exact_length](Spacetime/LocalRepair.lean) gives necessity even for one chosen starting state. The construction in the same file works on all starting states. A successful word must use a connected route between the two ends, and each used vertex must occur an even number of times. This result concerns the length of a word. It places no bound on the time or amplitude with which an autonomous system realizes one.

A different mechanism in [MovingSign](Spacetime/MovingSign.lean) evolves finite binary parity masks by $(r,s)\mapsto(s,r+(1+z)s)$ on a line. No nonzero mask returns up to translation after positive time. Even a finite family in which each member has its own delay and shift can close under such returns only if every mask is zero. The proof uses the degree of the forward and backward iterates. Nonlinear questions, noise statistics and moving quantum jobs require further identifications.

In a [finite tree of responses](Spacetime/C19Meaning.lean), the XOR of all outputs gives the entering bit. Under the stated recruitment law the last output and a duration residue also suffice. Yet duration alone can miss the order of the corrections. [Shape.seven_customers](Spacetime/C19Shape.lean) checks a balanced and a nested tree with seven events and opposite reduced signs. The tree law and the line update are separate models.

## How much geometry does a fourth moment see?

Write $K$ for the finite matrix of hopping blocks. Require reciprocal adjoints and unitary nonzero blocks. At each vertex require six two-step returns and six destinations reached by exactly one two-step path. For $N$ vertices and internal dimension $h$, both positive, [JunctionMoment.excess](Spacetime/JunctionMoment.lean) gives

$$
\frac{\operatorname{Re}\operatorname{tr}(K^4)}{Nh}-42
=\frac{1}{Nh}\sum_x\sum_{y\in C_x}\big\|(K^2)_{yx}\big\|_{\rm HS}^2 ,
$$

where $C_x$ contains the other destinations with at least two routes. The six returns contribute $36$ and the six unique destinations contribute $6$. Equality forces exact cancellation at every remaining destination. Where exactly two paths meet, their products differ by a minus sign, so conjugating an observable along either gives the same answer. For a unitary observable, **square_error** bounds the squared Hilbert–Schmidt difference by four times that destination's unnormalized two-step contribution.

There is no assumed coordinate system or count of twelve corners. The two route counts remain inputs. The theorem does not infer a global cubic lattice or a common propagation speed. [Independent checks](finite_models.py) compare periodic boxes with and without one reversed edge. They also test the line recurrence and 99,872 graph, start and endpoint cases for the binary transport law.

## Further finite boundaries

- [Exposure](Spacetime/D19Exposure.lean) and [Hardcore](Spacetime/D19Hardcore.lean) derive contact bounds from finite nonnegative conditional weights and a reference law. A snapshot bound alone cannot be added across successive ages of the same persistent pair.
- [G24.first_read](Spacetime/G24.lean) proves the exact first possible word length $2m+2n-1$ for its two-wall walk to open room for two length-$n$ blocks beyond $m$. The graph, readout rule and initial walls are explicit.
- [ReturnHome22.Overlap](Spacetime/RH22Overlap.lean) checks the parity accounting of terminal changes. [ReturnHome22.Front](Spacetime/RH22Front.lean) checks finite algebra used in the front analysis. The spectral interpretation and limiting laws need their written arguments.

From the root, run the following for examples and theorem lookup. The [project guide](README.md) gives the full Lean build, axiom audit, kernel replay and [contributor record](../ATTRIBUTION.md).

~~~sh
python3 -B Spacetime/traffic_check.py
python3 -B Spacetime/finite_models.py
python3 -B search.py G23.Transport.exact_length --kind proof --limit 1
~~~
