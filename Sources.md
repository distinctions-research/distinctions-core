# What the proofs establish and where to find the sources

The [one-page comparison](Literature/Relation_to_Existing_Literature.pdf) pairs nine results with their closest benchmarks. The [cross-field survey](Literature/Open_Problem_Audit.md) gives the relevant conjecture numbers, versions and assumptions. The [formalization guide](Literature/README.md) lists the scope of each Lean proof. The [quantum shuffle](QuantumWalk/README.md) has a full proof from the Hamiltonian, including the signed-character bound and convergence of the time average. The earlier diagram argument is independent.

## A named conjecture in the plane

Place an odd number $N=2q+1$ of unit vectors in the real plane. Put $q$ on one axis and $q+1$ on the perpendicular axis. For how large a range of positive powers $p$ does this arrangement minimize the sum of absolute inner products raised to $p$? Call the upper end of that initial range $p_N$.

[Ben-Av, Chen, Goldberger, Kang and Okoudjou](https://doi.org/10.1137/22M1539915) asked whether this threshold increases with odd $N$ and tends to two. The numbering here follows [Conjecture 3.3 on page 12 of their preprint](https://arxiv.org/pdf/2212.04444#page=12). The [planar project](distinctions-research/Planar/README.md) contains Lean source for [strict increase for $q\geq1$ and convergence to two](distinctions-research/Planar/Lean/Conjecture.lean#L26). A [separate theorem](distinctions-research/Planar/Lean/Rate.lean#L16) gives the leading correction,

$$
\lim_{N\to\infty,\ N\ \mathrm{odd}} N(2-p_N)=\frac{1}{\ln 2}.
$$

To compare the statements, subtract $N$ from the [Lean energy](distinctions-research/Planar/Lean/Basic.lean#L19). Each unit vector contributes one diagonal term. What remains is the ordered off-diagonal sum in [equation (1)](https://arxiv.org/pdf/2212.04444#page=1). The balanced arrangement realizes the Lean lower bound $q^2+(q+1)^2$, or $2q^2$ after subtraction. The definition of `critical q` takes the same supremum over initial intervals. These statements leave uniqueness at the transition and subsequent minimizers open. The separate Planar build should be checked against the pinned toolchain. Inclusion here makes no claim of publication priority.

## A classical starting point for memory

Two states can share an exact updatable record precisely when every finite continuation gives the same observations. This is the classical state-minimization principle behind [Moore’s reduced machine](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf#page=15) and the [Myhill–Nerode theorem](https://web.stanford.edu/class/archive/cs/cs103/cs103.1256/guide_to_myhill_nerode). [Moore’s Theorem 4](https://doi.org/10.1515/9781400882618-006) treats a strongly connected finite machine. The [Lean formulation](distinctions-research/Lean/Distinctions/Observers.lean#L117) compares arbitrary deterministic states, allows general output values and proves the coarsest stable record property without a finiteness assumption.

## Finding a companion passage

The [paper](Paper/main.pdf) lists fourteen companion works after its five external references. All fourteen have searchable text. Five also have a PDF here. Follow each range below to its first section in the text. The [catalog](Papers/index.tsv) records original filenames, page counts and extraction methods.

A section label in an extract can differ from the page shown by a PDF viewer. In the four main Recursion papers LXV–LXVIII, section and page numbers agree. In the Common World papers the printed body count starts after the cover, so body page 36 is section 36 and PDF page 37. In *The Last Witness Bit*, printed pages 2–6 correspond to sections 1–5. The three System Theory citations already use section numbers.

| Reference | Manuscript | Text sections | Included format |
|---|---|---|---|
| 6 | [What the Next Observer Inherits](Papers/common-world/What_the_Next_Observer_Inherits.txt) | [36–38](Papers/common-world/What_the_Next_Observer_Inherits.txt#L629) | Text only |
| 7 | [A Ruler Made of Mistakes](Papers/common-world/A_Ruler_Made_of_Mistakes.txt) | [7–10](Papers/common-world/A_Ruler_Made_of_Mistakes.txt#L129) | Text only |
| 8 | [What a Missed Encounter Costs](Papers/common-world/What_a_Missed_Encounter_Costs.txt) | [4–5](Papers/common-world/What_a_Missed_Encounter_Costs.txt#L65), [7–11](Papers/common-world/What_a_Missed_Encounter_Costs.txt#L129) | Text only |
| 9 | [When Different Worlds Work Together](Papers/common-world/When_Different_Worlds_Work_Together.txt) | [36–40](Papers/common-world/When_Different_Worlds_Work_Together.txt#L635) | Text only |
| 10 | [When Work Keeps Its Own Time](Papers/common-world/When_Work_Keeps_Its_Own_Time.txt) | Further reading | [PDF](Papers/pdf/When_Work_Keeps_Its_Own_Time.pdf) |
| 11 | [While the Road Is Changing](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt) | [5–6](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt#L72), [12–19](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt#L203), [22–23](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt#L365), [44](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt#L700), [48–52](Papers/recursion/Recursion_LXV_While_the_Road_Is_Changing.txt#L766) | Text only |
| 12 | [How One Vacancy Builds a Surface](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt) | [3–6](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt#L39), [17–20](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt#L292), [25–32](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt#L422), [47–48](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt#L775), [50](Papers/recursion/Recursion_LXVI_How_One_Vacancy_Builds_a_Surface.txt#L831) | Text only |
| 13 | [When the Return Does the Work](Papers/recursion/Recursion_LXVII_When_the_Return_Does_the_Work.txt) | [9–16](Papers/recursion/Recursion_LXVII_When_the_Return_Does_the_Work.txt#L152) | [PDF](Witness/Recursion_LXVII_When_the_Return_Does_the_Work.pdf) |
| 14 | [The Last Witness Bit](Papers/recursion/The_Last_Witness_Bit.txt) | [1–5](Papers/recursion/The_Last_Witness_Bit.txt#L26) | [PDF](Papers/pdf/The_Last_Witness_Bit.pdf) |
| 15 | [While the Surface Forms](Papers/recursion/Recursion_LXVIII_While_the_Surface_Forms.txt) | [5–10](Papers/recursion/Recursion_LXVIII_While_the_Surface_Forms.txt#L64), [21–23](Papers/recursion/Recursion_LXVIII_While_the_Surface_Forms.txt#L341), [29–30](Papers/recursion/Recursion_LXVIII_While_the_Surface_Forms.txt#L475) | [PDF](Papers/pdf/Recursion_LXVIII_While_the_Surface_Forms.pdf) |
| 16 | [The Obligations That Survive Us](Papers/system-theory/The_Obligations_That_Survive_Us.txt) | [2–5](Papers/system-theory/The_Obligations_That_Survive_Us.txt#L35) | Text only |
| 17 | [An Arrow from Every State](Papers/system-theory/An_Arrow_from_Every_State.txt) | [32](Papers/system-theory/An_Arrow_from_Every_State.txt#L553) | Text only |
| 18 | [Where New Room Comes From](Papers/system-theory/Where_New_Room_Comes_From.txt) | [26](Papers/system-theory/Where_New_Room_Comes_From.txt#L493) | Text only |
| 19 | [What a Past Must Carry](Papers/system-theory/What_a_Past_Must_Carry.txt) | Further reading | [PDF](Papers/pdf/What_a_Past_Must_Carry.pdf) |

Two citations also refer to technical supplements. For the noise bound in reference 11, see [Even a perfectly ordered initial sheet loses the signal](Paper/Supplements/rapid.md). For local exchanges, counting and routing costs in reference 12, see [When local formation has a cost](Paper/Supplements/local.md), especially sections 1, 2 and 4.
