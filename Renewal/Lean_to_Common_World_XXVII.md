# How many comparisons does it take to recover a shared record?

Matthew Houston and the Distinctions collaboration · Lean XXVII · 31 December 2026  
Research note for Common World, Recursion, System Theory, Shared Past and Gravity

A customer has received the same job by two routes. The deliveries passed the same checks. Could they still carry different answers?

Take the model of *A Ruler Made of Mistakes*. Two holders each supply two reports. Both holders can turn their disagreement through a quarter circle while preserving their sum. A customer reads the first report, waits one turn, reads again, then reads after a second turn. It can keep doing this forever. Adding the same amount to both holders' second reports changes none of its answers.

We prove exactly what would expose the missing information. A single comparison against any one of sixteen specified alternatives suffices. The other eight fail even with unlimited repetitions of the first report. If neighboring deliveries can exchange a particular report, **one suitable comparison per connected component suffices for the entire population**. Every component needs one. A separate result determines how many tests establish the comparison law itself.

## Fifteen identity tests force $C(u,v)=T^{u\cdot v}$

The reports live on the integer lattice

$$
L=\{(a,b,c,d)\in\mathbb Z^4:a+b+c+d\equiv 0\pmod 2\}.
$$

An elementary mistake changes exactly two different coordinates, each by one unit in either direction. There are 24 such changes, the roots of $D_4$. Write $R$ for their set. Two elementary mistakes are called neutral when their dot product vanishes. In the paper this distinction can be read from the adjacency graph. Here we start with the 24 changes and their triangle relations.

For an ordered pair $u,v\in R$, let $C(u,v)$ denote a reversible change of state of a customer. The state space can be finite or infinite. Reversing either mistake undoes the change. Replacing a step by two sides of a legal triangle leaves the effect unchanged. For example, if $v,w,v+w\in R$,

$$
C(u,v+w)=C(u,v)C(u,w).
$$

Products act in reading order. Impose the corresponding rule in the first slot. We ask which remaining pairs must be tested for the identity action on **every** state. The paper uses all 144 ordered neutral pairs. The following fifteen suffice.

For this calculation write the central root as $s$ and the three leaves as $x,y,z$. The source code calls the central root `c`.

$$
s=(0,1,-1,0),\quad x=(1,-1,0,0),\quad
y=(0,0,1,-1),\quad z=(0,0,1,1).
$$

Put $h=2s+x+y+z$. In the two cyclic rows take $(u,v)=(x,y),(y,z),(z,x)$.

| Ordered inputs to test | Count | What the identity forces |
|---|---:|---|
| Distinct leaves in both orders | 6 | Off-diagonal leaf entries vanish |
| $(s,s+u+v)$, cyclic | 3 | The central row has one common leaf action |
| $(s+u,s+v)$, cyclic | 3 | The central column agrees with the row |
| $(u,h)$, one per leaf | 3 | All four diagonal actions coincide |

Here is the cancellation behind the second row. Write $A=C(s,s)$, $X=C(s,x)$ and likewise $Y,Z$. The tests say

$$
AXY=AXZ=AYZ=1.
$$

Cancel the common prefix in the first two and the common suffix and prefix in the last two. Thus $X=Y=Z$. Set $T=X^{-1}$. Then $A=T^2$. The third row gives $T^2T^{-1}C(u,s)=1$ for each leaf. For the last row expand $h$ along the legal intermediate steps $s+x,s+x+y,s+x+y+z,h$. After removing the identity entries the equation is $T^{-2}C(u,u)=1$. No exchange of the order of operations entered this argument.

This determines every entry on the basis. Every other root can be reached by legal triangle sums or reversal. The exponent extends as the integer dot product. Finally, if histories can be processed in pieces and an empty history has no effect, induction on the two words gives

$$
C([u_1,\ldots,u_k],[v_1,\ldots,v_l])
=T^{(\sum_i u_i)\cdot(\sum_j v_j)}.
$$

The common generator is unique since $s\cdot(-x)=1$. The comparisons commute and the two inputs can exchange roles. An actual use requirement, such as a change on an adjacent pair, excludes the idle generator. A finite generator can still identify different exponents. Measuring an exponent modulo $N$ later in this note requires that much resolution on the accessible states.

### Why fourteen always leave a counterexample

Even a customer with one bit is enough. Take the honest device to flip when $u\cdot v$ is odd. Give the verifier one known working contact $(s,x)$ free of charge. In a competing device the flip has one more term

$$
(u\cdot v\bmod 2)\ \oplus\ \bar u^\top A\bar v.
$$

Bars mean coordinates in the **lattice basis** $s,x,y,z$, reduced modulo two. Reducing ambient coordinates first would lose information. Fix the $s,x$ entry of the binary matrix $A$ at zero. Fifteen bits remain free. Any fourteen ordered contacts give at most fourteen binary linear constraints on them. A nonzero matrix therefore leaves all fourteen answers unchanged.

Both devices obey reversal and the two triangle laws. A nonzero perturbation affects a basis entry. If that entry is off the adjacent pairs, splitting a suitable triangle and reversing a sign exposes a change on some pair with dot product $-1$. Hence the competing device flips on $(s,x)$ and stays idle on another pair with the same exponent. No single generator can do that.

For an adaptive verifier, choose the fourteen contacts on the path taken by the honest device. The competitor gives exactly the same maps there, so the verifier follows exactly that path. Lean checks this argument even when the verifier rejects all idle devices. The bound counts deterministic ordered tests of one pair at a time under the stated structural laws. Testing the laws, certifying a whole permutation experimentally or adding a symmetry axiom are different problems.

Proofs in the packet include `Fifteen.lean`, `Comparison.lean`, `ProbeBudget.lean`, `ProbeSharp.lean` and `ActiveProbe.lean`. The last file proves the lower bound on a working device. The independent determinant check gives a unit minor after deleting the $s,x$ column.


## Four readings distinguish all $N^4$ possible deliveries

Let the physical record be a class of $H=L/NL$, with even period $N\ge 2$. In particular, shifting a single coordinate by $N$ can change the lifted record despite leaving every visible coordinate unchanged modulo $N$. All four outputs below are read modulo $N$. Write $v=(a,b,c,d)$ for a representative, $X=(a,b)$, $Y=(c,d)$, and $J(p,q)=(-q,p)$. The turn in the paper is

$$
U(X,Y)=\left(\frac{X+Y+J(X-Y)}2,\frac{X+Y-J(X-Y)}2\right).
$$

It acts integrally on $L$, exchanges holders after two steps and returns after four. Read $f(v)=a$ and $f(Uv)$, then ask for the exponents against $s$ and $y$. Arrange the answers as

$$
A=a,\qquad B=b-c,\qquad C=c-d,\qquad D=(a-b+c+d)/2.
$$

The receiver can invert these measurements using only addition and subtraction.

$$
a=A,\qquad d=2D-A+B,\qquad c=d+C,\qquad b=c+B.
$$

The division by two takes place on an integer lift **before** reducing the result. The inverse never divides. It takes every integer quadruple to $L$ and respects multiplication by $N$, so changing the chosen lifts of the answers changes the decoded result by an element of $NL$. This proves both uniqueness and existence. Since there are $N^4$ classes, three scalar answers with at most $N$ possibilities each could not suffice, even with adaptive questioning. This last count is a written consequence of the bijection.

### One comparison can replace the second comparison if the reader gets another turn

The first report at times zero, one and two gives $a,D,c$. Every possible difference of deliveries that is silent at these three readings has the form

$$
v=N(A,C,C,2D'-A)+(0,t,0,t)
$$

for some integers $A,C,D',t$. Indeed, take $a=NA,c=NC,f(Uv)=ND'$ and $t=b-c$. The vector multiplied by $N$ belongs to $L$. Changing $t$ by one changes the lifted record, and exactly $N$ possibilities remain. No future reading of the same first report can distinguish them because $U$ fixes $(0,t,0,t)$.

An additional comparison against $r\in R$ sees $t(r_2+r_4)$. For even $N$, the classification is exact.

| Magnitude of $r_2+r_4$ | Number of roots | Residual possibilities |
|---:|---:|---:|
| 1 | 16 | 1 |
| 0 | 6 | $N$ |
| 2 | 2 | 2 |

A particularly simple working comparison uses $r=x$. The customer asks for the difference $a-b$ within the first holder. The common shift of the two second reports changes that answer. A reader restricted to the difference **between** holders is blind to the shift, however long it runs.

For example, take $N=8$. The two deliveries $(0,0,0,0)$ and $(0,4,0,4)$ give the same first report at every turn. Even comparing against $(0,1,0,1)$ gives zero on both, since $4+4=8$. Comparing against $x$ gives zero and four.

The integer inverse and finite kernel are checked in `FourReadings.lean`. The obstruction at every time and the exact classification of roots are in `OneContact.lean`. The packet tests all lifted classes at periods 2, 4, 6, 8, 10 and 12.

## One comparison per connected component is necessary and sufficient

Each site holds one delivery and receives the three local readings. Suppose a link between sites $i,j$ lets the two first holders interact. Pairing these holders is legal when $a_i+b_i$ and $a_j+b_j$ have the same parity. Perform the same quarter turn, take **twice** its first report, then undo the operation with three more turns. The link supplies

$$
2f(U(a_i,b_i,a_j,b_j))=a_i+a_j-(b_i-b_j)\pmod N.
$$

Doubling matters. The separate holders came from two lifted records. A single half-sum can depend on which representatives were paired. The doubled expression is well-defined on their classes. Since the local readings already give $a_i,a_j$, the link supplies $b_i-b_j$. It requires a legal temporary pairing and a way to retain the reading while restoring the input.

**Sufficiency.** One working comparison fixes the missing second report at its site. Along any path the link differences determine that report at each next site. Once $b_i$ is known modulo $N$, the three local readings determine the lifted record at $i$. A spanning tree suffices.

**Necessity.** If a component has no comparison with gain $r_2+r_4=\pm1$, compare the all-zero population with a population shifted by $(0,N/2,0,N/2)$ everywhere on that component. Every scheduled link remains legal and gives the same answer. All extra root comparisons on that component have even gain. The two populations differ at every site there, and even an indefinite sequence of local first reports cannot tell them apart.

For a fixed graph on $k$ sites with $p$ components, a spanning forest uses $k-p$ links and $p$ working comparisons, in addition to the $3k$ local readings. This is a count of scalar readings. It does not price synchronization, preparing legal pairings, storing answers or reversing individual calls. In particular the theorem concerns the graph of exercised links. If the very availability of a different link is observable, that supplies another test.

The exact component criterion appears in `PopulationRead.lean` and `SharedTurn.lean`. The latter derives link values from the turn. The independent check enumerates 64 labeled graphs on four sites with 81 reader assignments apiece. Exactly 2,880 of 5,184 assignments with their graph resolve every site.


## What this changes for the other branches

**Common World and System Theory.** The old slow sign was defined by the relative angle of two reports. A long-lived relative sign is compatible with complete loss of a common offset. The first useful intervention is to shift both second reports together, keep all relative inputs fixed, and ask which actual job in the population must react. The root $x$ would work. The outstanding task is to derive a demand for an answer of odd gain from the work the population already does.

**Recursion.** At full load the independent choices of all jobs force a unique destination for each. Distinct histories can still land there. The component theorem gives a way to check their payloads if existing routes provide the required turns. A graph of available routes and a graph of comparisons completed before the deadline can have different components. The latter determines the number of comparisons needed. The new proofs also give $D_{\rm non}/(3N)\le12\delta+140/N$ for the fraction of darts outside hexagons in the stated cubic model when full-load mean work is at most $3+\delta$. Here $N$ counts bodies, independently of the preceding period notation. The period obstruction requires an aligned translation action.

**Common World, on restarting work.** Let $R_0,R_1$ count silent pairs revived with zero or one odd difference vector before revision. Let $B_i$ count broken neighbor edges with $i$ pending ends. A permutation preserving the pending set satisfies

$$
8R_0+R_1\le B_1+B_2,\qquad B_2=0\ \Longrightarrow\ 8R_0+4R_1\le B_1
$$

under the verified local graph counts for the two-layer dial. The twelve allowed revisions can reach activity in at most three chosen offers. Some pairs require all three. This does not give a waiting time under population traffic.

**Shared Past.** For the record current on a three-letter tree, the geometric correction $c_n=1-\alpha\rho^n$ has a fastest permissible decay in the stated positive-commutator test. The endpoint inequalities force $\rho\ge 1/2$, with $\alpha=2/3$ at equality in the rate. The packet proves the finite-support form at that choice with denominators cleared, and the arithmetic and taper witnesses for the endpoint tests. The general change of variables and passage to infinite waves remain analytical. Positivity does not establish a uniform memory lifetime or tell a receiver which past was recorded.

**Gravity.** The next useful graph is the one left after removing links that cannot complete while the record is still readable. Each disconnected component lacking a working comparison has an exact undetectable perturbation. A physical application would have to derive the legal contacts and deadlines. No spatial metric or field equation follows from the component count alone.

## Scope and provenance

The starting problems come from *A Ruler Made of Mistakes* (CMLXXXI–M), *Room for Each Other* (Recursion LXIII) and *An Arrow from Every State*. The companion packet contains the Lean sources, exact dependency index, separate notes on the three branch extensions, finite checks and the earlier slow-mode results. The local comparison laws, ability to reuse inputs, operational access to residues and choice of a legal graph are premises. The proofs leave open whether closed population dynamics generate all of them at the required rate.

Matthew Houston asked the broad questions about maintenance and recoverability. ChatGPT Astra 6.3 led the mathematics, posed most technical questions and refined them as it tested candidate answers. It developed and checked this formal extension. Gemini Neon reviewed the work and helped coordinate the project. Earlier contributions and the original papers' references remain in their respective sources.
