<!-- part RESEARCH NOTE   /   25 DECEMBER 2026 -->

# Local evidence and global computation

**How much of a computation survives when we forget which inputs the outputs share?**

Imagine two machines with 502 switches and 202 lights. Pick any two lights. You can see their complete response to every setting of the switches. A technician may relabel the switches for each new pair. Under that rule the machines look identical, even if you check every pair.

Now give each switch to a single reader. Each reader controls one light. A central observer can see everything and send one common message. How much does it have to say?

| Exact property | First machine | Second machine |
|---|---:|---:|
| Active switches | 502 | 502 |
| Joint output entropy under fair inputs | 202 bits | 202 bits |
| Total bits if messages are private | 102 | 102 |
| Minimum common broadcast | 1 bit | 101 bits |
| Best chance of all answers correct with one bit | 1 | $2^{-100}$ |

What differs is how the same local patterns fit together. One machine can reuse a single parity everywhere. In the other, 101 particular switches produce more changes than the readers can follow on their own.

### Four ways into the problem

**Identification, §§1–3.** Build the two machines. Then reverse the question. How many outputs must we examine at once if a small broadcast is known to suffice?

**Communication, §§4–9.** Trade direct access against tolerated errors. An exact asymptotic rate, an exponential success law and a finite exception come from the geometry of Hamming balls.

**Stability and testing, §§10–14.** Derive a quantitative condition under which near independence guarantees approximately disjoint computations. Compare the information supplied by two kinds of experiment.

**Geometry, §§15–20.** Restrict the set of legal states. Determine how large a goal must be to expose an incorrect abstraction on several families of spaces.

*Notes.* A standalone continuation of Minimal change and independence and Who needs to see which inputs? The questions settled here are from this research program. No priority claim is intended.

<!-- page -->

## A guide to the results

### What the observer can infer

| Hypothesis | Conclusion | Page |
|---|---|---:|
| One bit suffices, all inputs active | Pairs can hide almost the full price | 11–12 |
| Same assumptions, triples agree | One global relabeling suffices | 13 |
| Only two inputs per output on average | $o(d)$ versus $d-o(d)$ with pair agreement | 10 |
| Only $b$ bits suffice | Order $t$ forces identity if $b<t-\log(t+1)$ | 6 |

The construction on pages 4–5 is the shortest entry point. Try to predict which of the two matrices costs more before looking at the decoder. Pages 7–9 explain why the effect persists even with arbitrary Boolean truth tables at each reader.

### What the observer can do

| Resource or test | Exact or asymptotic answer | Page |
|---|---|---:|
| Direct fan-out and tolerated loss | Budgets add inside binary rate–distortion | 16–18 |
| Linear message under mean error | Strict rate penalty in the interior | 19 |
| Wiring across unequal groups | Group bounds add to leading order | 20 |
| Odd dimension at the half-volume limit | A mixed budget costs one extra bit | 21–22 |
| Near independence on every face | Disjoint prediction with logarithmic loss | 24–28 |
| Sampling spectral sets or hidden edges | $\Theta(\sqrt D/\delta)$ or $\Theta(D/\delta)$ | 29–30 |
| Near independence and few bad starts | Both can miss large shared dependence | 31–34 |

The symbols $\rho,\delta$ in the rate law measure direct access per group coordinate and errors per output. In the testing problem $\delta$ is a promised lower bound on total prediction error. The experimental units differ between the two oracles.

### Which goals certify an abstraction?

Start with the local upper bound on page 35. Page 36 breaks its converse. Pages 37–39 give sharp thresholds on block graphs and grids. Pages 40–42 explain how to combine the witnesses across factors. The synthesis, remaining questions, checks and references occupy pages 43–46.

*Notes.* Section numbers label arguments. The page numbers here refer to the accompanying PDF. The linked bookmarks in that document lead to the individual proofs.

<!-- page -->

<!-- part I   /   IDENTIFICATION -->

## 1. The observation model

A task $F:\{0,1\}^D\to\{0,1\}^d$ has $d$ readers. Reader $j$ must compute output bit $j$. Choose fixed sets $S_j$ of inputs, allowing each input to appear in at most $a$ sets. This cap is the fan-out. Unless specified, $a=1$. A sender sees the entire input $x$ and broadcasts a common $b$-bit message $M(x)$. All functions are unrestricted unless explicitly constrained. We minimize $b$ over both wiring and protocols.

Write $D_m(x)$ for the vector returned if we force message $m$ while supplying the actual local inputs. This includes inputs where the sender would choose a different message. Use $|x|$ for Hamming weight, $\oplus$ for XOR and logarithms to base two. Probabilities use independent fair inputs unless indicated.

> For every fixed message, $|D_m(x)\oplus D_m(x')|\le a|x\oplus x'|$. Only readers connected to changed inputs can react.

### What an observer can recover

For a binary linear task $F(x)=Ax$, each column is the output response to flipping one input. We name a column by its support, the set of rows where it is one. Equal columns still denote distinct raw bits.

A view of a specified row set is the multiset of columns restricted to those rows. It determines the selected truth table up to permutation of input names. Different views can use different permutations. Persistent input names would let the single-row views reconstruct the matrix. With anonymous inputs we ask how much agreement through order $t$ implies, meaning agreement on every set of at most $t$ rows.

### A useful baseline with private messages

Suppose each recipient pays separately for fixed-length assistance. Join two rows if their supports intersect. At fan-out one the minimum total private cost is the size of a minimum vertex cover of this graph.

Indeed, any reader missing even one summand of its parity has one bit of conditional entropy and needs a bit. Readers given complete supports form an independent set. Conversely, satisfy a largest independent set locally and send each remaining reader its answer. This proves both directions.

*Notes.* All isomorphisms of tasks in Part I keep output names fixed. Input permutations are the only allowed relabeling. We count transmitted bits, excluding internal computation and the description of the fixed wiring.

<!-- page -->

## 2. One common bit versus half the outputs

**Theorem.** For each $s\ge 1$ there are two onto tasks with $d=2s+2$ outputs and $D=5s+2$ active inputs. All pair views agree. Their exact broadcast costs are $1$ and $s+1$. Both private costs are $s+2$.

Name the outputs $Y=\{y_1,\ldots,y_{s+2}\}$ and $h_1,\ldots,h_s$. Write $Y_i=Y\setminus\{y_i\}$. The table lists all columns. Each row in the first four lines is repeated for every $1\le i\le s$.

| Inputs | First task | Second task |
|---|---|---|
| One per $i$ | $\{y_i\}$ | $\{y_i\}$ |
| One per $i$ | $Y\cup\{h_i\}$ | $Y_i\cup\{h_i\}$ |
| One per $i$ | $\{h_i\}$ | $\{y_i,h_i\}$ |
| Two per $i$ | $Y_i,\ Y_i$ | $Y,\ Y$ |
| Two more in total | $Y_{s+1},\ Y_{s+2}$ | $\{y_{s+1}\},\ \{y_{s+2}\}$ |

### Checking every local view

Put $b_j=\mathbf1\{j\le s\}$. In each matrix the counts are

$$
\begin{aligned}
\deg(y_j)&=3s+1,& \deg(h_i)&=2,\\
\deg(y_j,y_k)&=3s-b_j-b_k,&\deg(h_i,h_l)&=0,\\
\deg(y_j,h_i)&=1.&&
\end{aligned}
$$

Here a pair degree counts columns containing both distinct rows. These numbers and $D$ determine the four counts $00,01,10,11$. The $y$ rows form a clique joined to an independent set of $s$ helpers. Thus the private price is $d-s$.

Both matrices have full row rank. In the first, the singletons span the first $s$ ordinary units and all helpers. Removing those units from the final two columns supplies the last two ordinary units. In the second, all ordinary units are present and the pairs supply the helpers. Hence under fair inputs the entire vector of outputs is uniform.

> This gives a constant versus linear separation with linearly many inputs. For onto maps this input order is optimal, since $D\ge d$.

<!-- page -->

## 2.1. A short proof against arbitrary decoders

In the first task, broadcast the parity of all inputs whose columns have size greater than one. Apply that bit to every row of $Y$. Each such column differs from $Y$ in exactly one position. Wire the input to that position to make the correction, and send each singleton directly to its row. Zero bits cannot work since some column has weight greater than one.

In the second task, broadcast the parity $p$ of inputs in lines two and four of the table, and the $s$ answers $h_i$. Then $y_i=p\oplus h_i$ plus its singleton for $i\le s$. Each final ordinary output is just $p$ plus its singleton.

<!-- figure pair -->

*Figure 1.* Vary the highlighted inputs for $s=3$. Fix every other input. Any two settings within this small cube of inputs must receive distinct messages.

### Why all of those bits are necessary

Vary the $s$ inputs with columns $\{y_i,h_i\}$ and one input with column $Y$. If two settings differ on $\ell>0$ pair inputs alone, their correct answers differ in $2\ell$ positions. If the $Y$ input also differs, the distance is $(s+2-\ell)+\ell=s+2$. In both cases the distance strictly exceeds the number of flipped inputs. The fixed-message bound of §1 rules out using the same message for both settings.

Consequently each of the $2^{s+1}$ settings requires a distinct message. For a shorter broadcast the exact optimal probability of answering every bit correctly is

$$
p_{\rm all}(b)=\min\{1,2^{b-s-1}\}.
$$

At most $2^b$ settings can succeed for each fixed background. For the reverse bound keep the $2^b$ most probable messages of the exact protocol, encode their indices and map all others to a retained message. This last argument works for any finite protocol.

<!-- page -->

## 3. When agreement forces global identity

**Theorem.** If two matrices agree through order $t\ge1$ but differ globally up to input permutation, then $D\ge 2^t$. At fan-out one, each task also requires

$$
b\ \ge\ t-\log(t+1).
$$

Choose a smallest distinguishing row set of size $m>t$. Let $c(u)$ be the signed difference of multiplicities of a projected column $u\in\{0,1\}^m$. Deleting any one row makes the difference vanish. Thus $c(u)=-c(u\oplus e_i)$ for each unit $e_i$, and $c(u)=c(0)(-1)^{|u|}$ with $c(0)\ne0$. Each task contains every word of one parity at least once.

Fix the input at zero and consider flipping one such column. A given message can answer correctly only within distance one of its forced output at zero. A radius-one ball meets a parity class in at most $m$ words. Hence $2^b m\ge2^{m-1}$. The bound follows by monotonicity. This argument examines the first view on which global consistency breaks.

### Equality and a one-bit gap

Take $m=2^r$ with $r\ge2$. One matrix consists of all odd columns, the other all even columns, each once. Append all unit columns to both for surjectivity. The even list includes a dummy zero. Every proper view agrees. The odd price is $m-1-r$, the even price $m-r$.

For the odd matrix take the check matrix $H$ with columns $(1,j)$ indexed by $j\in\mathbb F_2^r$. Each odd column $u$ has $Hu=(1,j)$ for some $j$. Give that raw bit to reader $j$. The residual column $u\oplus e_j$ lies in $\ker H$. Broadcast the aggregate of all residuals in a basis of that kernel. The appended units go directly to their readers. For the even matrix use checks $j$ alone, costing $m-r$.

To see why the even matrix needs the extra bit, the message used at zero has center zero there. Its ball contains just one even word. With $2^{m-1}/m$ messages the other balls cannot make up the deficit. Integer bit lengths give the claim.

*Notes.* The alternating multiplicity argument is the elementary minimal-support case behind combinatorial trades. The broadcast refinement uses the number of words of the appropriate parity inside one decoder ball.

<!-- page -->

## 3.1. An almost maximal gap in linear size

**Theorem.** With $d$ outputs and $3d+1$ active inputs there are onto tasks with identical pair views, private cost $d-1$ and public costs $O(\log d\log\log d)$ versus $d-o(d)$. With $5d+1$ inputs they can agree through order three. The iterated logarithm can be replaced by any slower divergent factor.

We give the construction first. Sections 3.2–3.3 prove that suitable matrices exist even against nonlinear readers. Let $d=Lq$ with $L$ a power of two. Split readers into $L$ groups of $q$. For each group choose a binary $q\times q$ matrix $R^g$. For now these are arbitrary.

Use a sign matrix $H$ of order $L$ with diagonal one, skew off-diagonal entries and $HH^\top=L I$. Beginning with $[1]$, replace $H$ recursively by

$$
\begin{pmatrix}H&H\\-H^\top&H^\top\end{pmatrix}.
$$

Block multiplication verifies the properties. Conjugate by the diagonal matrix made from its first row. Now the first row is constant and all others are balanced. The Walsh sign matrix $W_{ga}=(-1)^{\langle g,a\rangle}$, indexing groups from zero by binary strings, has the same row sums and Gram matrix. Write $h_{ga},w_{ga}$ for their bit representations, with a minus sign encoded as one.

### Swapping two inputs within one group

For rows $(g,i)$ and columns $(a,t,b)$ with $g,a$ group indices, $i,t$ within-group indices and $b$ a bit, set

$$
\begin{aligned}
A_{gi,atb}&=w_{ga}\oplus b R^g_{it},\\
B_{gi,atb}&=h_{ga}\oplus (b\oplus\mathbf1\{g=a\})R^g_{it}.
\end{aligned}
$$

First replace $W$ in $A$ by $H$. Single and pair sign sums agree because summation over $a$ factors through row sums and inner products. Then perform the indicated swaps. Within one group those are harmless permutations. For distinct groups $g,g'$ only $a=g,g'$ can change the sum of pair products. In one case the first factor swaps its two values over $b$, in the other the second swaps. The changes before multiplication by group signs are identical. Their multipliers $H_{g'g}$ and $H_{gg'}$ cancel.

<!-- page -->

## 3.2. Exposing independent computations

The single and pair sign sums determine the pattern counts by expanding the indicator for each pattern as a product of factors $(1\pm x)/2$. For agreement through triples, append the complements of the core columns to both matrices. All odd sign products now sum to zero. Pair products still agree.

Translate all core columns of both tasks by a common vector outside both lists, possible for large $d$. This preserves agreement and removes any zero columns. Append all $d$ units and one all-ones column to both. These ensure surjectivity and private cost $d-1$.

### How much must the sender reveal?

The easy core lies in the span of the $\log L$ group-index vectors from $W$, the $q$ columns obtained by stacking $R^g$ vertically, the translation vector and the all-ones vector. Thus $q+\log L+2$ broadcast bits suffice. The units go directly to their readers.

In the hard task restrict to inputs $(a,t,0)$ in the original half, fixing all others to zero. Except for group-constant terms and the translation, the computation becomes

$$
(x_1,\ldots,x_L)\longmapsto(R^1x_1,\ldots,R^Lx_L).
$$

Any protocol for the hard task therefore computes this block diagonal map for at most $L+1$ extra bits. Just broadcast and subtract the unwanted terms. The next lemma makes the block diagonal map expensive even if wires cross groups.

### Counting a decoder's correct inputs

Take the $R^g$ independent and uniform. Fix a wiring and a single forced message. Ignore readers with more than $T$ inputs, at most $d/T$ readers. Fix arbitrary Boolean truth tables at the rest. Across all wirings the number of choices is at most $(d+1)^d2^{d2^T}$. For a particular choice let $Z$ count the inputs on which every retained table is correct.

Expand $\mathbb E Z^K$ over ordered $K$-tuples of inputs. In group $g$ this gives a $q\times K$ matrix of rank $r_g$. Select $r_g$ independent columns. Their products with $R^g$ are independent uniform $q$-vectors, independently across groups. Correctness specifies at least $q\sum_g r_g-Kd/T$ bits of these vectors. These requirements are fixed by the tuple and tables, including any dependence on inputs from other groups.

<!-- page -->

## 3.3. Simultaneous control of all decoders

There are at most $4\cdot 2^{r(q+K-r)}$ binary $q\times K$ matrices of rank $r$. Indeed there are at most $2^{qr}$ ordered bases to consider and each $r$-space has $2^{r^2}\prod_{i=1}^r(1-2^{-i})$ bases. The product exceeds $1/4$ by taking the first two factors and using $1-\sum_{i\ge3}2^{-i}$ for the rest. Once the space is fixed, there are at most $2^{rK}$ column lists.

Multiplying by the probability bound from §3.2 cancels $qr$ per group. Since $r(K-r)\le K^2/4$, summing over ranks gives

$$
\mathbb E Z^K\le 2^{Kd/T}\big[4(K+1)2^{K^2/4}\big]^L.
$$

By Markov's inequality and a union bound, except with probability at most $2^{-d}$, every choice simultaneously satisfies

$$
\frac{\log\max(1,Z)}d\le
\frac1T+\frac{K}{4q}+\frac{\log(4(K+1))}{qK}
+\frac{\log(d+1)+2^T+1}{K}.
$$

Every message value is covered by that same event. If the right side is $\eta$, a single message succeeds on at most $2^{\eta d}$ inputs. Exact recovery requires at least $(1-\eta)d$ bits. At $b$ bits even average success is at most $2^{b-(1-\eta)d}$ for the block computation.

### Two regimes

Set $K=\lceil 2\sqrt{q\log d}\rceil$ and $T=\lfloor(\log\log d)/2\rfloor$. If $q/\log d\to\infty$ then $\eta=o(1)$, and $L+1=o(d)$, proving §3.1. If $q\sim C\log d$ for a constant $C>1$, the two costs are at most $(C+1+o(1))\log d$ and at least $(1-1/\sqrt C-o(1))d$ respectively.

*Notes.* For general large $d$, take $L$ a power of two just below $d/(\log d\log\log d)$, $q=\lfloor d/L\rfloor$. Pad leftover output rows with private units, extend the common column and repeat it to reach the stated input count. Restrict away padding in the lower bound. The fixed-$C$ statement uses the indicated subsequences.

<!-- page -->


## 3.4. Two active inputs per output

Here is a smaller variant along a growing sequence of dimensions. With $D=2d$ we can get $o(d)$ versus $d-o(d)$ for matched pairs. Doubling the list by complements gives $D=4d$ for triples.

Take even $q$, $L\to\infty$, $q/\log d\to\infty$. Use the same skew sign matrix $H$ on both sides in §3.1. Keep just the $2d$ core inputs. Add the unit at $(a,t)$ to both columns $(a,t,b)$ in each task. Require each $R^g$ to have zero diagonal and $U^g=I+R^g$ to be invertible with $U^g\mathbf1=\mathbf1$.

### Checking the modifications

Within a group the permutation still works. Across groups the change from swapping $b$ in only one row can be nonzero in the pair sum only if both rows depend on $b$. At a private correction the corresponding diagonal entry of $R^g$ is zero, so the old cancellation still works. The easy task broadcasts at most $L+q$ bits and handles the added units locally.

Restrict to $b=0$ columns, where $b$ here is the column index. The two square matrices are $I+B$ and $\operatorname{diag}(U^g)+B$. The group-sign term $B$ has image in the group-constant space and vanishes there because $q$ is even. Both leading maps are invertible and fix that space pointwise. Thus both sums are invertible. All columns are active even after complementation. In their own group, before the group sign, they look like a unit or $U^a e_t$. Neither is zero or all ones by invertibility and $U^a\mathbf1=\mathbf1$.

### Enough randomness remains

The constraints cost only $O(q)$ bits per group. Build an invertible $(q-1)$-square matrix with ones on its diagonal by adjoining a row and column to an invertible minor. At least half the free choices keep the new Schur complement equal to one, by fixing the column and imposing one homogeneous equation on the row. Append a last column making all row sums odd and a last row $e_q^\top$. This gives at least $2^{q^2-O(q)}$ choices of $U^g$.

Apply §3.3 to the matrices $U^g$. Conditioning on these constraints increases the moment bound by at most $2^{O(d)}$, adding only $O(1/K)$ to the normalized bound. The group term costs at most $L$ bits to remove, proving the claim.

<!-- page -->


## 3.5. Hiding a computation behind one bit

**Theorem.** Along an infinite sequence of dimensions, two onto tasks can have the same pair views, all inputs active, and exact costs $1$ versus $d-o(d)$ bits. One sufficient input count is $O(d^{3/2}\log^2 d)$. The first half of the argument is a general way to hide an arbitrary family of columns.

Take a list of nonempty columns $C$ on $d>2$ rows. Suppose every pair of rows occurs together exactly $\lambda$ times. Define its excess incidence and two integers by

$$
E=\sum_{c\in C}(|c|-1),\qquad
r=\frac{E-(d-1)\lambda}{d-2},\qquad x=E-d\lambda .
$$

Assume $E\ge d\lambda$ and $r$ is integral. For the easy task take $r$ copies of each column omitting exactly one row. For the hard task take $C$ plus $x$ columns containing every row. In the two lists the common pair degrees agree because

$$
(d-2)r=\lambda+x.
$$

The excess incidences agree too, since $d(d-2)r=E+(d-1)x$. Now add singleton columns to the side with lower degree in each row until the row degrees agree. This does not affect either invariant. The number of columns equals the sum of row degrees minus excess incidence. The two lists therefore have equal length, proving agreement of every pair view.

Add one more unit per row to both so both tasks are onto. Whenever $r>0$, the easy task costs exactly one bit. Send the parity of the nonsingleton inputs and correct each omission locally. The hard task is at least as expensive as any computation contained in $C$, by fixing all other inputs to zero.

### What makes this useful?

An arbitrary hard core may have irregular pair counts. We can equalize them by adding a column of size two to fill each deficit. With many rows the resulting list can be long. The next page uses affine lines to cover a large set of deficits simultaneously and uses a small local change to obtain the needed divisibility.

*Notes.* The construction works with repeated columns, each representing a different input. All columns must stay nonempty for the active-input guarantee.

<!-- page -->

## 3.6. Balancing pair counts with affine lines

Let $p$ be a large prime, $d=p^2$, and index outputs by $(g,i)\in\mathbb F_p^2$. In each group $g$ divide the $p$ rows into blocks of $q=\lceil(\log d)^2\rceil$ rows, setting aside a remainder of fewer than $q$. On the full blocks use the independent square matrices of §3.3. That proof needs no power-of-two restriction on the number of blocks. There are $d-o(d)$ used rows, so a choice costs $d-o(d)$ bits. Delete zero columns, which never help a deterministic protocol.

Build $C$ to have pair degree $\lambda=2q$. Within a group every pair has current degree at most $q$. Fill the deficit by copies of that pair alone. Across groups, for every $a,b\in\mathbb F_p$ include $\lambda$ copies of the column

$$
\{(g,ag+b):g\in\mathbb F_p\}.
$$

Two points in different groups determine a unique such line, while two in one group never share one. These lines alone contribute $\lambda p^2(p-1)$ to $E$, well above $d\lambda$.

### Correcting the remainder

We may replace the three pair columns of a triangle by one triple. This preserves every pair count and decreases $E$ by one. In every group use the $p$ cyclic triples of consecutive indices. Any pair occurs in at most two such triples for $p\ge5$. Every within-group pair has at least $q$ filler copies. We may therefore perform any number of these replacements up to $p^2$. Use the least nonnegative residue of $E-(d-1)\lambda$ modulo $d-2$.

There are $O(qp^3)$ incidences in total. The original blocks use at most $dq$, the pair fillers at most $2\lambda p\binom p2$, and the lines $\lambda p^3$. Thus $r=O(qp)$ and $x=O(qp^3)$ in §3.5. The additional singleton count is at most $\sum_{c\in C}|c|+d(\lambda+r)$ before the final units. Indeed the two row degrees differ by the original degree minus $\lambda+r$. The total input count is $O(qp^3)$ as claimed.

> With pair views alone, even knowing that one task has the smallest positive broadcast cost gives no sublinear upper bound for the other.

<!-- page -->


## 3.7. Three rows recover a one-bit task

**Theorem.** Suppose both tasks have all columns active, or just the same number of zero columns. If one admits a one-bit protocol at fan-out one, identical views through order three force identical matrices up to one global input permutation. By §§3.5–3.6 the order cannot be lowered.

### What a one-bit protocol looks like

At input zero let $S$ be the support of the forced output under the message other than the actual one. Flip a column of weight at least two. The message must change, since one local reader cannot handle the change alone. At the new message the answer differs from the indicator of $S$ in at most one position. Thus every column is a singleton, zero, or within distance one of $S$. This condition also suffices. Broadcast the parity of the heavy inputs, add it on $S$ and route the corrections and singletons directly.

### Reconstructing the list

Remove equal zero counts. Outside $S$ no two rows ever co-occur. Fix an outside row $j$. Among columns containing $j$, the rows of $S$ are either all present or all absent. Indeed the only possible heavy such column is $S\cup\{j\}$. The second matrix has the same property, since any disagreement of two rows of $S$ in a column containing $j$ would be seen in a triple. When $S$ has fewer than two rows the property is automatic. Pair and singleton counts now identify all columns involving outside rows. Subtract them from both lists.

If $s=|S|\le3$, the remaining view is already complete. Otherwise, in the easy list each remaining column has weight $w$ in $\{1,s-1,s\}$. The sum over columns of

$$
(w-1)(s-1-w)(s-w)
$$

is determined by views through order three by expanding in the row indicators. Each summand is nonnegative at every possible integer weight $1\le w\le s$. The sum is zero, so the second list uses the same three weights.

The first three moments, including moment zero, recover the three multiplicities by interpolation. The count of columns of weight $s-1$ omitting a specific row is determined by the sum of $(w-1)$ over columns omitting it, divided by $s-2$. Subtract those and the full columns. Row degrees now determine the singletons. This proves global recovery.

*Notes.* The even and odd four-row lists in §3 illustrate exactly why unequal zero counts matter. They agree on every triple, one needs only a single bit and the other needs two.

<!-- page -->

<!-- part II   /   COMMUNICATION -->

## 4. A displacement bound for all protocols

Suppose an input can move in a few flips to any of many distinct output displacements. How much of that movement can direct connections explain? Write

$$
V(n,r)=\sum_{j=0}^{\min(n,\lfloor r\rfloor)}\binom nj,\qquad
R(p)=\begin{cases}1-h_2(p)&0\le p\le1/2,\\0&p\ge1/2,\end{cases}
$$

where $h_2$ is binary entropy with $0\log 0=0$. Here $R$ denotes a rate. We no longer use the random matrix of §3.2.

**Proposition.** For each of $N$ distinct displacements $z$ of a linear task $F$, let $w_z$ be an input of weight at most $k$ with $F(w_z)=z$. If $L_{\rm err}$ counts wrong answers then

$$
\Pr(L_{\rm err}\le e)\le\min\{1,\ 2^b V(d,ak+e)/N\}.
$$

Draw $X$ uniform and choose $z$ independently and uniformly from the list. Then $X'=X\oplus w_z$ is uniform. Given $X$, the $N$ targets $F(X)\oplus z$ are distinct. Success with message $m$ puts the target within $ak+e$ of $D_m(X)$ by §1. Count across messages and average. Section 9 applies the same reasoning to a parity class.

### Expected error

For $N=2^d$, $Y'=F(X')$ is uniform independently of $X$. Given $X$ and $M=M(X')$, use $D_M(X)$ to predict $Y'$. The expected number of errors is at most $ak+E$, where $E=\mathbb E L_{\rm err}$. Subadditivity of entropy for the error bits and concavity of the capped function $1-R$ give

$$
b\ge I(Y';M\mid X)=d-H(Y'\mid X,M)
\ge d\,R\big((ak+E)/d\big).
$$

These bounds survive independent random coins by conditioning on the coins and using convexity for the mean bound. Wiring may be selected using shared randomness before the input arrives.

*Notes.* The experiment couples two uniformly distributed inputs. A counting bound just at the origin would prove a worst-case statement. Translating the experiment is what gives the distributional guarantees.

<!-- page -->

## 4.1. Agreement through any fixed order

The swap argument handles triples economically. A different construction works for every fixed order $t\ge2$. Give a group of $q+1$ rows a header and $q$ data rows. One task has every column $(1,z)$ for $z\in\{0,1\}^q$. The easy task lists a much smaller collection with repetitions, still totaling $2^q$ columns.

Choose $q$ labels $h_j\in\mathbb F_2^r$ such that every set of at most $t$ is independent. Choose greedily, avoiding sums of up to $t-1$ earlier labels including the empty sum. It suffices to take the least $r$ with

$$
2^r>\sum_{j=0}^{t-1}\binom{q-1}{j}.
$$

Thus $r=O_t(\log q)$. For large $q$, list $(1,(\langle h_j,u\rangle)_j)$ over all $u\in\mathbb F_2^r$, repeating the list $2^{q-r}$ times. Every selected set of up to $t$ data rows sees all patterns equally often. Headers are fixed, so the views agree.

### Separating the prices

Use $n$ such groups with separate inputs. Add a unit per row and one global all-ones column to both tasks. All inputs are active and both private costs are $d-1$ for $d=n(q+1)$. The easy task costs at most $n(r+1)+1$ bits by sending coordinates in each group span plus the global bit.

Ignore headers for the lower bound. One flip per group realizes any displacement of the $nq$ data rows. Section 4 gives $b\ge nq R(1/q)$ even if readers can be wired across groups.

> For every fixed observation order and every $\varepsilon>0$ there is a linear input budget giving costs at most $\varepsilon d$ and at least $(1-\varepsilon)d$ for all sufficiently large sizes.

Choose $q$ large enough for strict inequalities in both limiting fractions, then let $n$ grow, padding leftover rows as before. The constant in the input budget depends on $t$ and $\varepsilon$. Letting $q$ grow arbitrarily slowly gives $o(d)$ versus $d-o(d)$ with any prescribed diverging upper bound on the input-to-output ratio.

*Notes.* Whether one fixed input ratio suffices for the limiting gap at orders four and higher remains open here. The rank argument in §3.3 makes that ratio constant for pairs and triples.

<!-- page -->

## 5. Trading replication for error

Consider a group of $q$ output bits with one raw bit for every $q$-bit column. Its output is the XOR of all columns whose inputs are one. Call this the complete list. A zero column is harmless. One input change suffices for every nonzero displacement.

**Finite theorem.** If every input can feed $a$ readers and at most $e$ errors are allowed on every sample, the optimal number $B$ of common bits satisfies

$$
q-\log V(q,a+e)\le B\le
\min_{0\le m\le q}\{g(m,a)+g(q-m,e)\},
$$

where $g(0,r)=0$ and, for $n>0$,

$$
g(n,r)=\min\left\{n,\left\lceil\log\left(\frac{2^n}{V(n,r)}(1+n\ln 2)\right)\right\rceil\right\}.
$$

The lower bound is §4. To prove the upper bound we need a covering subspace. In $n$ bits, a subspace of dimension at most $g(n,r)$ comes within distance $r$ of every word.

### The covering argument

Start with the zero subspace. The uncovered fraction is $1-V(n,r)/2^n$. If it is $u$, add a uniformly chosen vector to the span. The enlarged covered region is the previous one together with a translate of it. The expected remaining fraction is $u^2$, by counting points uncovered in both copies. Choose a translate doing at least this well. After $j$ steps the fraction is at most

$$
(1-V(n,r)/2^n)^{2^j}\le\exp(-2^j V(n,r)/2^n).
$$

The logarithmic choice of $j$ in the definition of $g$ makes this less than $2^{-n}$, so nothing is uncovered. Using the entire space also works.

### Two uses of the same cover

On $m$ coordinates replace each raw column by a nearby subspace vector. Wire its input to the at most $a$ residual positions. Broadcasting the sum of the subspace vectors for active inputs now recovers these $m$ answers exactly. On the remaining coordinates approximate the final aggregate once, to radius $e$, by a second cover. Transmit its index. The second step uses no direct wires.

> The order of operations matters. Approximate individual columns before addition where direct wires can repair them. Approximate the sum after addition where errors are allowed.

<!-- page -->

## 5.1. Why the two budgets add

The extra cost over the volume lower bound in §5 is at most $3\log(q+1)+2$ bits. The crucial combinatorial inequality is

$$
V(q,a+e)\le\sum_{m=0}^q V(m,a)\,V(q-m,e).
$$

Cut a word after its $a$th one. Cut at the start if $a=0$, or at the end if there are too few ones. Its prefix and suffix satisfy the two budgets. Thus some term is at least the left side divided by $q+1$. Use that cut length for the protocol in §5. Each covering overhead is at most $\log(q+1)+1$. This proves the finite gap bound.

### The asymptotic law

Take $L$ independent complete lists on groups of size $q$, with $d=Lq$, $q\to\infty$. Allow $a/q\to\rho$ and $e/d\to\delta$. Readers may be wired across groups. The optimal broadcast rate, under either the worst-case allowance $e$ or an expected allowance $e$, is

$$
\boxed{\displaystyle\lim B/d=R(\rho+\delta).}
$$

Indeed $k=L$ flips suffice for all displacements, giving the mean converse directly. For the upper bound assign $\lfloor e/L\rfloor$ tolerated errors per group. Use §5 and $\log V(q,r)=q(1-R(r/q))+O(\log(q+1))$. For $r\le q/2$ the binomial term at $r$ is within a factor $q+1$ of $2^{q h_2(r/q)}$ by examining the mode at bias $r/q$. For larger radii at least half the cube is covered.

### How fast does success disappear?

If $b/d\to\beta$ and $p$ is the best probability of at most $e$ errors under uniform inputs, then

$$
\lim -d^{-1}\log p=[R(\rho+\delta)-\beta]_+ .
$$

Section 4 proves one inequality. Keeping the most frequent messages of the worst-case protocol as in §2.1 proves the other. A zero exponent at the boundary does not specify the limiting probability.

*Notes.* This settles the joint interior left open in §11.1 of Who needs to see which inputs? The next section checks that the same result applies to the exact family used there.

<!-- page -->

## 6. The original matched family

The previous note hid complete lists inside a pair of tasks with identical low-order views. It is worth checking exactly what survives this extra structure.

Partition $d$ rows into $L=\lceil d/q\rceil$ groups of length $q=\lceil\log d\rceil$, with a possibly shorter final group. Write $P_g z$ for insertion of a $q$-word into group $g$, truncating any excess. Use labels $h_j$ from §4.1, now for $d$ rows. Put $c(u)_j=w_j\oplus\langle h_j,u\rangle$ for a fixed offset $w$. The two column lists are

$$
A_{g,z,u}=c(u),\qquad B_{g,z,u}=c(u)\oplus P_g z .
$$

There is an independent raw bit at every index. Both tasks also have a private unit column per row. By balance in $u$, every view through order $t$ agrees. Choose $w$ so every $c(u)$ has weight greater than $q$. At most $2^r V(d,q)<2^d$ offsets are forbidden for large $d$.

### Converse and construction

The easy task needs at most $r+1$ public bits, since $c(u)$ lies in a span of that dimension. On the hard task select one column with $u=0$ per group, choosing $z$ to realize any desired vector. For odd $L$ add a column with $z=u=0$ to cancel the extra $w$. Identical columns selected twice cancel. This costs at most $k=L+1$ flips.

For the protocol, send the easy component separately. On the remaining grouped columns apply §5, treating repetitions as distinct raw inputs with identical routing. Send the final partial group exactly and wire each private unit directly. Here $a\ge1$ and the extra expense $r+1+q$ is $o(d)$. Assign $\lfloor e/L\rfloor$ errors per full group. Since $ak/d\to\rho$ for $a/q\to\rho$, both the rate and the success exponent of §5.1 follow unchanged.

> The law survives an added linear computation if its broadcast cost is negligible and the perturbations can still range over the whole answer space using the same asymptotic number of flips.

*Notes.* At zero fan-out no raw bit is visible. For any onto linear map the answer is uniform, so the rate is $R(\delta)$ directly by the entropy bound and aggregate covering. This also handles sequences where the cap sometimes vanishes.

<!-- page -->

## 6.1. The cost of insisting on linear messages

Keep the same tasks and an expected allowance of $\delta d$ errors. Constrain the broadcast to binary linear functions, leaving local decoders arbitrary. For $0\le\delta<1/2$ the sharp limiting rate is

$$
\boxed{\displaystyle(1-2\delta)\, R\left(\frac{\rho}{1-2\delta}\right).}
$$

At $\delta\ge1/2$ constants suffice. The gap from $R(\rho+\delta)$ is strict when $\delta>0$ and $\rho+\delta<1/2$.

**Proof.** Given linear observations of a uniform input, a target parity lies in their row span or is conditionally fair on every fiber. In the latter case every answer errs half the time. Thus at least $d'\ge(1-2\delta)d$ rows can be answered exactly. In fact for a specified retained row set $J$ the optimal linear cost is

$$
\min_{C}\operatorname{rank}(A_J-C),\qquad
\text{every column of } C\text{ has weight at most }a ,
$$

where $A$ is the task matrix. The locally available terms supply $C$. The rest lie in the broadcast span. Conversely route the terms of $C$ and transmit a basis of the remainder.

Project the displacement argument onto the retained rows. It gives $b\ge d'R(ak/d')$, increasing weakly in $d'$. For achievability keep $\lceil(1-2\delta)q\rceil$ rows per full group, code them exactly by the linear part of §5 and guess constants on the rest. Treat any partial group exactly.

<!-- figure rates -->

*Figure 2.* At direct fan-out fraction $\rho=0.10$, the optimal mean-error rates separate. The linear rate mixes the points $\rho/(1-2\delta)$ and $1/2$ on the entropy curve with weights $1-2\delta$ and $2\delta$. Their mean is $\rho+\delta$, giving the strict gap by convexity.

<!-- page -->

## 7. Unequal groups and shared budgets

Suppose groups $g$ are complete lists of lengths $q_g$. Inputs originating in group $g$ may each feed $a_g$ readers anywhere. Let $e_g$ be the expected number of mistakes made on the outputs of group $g$.

**Theorem.** Even with arbitrary cross-group wiring and a single joint broadcast,

$$
b\ge\sum_g q_g R\big((a_g+e_g)/q_g\big).
$$

For prescribed upper allowances $e_g$, separate protocols attain this within $O(\sum_g\log(q_g+1))$. Use §5 with $\lfloor e_g\rfloor$ and the binomial estimate. Rounding one error changes the entropy cost by at most $O(\log(q_g+1))$.

### Making the converse add up

Write $p_g=(a_g+e_g)/q_g$ and process groups in decreasing order of $p_g$. Draw a uniform input $X$ and independent uniform displacements $Z_g$. Flip the indexed column in each group, including the dummy if needed. Let $M$ be the message on the final input. Denote by $c_{gj}$ the expected number of group $g$ readers wired to the selected column of group $j$. Then $\sum_g c_{gj}\le a_j$.

Given $X,M$ and earlier displacements, evaluate the forced decoder at the input with just the earlier changes. Its group $g$ prediction, XORed with the original group answer, estimates $Z_g$ with at most $e_g+\sum_{j\ge g}c_{gj}$ expected mistakes. Put $h=1-R$. The entropy chain rule and the same binary estimation bound as in §4 bound $H(Z\mid X,M)$ by

$$
\sum_g q_g h\left((e_g+\sum_{j\ge g}c_{gj})/q_g\right).
$$

Take tangents at $p_g$ with slopes $s_g$ nonnegative and nondecreasing. The excess over $\sum_g q_g h(p_g)$ is at most

$$
\sum_j\sum_{g\le j}s_g c_{gj}-\sum_g s_g a_g\le0 .
$$

At zero use tangents at $p_g+\eta$ throughout and let $\eta\downarrow0$. Finally $b\ge I(Z;M\mid X)$ gives the theorem.

*Notes.* For a single total error budget, equalize the ratios by adding errors to the smallest $(a_g+e_g)/q_g$ first, stopping at $1/2$. Convexity or the common marginal derivative proves optimality of this allocation for the leading term.

<!-- page -->

<!-- part III   /   FINITE OBSTRUCTIONS -->

## 8. A perfect volume bound can be wrong

At finite size the two resources can behave differently. Take one complete list with $q=2t+1$ rows and $a+e=t$. Exactly half the cube lies in a ball of radius $t$, so the volume bound asks for one bit.

**Theorem.** For worst-case error the exact cost is one bit if $a=0$ or $e=0$, and two bits if both are positive.

On either axis use the repetition code $\{0^q,1^q\}$ as the cover in §5. For the interior, two bits suffice by using that code once on $2a+1$ exact coordinates and once on $2e$ lossy coordinates.

### Why a single bit fails

Suppose one bit works. Fix any input $x$. Every target can be reached by changing at most one input. The balls of radius $t$ about $D_0(x)$ and $D_1(x)$ must therefore partition the cube. Their centers are complements, since balls at distance at most $2t$ intersect.

Fix one message $m$. For every $x$ let $r(x)=F(x)\oplus D_m(x)$, identifying words with supports. Let $\mathcal F$ be the family of all size-$e$ supports $r(x)$ over all inputs. It has two properties.

**Every $t$-set contains a member.** For a given $t$-set $U$ flip the input indexed by $r(x)\oplus U$. The new target is at distance $t$ from $D_m(x)$ and $t+1$ from the other center. The new message must be $m$. All $a$ available changes of local answers must correct positions of $U$, leaving exactly $e$ errors there.

**Every $(a+2e)$-set $S$ has a fixed core.** Choose a member $E\subseteq S$ of $\mathcal F$ using the first property and start at an input realizing it. Flip the column $S$. The target is now displaced by $S\setminus E$ from the forced center, again at distance $t$. All $a$ readers wired to that column must lie in $S\setminus E$. These same readers must avoid every such $E$. Hence all members inside $S$ lie on a common set $C$ of $2e$ points. Conversely every $e$-subset of $C$ is a member. Add the $a$ excluded readers and apply the first property.

<!-- page -->

## 8.1. Incompatible restrictions

Keep $S$ and its core $C$ from §8. Write $A=S\setminus C$ for the $a$ excluded readers. Choose $z$ outside $S$, possible because $q-|S|=a+1$. We use $a,e\ge1$.

First replace one point of $A$ by $z$. All $e$-subsets of $C$ remain members of $\mathcal F$, so their union forces that same core $C$. In particular no set consisting of $z$ and $e-1$ points of $C$ can belong to the family.

Now return to $S$ and replace one point $c$ of $C$ by $z$. All $2e-1$ remaining core points still occur in old members, since $2e-1\ge e$. No point of $A$ can enter the new core. It would form a member with $e-1$ remaining core points, forbidden inside the original $S$. Thus $z$ must complete the core, requiring exactly a member we just ruled out.

This contradiction proves the theorem. For the smallest instance $a=e=1$, $q=5$, the family is just a set of marked positions. Every pair must meet it, yet every triple must contain exactly two marks.

### What the example tells us

At the endpoints a radius-$t$ cover supplies a valid one-bit protocol. In the interior, every translated view of a hypothetical protocol would still supply a perfect cover. The obstruction comes from using the same physical wiring at all translated inputs.

| Complete list on five outputs | Direct cap | Worst errors | Minimum bits |
|---|---:|---:|---:|
| Only direct repair | 2 | 0 | 1 |
| Both resources | 1 | 1 | 2 |
| Only aggregate loss | 0 | 2 | 1 |

> Identical one-step volumes can conceal inconsistent choices of which readers must respond to the same raw bit. An asymptotic rate can be exact even when the volume bound misses every finite member of an infinite family.

*Notes.* The argument uses fixed routing. If the sender were allowed to reassign wires for each input without paying for that information, the two uses of a column in the proof would no longer have to agree.

<!-- page -->

## 9. What local observations can certify

Here is a way to carry the first distinguishing view of §3 into other communication models. Choose any smallest distinguishing row set of size $m$. Both tasks realize a full parity class on these rows by one flip. A radius-$r$ ball meets at most

$$
P(m,r)=\max_{\sigma\in\{0,1\}}
\sum_{\substack{0\le j\le\min(m,r)\\j\equiv\sigma\pmod2}}\binom mj
$$

members of that class. For a protocol with fan-out $a$ the probability of at most $e$ errors in the entire answer is therefore bounded by

$$
p\le\min\{1,2^{b-m+1} P(m,a+e)\}.
$$

Use the uniform translate in §4 and count within the projected parity class. For mean error $E$, the translated target on those rows has conditional entropy $m-1$ given the original input. The same entropy proof yields $b\ge mR((a+E)/m)-1$.

### A certificate requiring only one easy task

If two tasks agree through order $t$ and one has a protocol beating these bounds for every feasible $m>t$, there can be no distinguishing view. They are the same matrix up to a single input permutation. It suffices to test $m=t+1$ for the mean inequality by monotonicity. For the probability inequality, $P(m+1,r)\le 2P(m,r)$ by splitting on one coordinate, so again the first size suffices.

For example, take $t=15$, fan-out one and exact recovery. A ten-bit protocol on one side certifies global identity. At eleven bits there is an ambiguity, realized by the odd list in §3, since $15-\log16=11$.

### A diagnostic for finite data

A violation is informative only under the stated observation contract. Estimates of joint output frequencies under fair inputs cannot replace the view of the restricted matrix. Every onto linear task in this note has exactly the same fair output law at a given dimension.

*Notes.* The results so far concern linear tasks and unrestricted protocols. Next we drop linearity of the task, study near independence on faces and seek local predictors without any message.

<!-- page -->

<!-- part IV   /   STABILITY -->

## 10. When near independence is enough

Use uniform inputs on the full Boolean cube. A face fixes any subset of bits and leaves the rest fair and independent. Let $\Delta$ be the maximum, over faces and pairs of output bits, of the total variation distance between their joint law and the product of their marginals. Write outputs as signs $f\in\{-1,1\}$. The influence $I_i(f)$ is the probability that flipping input $i$ changes $f$, and $I(f)=\sum_i I_i(f)$.

**Stability theorem.** For any integer $k\ge2$, if $\Delta<2^{-600k}$, there are predictors on pairwise disjoint input sets with individual error at most

$$
\frac{I(f)}{2}\left(\frac{1}{k+1}+2^{-k}\right).
$$

Thus the error is $O(I(f)/\log(1/\Delta))$ with no dimension factor. Constant predictors are allowed. If each bound is below the corresponding minority probability, the resulting predictors are nonconstant and the joint map is onto. The numerical constant 600 is conservative.

### Which inputs should a predictor keep?

On input signs, write $f(x)=\sum_S\widehat f(S)\prod_{j\in S}x_j$. These products form an orthonormal basis by independence, so squared coefficients sum to one. Take $a=D_i f=(f_{i=1}-f_{i=-1})/2$. Let $P$ be its projection onto Fourier degrees through $k-1$, and put $W_i(f)=\|P\|_2^2$. This counts precisely the squared coefficients of $f$ of degree at most $k$ involving $i$. Retain $i$ for $f$ if $W_i(f)>2^{-9k}$.

For a multilinear polynomial of degree at most $r$, $\|P\|_4\le3^{r/2}\|P\|_2$. Indeed write $P=U+xV$ in the last sign. Its fourth moment is at most

$$
\|U\|_4^4+6\|U\|_4^2\|V\|_4^2+\|V\|_4^4.
$$

Induct on the number of variables, using degrees $r,r-1$ for $U,V$. This gives at most $3^{2r}(\|U\|_2^2+\|V\|_2^2)^2$, as required. The constant case is immediate.

*Notes.* All norms in the proof are under independent fair signs unless another law is specified. The fourth-moment estimate is the familiar low-degree hypercontractive bound.

<!-- page -->

## 11. A shared input leaves a detectable signal

Since $a$ is zero or a sign, Hölder's inequality gives

$$
W_i(f)=\mathbb E[Pa]\le3^{(k-1)/2}\sqrt{W_i(f)}\,I_i(f)^{3/4}.
$$

On a discarded input, using $W_i(f)\le 3^{k-1} I_i(f)^{3/2}$, $W_i(f)=W_i(f)^{1/3} W_i(f)^{2/3}\le2^{-k}I_i(f)$. Summing bounds the discarded mass through degree $k$. Higher degrees have mass at most $I(f)/(k+1)$, since $I(f)=\sum_S|S|\widehat f(S)^2$ by expanding the derivatives. Conditional expectation given the retained bits therefore loses at most $I(f)(2^{-k}+1/(k+1))$ in squared norm. For conditional mean $m$, optimal sign error is $(1-|m|)/2\le(1-m^2)/2$. This proves the error bound.

### Could two readers keep the same input?

Suppose $f,g$ both retain $i$. Write $a=D_i f$, $b=D_i g$ and extend them multilinearly. At a vector $x$ of input means their values are expectations under the corresponding product law. At every ternary point $x\in\{-1,0,1\}^{D-1}$ we have

$$
|a(x)b(x)|\le4\Delta.
$$

Indeed, with other means $x$, the covariance of $f,g$ at fair $i$ minus the average of the two covariances at fixed $i$ is $a(x)b(x)$. Each sign covariance has magnitude at most $2\Delta$ by the four-cell probability table.

Let $U,V$ be independent uniform sign vectors. Put $\rho=2^{-12}$, $x_t=\rho((1-t)U+tV)$, $A_t=a(x_t)$ and $B_t=b(x_t)$. The functions are bounded by one on this segment. By independence at opposite ends and orthogonality,

$$
\mathbb E|A_0 B_1|\ge \mathbb E A_0^2\,\mathbb E B_1^2
\ge\rho^{4(k-1)} W_i(f)W_i(g)\ge2^{-66k}.
$$

The next step brings these two endpoint signals to a common bias. Then a second interpolation brings the common bias back to genuine faces.

<!-- page -->

## 12. Interpolating the two derivatives

Truncate $a,b$ at total degree $L=32k$, giving $A'_t,B'_t$ on the segment. For every fixed $t$, coordinates of $x_t$ are independent, centered and bounded by $\rho$. Thus distinct multilinear monomials are orthogonal. Each discarded tail has norm at most $\rho^{L+1}$ by Parseval. Each retained part has norm at most one. Consequently for all $s,t$,

$$
\mathbb E|A_t B_s-A'_t B'_s|\le 2\rho^{L+1}.
$$

Take the grid $T=\{j/(2L):0\le j\le2L\}$. Interpolating a polynomial of degree at most $L$ at either endpoint from any $L+1$ grid points uses coefficients whose absolute values sum to at most

$$
\sum_{j=0}^L \frac{(2L)^L}{j!(L-j)!}
=\frac{(4L)^L}{L!}\le16^L.
$$

Indeed, in the Lagrange formula each numerator factor has magnitude at most one. The ordered grid gaps in each denominator are at least the corresponding multiples of $1/(2L)$. The last inequality uses $L!\ge(L/e)^L$.

For each draw of $U,V$, at least $L+1$ points have $|A'_t|\ge16^{-L}|A'_0|$. Otherwise interpolate from $L+1$ smaller values. Likewise at least $L+1$ points have $|B'_t|\ge16^{-L}|B'_1|$. The two sets intersect. Summing over the grid before taking expectations yields

$$
\sum_{t\in T}\mathbb E|A_tB_t|
\ge16^{-2L}2^{-66k}-2(2L+2)\rho^{L+1}\ge2^{-323k}.
$$

Some fixed $t$ therefore satisfies $\mathbb E|A_tB_t|\ge2^{-330k}$. If arbitrary product laws were available as tests, the covariance argument would already suffice. To use only fair faces, we must still account for the fact that the product of two multilinear functions is quadratic in each coordinate.

<!-- page -->

## 13. From arbitrary biases to fair faces

Fix the $t$ just found and set $x=x_t$. Let $\xi$ be a fresh vector of independent fair signs. Consider the polynomial

$$
Q(\lambda)=\mathbb E\left[\operatorname{sgn}(a(x)b(x))\,
a(x+\sqrt\lambda\,\xi)b(x+\sqrt\lambda\,\xi)\right].
$$

Here $Q(0)\ge2^{-330k}$. For $\rho\le\lambda\le2\rho$, conditional on $x$, replace each perturbed coordinate by an independent ternary variable with mean $x_j$ and second moment $x_j^2+\lambda$. This is possible since $|x_j|\le x_j^2+\lambda\le1$. The two moments preserve the expectation. Hence $|Q(\lambda)|\le4\Delta$ on this interval.

To bound its coefficients, expand each factor in the fresh signs. Only matching sets $J$ survive, with factors $\lambda^{|J|}\partial_J a(x)\partial_J b(x)$, where $\partial_J$ differentiates once in each listed variable. Orthogonality as in §12 gives

$$
\sum_{|J|=m}\mathbb E(\partial_J a(x))^2
\le\sum_{|S|\ge m}\widehat a(S)^2\binom{|S|}{m}\rho^{2(|S|-m)}
\le 2^m.
$$

Use $\binom{|S|}{m}\le2^{|S|}$ and $2\rho^2\le1$. Cauchy–Schwarz with the same bound for $b$ gives coefficient magnitude at most $2^m$. Truncating at $M=64k$ costs at most $2(4\rho)^{M+1}$ on the interval.

Interpolate this truncation at zero from $M+1$ equally spaced points of $[\rho,2\rho]$. The same Lagrange estimate applies, now with numerator factors at most $2\rho$ and spacing $\rho/M$. Thus

$$
2^{-330k}\le Q(0)\le16^M\big(4\Delta+2(4\rho)^{M+1}\big).
$$

This forces $\Delta\ge2^{-600k}$, contradicting the hypothesis. The retained input sets are pairwise disjoint, completing the proof.

<!-- page -->

## 14. Sharpness and an active test

Use $n$ disjoint blocks of $h\ge2$ bits. Output the parity of the number of all-zero blocks and the parity of the number of all-one blocks. Each output has influence $I=nh2^{1-h}$. Under any product law the two indicators within a block have disjoint events with probability product at most $4^{-h}$. Replacing their joint laws by independent copies one block at a time gives

$$
2\cdot4^{-h}\le\Delta\le2n4^{-h}.
$$

The lower bound leaves one block fair and fixes the rest. A predictor missing bits in $r$ blocks has optimal error $(1-(1-2^{1-h})^r)/2$. Indeed conditional parity bias factors over blocks. A complete block contributes absolute bias one. In an incomplete block the conditional event probability is at most half, so the expected absolute bias is $1-2^{1-h}$.

One of two disjoint predictors misses bits in at least $n/2$ blocks. For $2\le n\le2^h$ its error is at least $(1-e^{-n2^{-h}})/2$, of order $I/\log(1/\Delta)$ as $h$ grows. Taking $n$ near $2^h/h$ even keeps $I$ bounded. This shows sharpness for the statistical test alone.

### A one-sided test using direct queries

For two outputs let $\alpha_i,\beta_i$ be their influences at input $i$. Give each input to its more sensitive reader. Refreshing omitted bits one at a time changes the corresponding answer with probability half the influence per step. By a union bound the optimal sum of errors satisfies $E_*\le\tfrac12\sum_i\min(\alpha_i,\beta_i)$.

Choose $i$ uniformly. Test the first output on a random edge in direction $i$. If it changes, test both outputs on independent fresh edges in direction $i$ until either changes. Reject if the second changes, including a tie. The conditional rejection probability given $i$ is

$$
\frac{\alpha_i\beta_i}{\alpha_i+\beta_i-\alpha_i\beta_i}\ge\tfrac12\min(\alpha_i,\beta_i),
$$

with $0/0=0$. Expected repeat pairs per trial are at most one. A rejection certifies shared dependence. If $E_*\ge\delta$, averaging gives rejection probability at least $\delta/D$ per trial, so $O(D/\delta)$ expected queries suffice for constant power.
<!-- page -->

## 14.1. A different oracle changes the price

Test whether two Boolean functions have disjoint essential inputs, against optimal summed uniform prediction error $E_*\ge\delta$ for disjoint predictors. Require success probability at least two thirds. Consider an oracle returning independent **Fourier samples**. Choose an output sign $f$ and receive a subset $A$ with probability $\widehat f(A)^2$. This is a sampling model. We do not count the cost of producing these samples.

**Theorem.** The sample complexity is $\Theta(\sqrt D/\delta)$ for sufficiently large $D$, $0<\delta\le1/4$ and $\log_2(1/\delta)\le D/8$.

Draw $n$ samples per side. Reject if any cross-pair intersects. This certifies a shared input. To see why the test has power, make a bipartite network with Fourier subsets on each side. Source and sink capacities are their probabilities. Connect intersecting subsets across sides by arcs of capacity three.

A minimum cut pays exactly the least deleted weight needed to remove all cross-intersections. Indeed deleted vertices on the left go to the sink side, those on the right to the source side. Assign each retained union to its reader. The squared projection loss is at most the deleted mass by orthogonality. Thus the max-flow value $\tau$ is at least $2E_*$ by §11's sign error inequality.

For analysis, mark each flow arc by a shared input. Given a sampled vertex, select an incident arc with probability its flow divided by the vertex weight, leaving leftover probability unmarked. Perform this independently. Both sides now have identical label masses $p_i$ summing to $\tau$.

Let $C$ count cross-pairs with equal nonempty labels. Then

$$
\mu=\mathbb E C=n^2\sum_i p_i^2\ge n^2\tau^2/D,
\qquad
\operatorname{Var} C\le\mu+2n^3\sum_i p_i^3\le\mu+2\mu^{3/2}.
$$

Only pairs of comparisons sharing a sample contribute covariance. Matching three labels has probability $\sum_i p_i^3$. Taking $n=\lceil8\sqrt D/\delta\rceil$ makes $\Pr(C=0)<1/3$ by Chebyshev. The test needs no flow computation.

<!-- page -->

## 14.2. Two matching lower bounds

Let $p=2^{-h}\in[2\delta,4\delta]$. A private gate is active when its $h$ fair bits are all one. In both constructions take $m$ a power of two of order $D$ with $2m+2h+2\log_2 m\le D$, possible in the stated regime. Pad with unused inputs.

### Fourier samples

Each reader has an independent private gate and a private uniform address selecting one of $m$ positions. While inactive it returns $+1$. When active it copies the sign of a data bit at its addressed position in a hidden list. The lists have distinct entries within each list, selected from $2m$ data bits. They are either disjoint or identical, uniformly chosen subject to that condition.

In the identical case, even granting both predictors all gate and address bits, every data bit is missing from at least one reader. When active and selecting that bit, the affected reader guesses a fair sign. Thus $E_*\ge p/2$.

A Fourier sample contains a data index with probability $p$, uniform within the list. Indeed the multiplier for each data sign is a gate-and-address point indicator. Its squared Fourier mass is $p/m$, spread equally over all private subsets. All other terms involve private bits only.

Pre-draw $n$ samples per side, enough for any adaptive test of $n$ calls. Couple the two cases using the same private samples and position draws. Until a cross-list position collision, the exposed data labels in either case are uniformly distinct for distinct exposed positions. The probability of such a collision is at most $n^2p^2/m$. Distinguishing needs at least $1/3$ total variation, proving the lower bound.

### A hidden-edge oracle

Now a query specifies a direction. It returns only the two flip indicators at a fresh unseen uniform edge. The first function takes parity of the first half of the data. The second takes parity of the second half when active and is constant otherwise. Replace one random wire of that second parity by a random wire of the first. Then $E_*\ge p/2$.

Gate responses still have the same law. Couple to the disjoint transcript. A difference requires probing one of the two hidden wires while active. Its probability in $n$ calls is at most $np/m$. This proves $\Omega(D/\delta)$ for this oracle, matching §14 after capping work by Markov's inequality.

<!-- page -->

## 14.3. Both tests can fail at low influence

Give each reader a private address of $s=2h$ bits, $h\ge3$. Addresses of weight divisible by three are active. Give each active address its own pool of $n=2^h$ fresh blocks as in §14. At an active address each reader returns its respective parity in that pool. At other addresses return zero for weight $1$ modulo three and one for weight $2$ modulo three. XOR $J$ independent copies for each output.

**Statistical test.** Condition on the addresses. Each marginal depends only on its own address. The answers are independent for different active addresses or a constant answer. On agreement §14 bounds TV by $2^{1-h}$ even for product biases. Independence of addresses and successive replacement across copies bound TV by $J2^{1-h}$.

**Update test.** A literal asks that one bit take a specified value. A minimal edit changes an inclusion-minimal set of inputs achieving it. For a changed literal it touches only one copy, since any one toggled summand suffices. If it uses data, its final address must be active and within one flip of the initial one. Otherwise the address interval spans at least three consecutive weights, offering both constant answers without editing data. Thus if the two addresses in each copy differ by more than one, each minimal literal edit preserves the other output. Any interval to the opposite answer then contains both neighbors by minimizing each literal inside it. Each neighbor is attainable using private address edits alone. Hence all goals pass in the sense of §15. Bad starts have fraction at most $J(1+s)2^{-s}$.

**Prediction.** Give both predictors all addresses. For one reader let $u$ be the fraction of blocks missing at least one input across all pools in a copy. The expected absolute conditional sign bias is at most $1-(1-e^{-2})u/4$. Indeed active addresses have probability at least $1/4$ by varying the last two bits, and §14 bounds bias with $r$ incomplete blocks by $e^{-2r/n}\le1-(1-e^{-2})r/n$.

Each block has shared inputs. The two fractions sum to at least one per copy. Biases multiply. Thus one error is at least $(1-e^{-J(1-e^{-2})/8})/2$. At $J=8$ this exceeds $1/4$, yet each total influence is at most $J(s+2h)$ by conditioning on the addresses. Both tests can therefore fail at the logarithmic influence scale.


<!-- page -->

## 14.4. Two refinements of the example

### Bounded total influence

Give each final output in §14.3 a private gate of $\ell=\lceil\log h\rceil$ bits. When they are all one, return the old bit. Otherwise return zero. Put $p=2^{-\ell}$. The statistical bound is preserved by independent local processing. The same bound on the fraction of bad starts holds. Any minimal edit involving data must end with the gate open, and a shorter address edit reaching the desired constant would still work with that gate open. Both answers can be reached using private inputs.

Total influence is now at most $p[J(s+2h)+2\ell]$. Each original influence is multiplied by $p$ and each gate input has influence at most $2p$. Conditional on a reader's gate being active the old lower bound for its assigned data still applies. Thus with $J=8$ and $s=2h$ the worse error is at least $p/4$.

> Even when every product-law discrepancy and the fraction of bad starts are exponentially small in $h$, bounded total influence permits errors of order $1/h$. This matches the logarithmic dependence in §10 up to constants.

### Fewer raw inputs

Without the final gates keep $J=8$ and set $s=h+\lceil\log h\rceil$. The proof of §14.3 only requires $s\ge2$. Both discrepancies are $O(2^{-h})$ and one error exceeds $1/4$. The total input count is at most $J(2s+2^s h2^h)=O(h^2 4^h)$. This is already below the cubic dependence on inverse tolerance in the earlier note.

There is a second route that saves another logarithmic factor in the dimension. It uses a stronger bound on dependence across independent pairs of observations. It gives up the small influence guarantee.

*Notes.* For two output bits, a literal request offers two destinations. An interval from a start to a new output consists of all subsets of the changed input positions. Sections 15 and following give the general formalism for these tests.

<!-- page -->

## 14.5. Tensorizing the statistical test

Consider a block of $3h$ inputs, $h\ge2$. Two readers share a word $U$ and have private words $V,W$, all of length $h$. With $|V|$ denoting weight, compute

$$
\begin{aligned}
A &= \mathbf1\{|V|=1\ \text{or}\ (V=0^h,\ U=0^h)\},\\
B &= \mathbf1\{|W|=1\ \text{or}\ (W=0^h,\ U=1^h)\}.
\end{aligned}
$$

Take the respective parities across $n=4^h$ independent blocks. For any product input law consider the flags of $U=0^h$ and $U=1^h$, of probabilities $p,q$. Their absolute correlation is

$$
\sqrt{\frac{pq}{(1-p)(1-q)}}\le\frac1{2^h-1}.
$$

Indeed $(1-p)/p$ is the sum over nonempty subsets of products of the coordinate odds. The corresponding terms for $(1-q)/q$ are their reciprocals. Cauchy–Schwarz gives the bound. Degenerate inputs follow by continuity of the final probability inequality.

### Why the number of blocks drops out

Each reader sees its own flags through independent private randomness. Integrate that randomness out of each final sign separately. The resulting centered functions of their flag vectors have norms at most one. In each block standardize the flag by subtracting its mean and dividing by its standard deviation. Products of these standardized flags over subsets are an orthonormal basis on each side.

In the covariance expansion only matching nonempty subsets survive by independence across blocks. Each surviving factor is the product of the corresponding block correlations. Its absolute value is at most their maximum. Cauchy–Schwarz on the coefficients bounds the absolute sign covariance by $1/(2^h-1)$. Hence the total variation discrepancy is at most $1/[2(2^h-1)]$, uniformly in $n$ and in all product biases.

*Notes.* This is the binary proof of tensorization of maximal correlation. A sum of individual total variation errors would lose the useful dependence on $h$ in this example.

<!-- page -->

## 14.6. Bounding the required dimension

For §14.5 a bad start requires a block with $V=W=0^h$ and $U$ equal to one of its two extremes. Indeed a minimal edit changing the first parity only needs one block and leaves $W$ alone. From $|V|\ge2$, crossing weight one suffices. From weight one an edit using shared bits can only leave $0^h$ by one flip after clearing $V$. From zero it either leaves $0^h$ by one flip or moves to $0^h$ without changing $V$. Only that last move can toggle the second reader, starting at the opposite extreme with $W=0^h$. The other direction is symmetric. Private edits can always attain either bit, so the reasoning of §14.3 applies.

The bad fraction is at most $2n2^{-3h}=2^{1-h}$. One disjoint predictor misses a shared input in at least $n/2$ blocks. Even given both private words, each incomplete block has expected absolute bias $1-2^{1-2h}$ by conditioning on the private word being zero and using §14. Thus its error is at least $(1-e^{-1})/2$.

### A dimension lower bound from concentration

Let $D_{\min}(\varepsilon)$ be the least dimension with both discrepancies at most $\varepsilon$ but worse disjoint prediction error at least $1/4$ for every assignment. By §14 some direction has both influences at least $1/(2D)$. Its two derivative supports in the $(D-1)$-cube have distance $r$. On the smallest face joining a closest pair, each support contains just its respective endpoint. A different point would lie closer to the opposite endpoint. Thus the product of the two mean derivatives has magnitude $4^{-r}$. Section 11 gives $4^{-r}\le4\varepsilon$.

Distance to the first support is 1-Lipschitz. Each tail at distance $u$ from its mean has probability at most $\exp(-2u^2/(D-1))$ by bounded differences. The two supports have mass at least $1/(2D)$, so one tail at $u=r/2$ has at least that mass. Hence $r^2\le2(D-1)\ln(2D)$. With $l=\log(1/\varepsilon)$ this gives, for small $\varepsilon$,

$$
\boxed{\displaystyle \Omega(l^2/\log l)\ \le D_{\min}(\varepsilon)\le O(l/\varepsilon^2).}
$$

For the upper bound use $h=\lceil\log(2/\varepsilon)\rceil$ in §14.5. Closing this gap remains open.

<!-- page -->

<!-- part V   /   LEGAL STATE SPACES -->

## 15. A local bound can overcount rivals

Let $X,Y$ be finite legal subsets of Boolean cubes and $\pi:X\to Y$ onto. Write $[x,z]$ for the legal words agreeing wherever $x,z$ agree. From $x$, a destination $z$ is minimal in a goal if no other offered word lies in $[x,z]$. A goal $G\subseteq Y$ passes if projecting the minima of $\pi^{-1}G$ gives exactly the minima of $G$ from $a=\pi(x)$.

Suppose two-element goals pass at every start. Call $z$ a lift of $v$ when $\pi(z)=v$. A lift is minimal if no other lift occurs in $[x,z]$. Put $I=[a,v]$ and $C_z=\pi([x,z])$. Then $I\subseteq C_z$. Otherwise descend inside $[x,z]$ to a minimal lift of $v$. It survives against a missing member of $I$, a contradiction.

Each $C_z$ is convex, meaning it contains every interval between its points. Apply the inclusion above to any two points of $[x,z]$, whose interval stays inside it. For a minimal lift, $C_z$ avoids

$$
U_a(v)=\{c\ne v:v\in[a,c]\}.
$$

Indeed a lift of $c$ strictly before $z$ would give an earlier lift of $v$. If some minimal lift has $C_z=I$, call $v$ attained. It then survives every goal where abstractly minimal. Coverage already removes every dominated destination.

Let $k(a,v)$ count the minimal strict convex extensions of $I$ avoiding $U_a(v)$. Each nonattaining minimal lift contains one such extension in its image. Offering $v$ and one new point from each extension detects failure. In particular $k\le1$ forces attainment under pair agreement.

### A further constraint

If $v\in[a,y]$ and $y$ is attained, take a minimal $v$ lift below an attaining $y$ lift. Its image lies inside $[a,y]$. Thus $v$ must also be attained if none of its admissible extensions fits inside that interval.

> Attainment at a more distant destination can rule out a whole collection of apparent obstructions at once.

<!-- page -->

## 16. Arbitrarily many rivals, yet pairs suffice

**Theorem.** For every $m\ge2$ there is a legal space with $\max k(a,v)\ge m$ where passing pairs at all starts guarantees every goal for every onto map.

Represent words by sets. Take $|M|=m$, $N=M\setminus\{r\}$, and fresh bits $p,q$. Put $z=\{p\}$, $d=\{p,q\}$ and

$$
Y=A\cup\{z\}\cup B,\quad A=2^M,\quad B=\{d\cup S:S\subseteq N\}.
$$

At $(\varnothing,z)$ each singleton from $M$ gives a distinct convex extension of $\{\varnothing,z\}$. Any nonempty member of $A$ forces a singleton. Any member of $B$ forces the forbidden $d$. Hence $k(\varnothing,z)=m$.

### Why every target is attained

Take any start label $a$ and a target $v$ in either cube. If $a,v$ agree on a bit freely flippable at $v$, every point of a minimal lift image agrees there too. A disagreement would put the single flip of $v$ in that image by convexity, violating avoidance. Thus extras outside $I$ lie outside $v$'s cube.

If $a$ lies in the opposite cube, an extra can only differ on a fixed bit $r$, with $v\in B$ and $r\notin a$. Every extra then lies in $A$ and forces the same rival $(v\cap N)\cup\{r\}$ on its interval to $v$.

If $a=z$, all extras are in the opposite cube and force its point with ordinary coordinates $v\cap N$ on their interval to $v$. The same argument works for $a,v$ in one cube sharing a bit of $M$, since that bit excludes $z$. Otherwise, for $a,v$ in one cube, $I$ contains its origin, $\varnothing$ or $d$. Any opposite point forces $z$ between itself and this origin. In each case a common rival contradicts pair agreement if no lift attains.

Finally take target $z$. For $a\in A$, use an attaining lift of $d$. A minimal $z$ lift below it excludes all of $B$, since any such point forces $d$ between itself and $z$. This leaves exactly $[a,z]$. From $B$ use $\varnothing$ symmetrically. From $z$ stay put.

<!-- page -->

## 17. Where the local bound is sharp

**Theorem.** Let $Y$ be a finite connected block graph with at least three vertices. For the Boolean encoding below, let $K=\max_{a\ne v}k(a,v)$. The smallest goal size sufficient to certify all goals at all starts, over arbitrary legal Boolean detailed spaces, is $K+1$.

Build the graph from cliques by attaching each new clique at a single existing vertex. This includes trees and complete graphs. Encode a vertex by one block of bits per clique. Within a clique use one unit vector per vertex. A vertex outside that clique records the unit vector of its unique entrance to the clique.

**Interval geometry.** Equivalently the incidence graph with nodes for vertices and cliques is a tree. Between two vertices take the route in this tree, keeping its vertex nodes. They form the unique shortest path in the graph. Every walk between the endpoints contains all these vertices, since inserting clique nodes turns it into a walk in the tree.

That path is precisely the Boolean interval. In any clique the entrance recorded by a path vertex is one of the two endpoint entrances. Conversely a vertex off the route leaves it through a clique node or a vertex node. In the first case it records a third entrance there. In the second it records a different entrance in the first clique off the route, where both endpoints record the same vertex. Both cases violate the Boolean interval condition.

### Counting the rivals

For a path $P=[a,v]$, count all vertices outside $P$ adjacent to a path vertex other than $v$. Each such $b$ gives a convex extension $P\cup\{b\}$ avoiding $U_a(v)$. Indeed the route to $P$ joins at a vertex or through a clique on the path. Any other added point either lies beyond $v$ or forces one of the counted neighbors on its way to $P$. This proves the count is $k(a,v)$.

<!-- figure graph -->

*Figure 3.* The triangle neighbor numbered 3 joins the path before its endpoint. The point $c$ lies beyond $v$, so any interval containing it from $a$ already passes through $v$.

Choose a maximizing path. If $v$ belongs to several cliques, extend it through a clique outside the route. No counted vertex is lost. Continue until $v$ belongs to just one clique. Then $Y\setminus\{v\}$ is convex.

<!-- page -->

## 18. Realizing the rivals simultaneously

Section 15 gives the upper bound. Here $K\ge1$ by taking a vertex with two neighbors. For $K=1$, a detailed chain of nested supports listing all labels once witnesses a pair failure. Start with a vertex and put two of its neighbors next, offering those two as the goal.

Suppose $K\ge2$. Write $b_1,\ldots,b_K$ for the counted vertices from §17. Start at a root $x$ with empty support labeled $a$. Attach $K$ copies $C_i$ of $Y$ at the root, entering each at its $a$. At $b_i$ in $C_i$ attach a second copy $B_i$ entered at its $b_i$.

Each attached copy uses the support of the attachment point plus a fresh entry bit and a fresh coordinate block encoding its vertex relative to its entrance by XOR. Between branches, the interval contains the segments to and from the attachment points. This follows directly because the blocks are disjoint. These segments project to a walk, giving coverage.

Let $c_i,d_i$ be the supports of $v$ in $C_i,B_i$. Delete every such endpoint and insert states labeled $v$ with supports

$$
Z_i=c_i\cup d_{i+1}\cup\{t_i\},\qquad i\pmod K,
$$

where $t_i$ are fresh private bits. Old pairs retain their segments since removing $v$ leaves a convex set. From an old point in a contributing branch to $Z_i$, the interval contains the same segments as to its former endpoint, with that endpoint replaced by $Z_i$. From another branch it includes the route through $x$. Pairs of new states have the same label.

Each old point in $C_i$ reaches $v$ via $Z_i$, and each in $B_i$ via $Z_{i-1}$. The shared entry bit excludes other branches, leaving exactly the original within-copy interval with the endpoint replaced. Reverse these intervals for new starts. Other labels are attained within each copy, and from $x$ via any $C_i$.

Finally $[x,Z_i]$ projects to $P\cup\{b_{i+1}\}$, the union of $P$ with the route via $b_{i+1}$. Offer $v$ with all $K$ rivals. It is abstractly minimal but every lift is eliminated. Every smaller goal passes at every start.
<!-- page -->

## 19. An exact threshold on grids

Let $Y=\{-1,0,1\}^d$, encoded by $00,01,11$ per axis. For $d\ge2$ the universal testing threshold is **$d+1$**.

Intervals are boxes. Any extra point differing on a fixed axis forces a forbidden step from the target. On a varying axis an extra can only overshoot the target, also forbidden, or extend past the start. The latter forces a unit step from the start in that direction. Thus $k\le d$. From zero to $\mathbf{1}$ each negative step gives a distinct minimal extension.

### A construction using seven bits per axis

One bit marks a word as guarded. The two unguarded words $r,t$ have empty and full supports on the other six bits $1,2,a_1,b_1,a_2,b_2$, with labels $0,1$. The guarded words for $j=1,2$ have these remaining supports, labeled $0,-1,0,1$ in order.

$$
q_j=\{j\},\quad u_j=\{j,a_j\},\quad m_j=\{1,2,a_j\},\quad v_j=m_j\cup\{b_j\}.
$$

If either endpoint is guarded, every required label has a guarded representative between them. From $r$ to $u_j$ use $q_j$. From $t$ to any guarded word indexed by $j$ use $v_j$. Between $u_j$ and any positive endpoint use $m_j$ for zero.

Every word can also attain each label while retaining an existing guard. From $q_j$ reach $1$ via $v_{3-j}$ to avoid both negative words. Stay put for the current label. For other changes keep the same index, using $m_j$ for zero. Unguarded starts use $r,t$ or $u_1$.

Take all tuples with at least one guard, plus $r^d$. Coverage survives by keeping a guard wherever either endpoint has one. Every other start attains every target coordinatewise. The root attains any target except $\mathbf{1}$ by guarding negative coordinates with $u_1$, or one zero with $q_1$ if needed.

Every lift of $\mathbf{1}$ has a guarded axis $i$, so its interval from the root contains a lift of $-e_i$. With only axis $i$ guarded, every extra is negative exactly there. The $d$ such sets are disjoint. Hence the smallest failing goal needs $d$ rivals alongside $\mathbf{1}$.

**Longer chains.** Extend any axis down to $-h$ by appending $h-1$ fresh bits. For labels $-s$, $2\le s\le h$, use $u_j$ with the first $s-1$ bits appended. All older words leave them zero. The nested prefixes supply all intermediate negatives and introduce no extras on the chosen intervals.
<!-- page -->

## 20. Products of block graphs

For a Cartesian product of connected block graphs with at least three vertices each, encode each factor as in §17 and concatenate the blocks. Write $K_i$ for its individual maximum. The exact universal threshold is

$$
1+\sum_i K_i .
$$

Every nonempty convex set is a product of convex sets. Intervals are products, so a convex set contains all coordinate mixtures of its points. A minimal strict admissible extension grows in just one factor, since otherwise one can undo the growth in another. Growing past the target in one factor is forbidden by pairing that point with target coordinates elsewhere. Thus the counts $k$ add, giving the upper bound.

### A sufficient construction for one factor

Choose $a,v,P=[a,v]$ maximizing $k$ with terminal $v$ as in §17. We will construct an alphabet with a guard bit and an unguarded root $r$ labeled $a$. Require coverage, with guarded representatives of all required labels whenever either endpoint is guarded. Each word must reach every label by an interval with no extras, keeping its guard if already guarded. Descending inside such an interval gives attainment.

For $y\ne v$ require a guarded endpoint whose interval from $r$ projects to $[a,y]$, even for $y=a$. Every guarded lift of $v$ must expose a guarded representative of a counted rival before it. For each rival $b$, require one such interval projecting to exactly $P\cup\{b\}$.

### Why this suffices

As in §19 retain all tuples with some guard, plus the root tuple. Any interval with a guarded endpoint admits simultaneous coverage by keeping a guard on that axis. Every nonroot start attains all targets. The root attains every target except the tuple of chosen terminals by guarding one differing axis.

Each guarded lift of that last tuple exposes a rival on one axis with all other labels at their starts. Conversely, choose a lift with just one guard and its single specified rival. On all other axes take attaining unguarded lifts of the terminals. Its extras have that specific rival on the chosen axis and path labels elsewhere. These sets are disjoint over all choices of axis and rival. Thus exactly $\sum_i K_i$ competing labels are needed.

<!-- page -->

## 20.1. Building the guarded alphabet

Start with §18, running the construction with two copies of the same rival if $K=1$. Give every word except the root a guard. Cross-branch routes still cover their paths without using $r$, since each branch has its own guarded entrance labeled $a$.

Call the states in the original copies $C_i,B_i$ other than their deleted endpoints ordinary. At every ordinary $x$, attach a copy $D_x$ at its label, then a copy $F_x$ at the state labeled $a$ in $D_x$. Use fresh entry bits and relative encodings as in §18. In each new copy replace its $v$ endpoint by the union of its support with $d_{i+1}$ and a fresh private bit, where $x$ belongs to branch $i$.

The argument of §18 still applies. Each replacement joins two distinct branches. From either branch the interval includes the route to the deleted endpoint, with its last point replaced. From a different branch use a route through the entrances. Within the copy the entry bit excludes the other branch, giving attainment. From $r$, a copy $C_i$ gives the required guarded endpoints for $y\ne v$. The detour via $d_{i+1}$ always includes a rival. The original single-rival intervals remain unchanged.

### One more attachment

Call all the merged endpoints $z$, including the original $Z_i$. At each $z$ attach $D_z,F_z$ by the same rule, this time retaining both copies whole. Their new lifts of $v$ already have $z$ before them from $r$. Hence their intervals expose a rival as well.

All attached copies preserve coverage since any interval connecting a new copy to an earlier point includes the segments through its attachment. A pair within one new copy uses its own interval. New starts attain all labels there. Old intervals retain their earlier projections because every added word requires a fresh entry or private bit.

This supplies the guarded part of the alphabet. It remains to add unguarded words that give a clean route from $r$ to $v$ without damaging coverage.

<!-- page -->

## 20.2. Adding the unguarded path

For each $w\in P\setminus\{a\}$ introduce an unguarded word $t_w$ labeled $w$. Turn on all bits originally reserved for the copies $C_i,B_i$, excluding the guard. In the fresh blocks of each pair $D_x,F_x$, including those attached to merged endpoints, set the local bits to the support of the unreplaced $F_x(w)$. In other words record the route to $D_x(a)$ and then to $F_x(w)$, ignoring the support inherited from $x$. For $w=v$ also switch on the private bits of all replacements of the $F_x(v)$ endpoints.

These supports are strictly nested along $P$. The $D_x$ bits are constant and the $F_x$ coordinates record the route from $a$. Thus the unguarded words alone give an exact path. No $t_w$ enters an earlier interval from $r$, since no earlier word uses the fresh entries of all the attachments. Guarded pairs exclude unguarded words automatically.

### Checking the mixed intervals

From an ordinary or merged point $x$ to $t_w$, the interval includes the guarded route via $D_x(a)$ to $F_x(w)$. The same holds starting inside $D_x$, while a point of $F_x$ can use the route there directly. Indeed the inherited coordinates can remain fixed at the starting values, and the local blocks of $t_w$ specify exactly the indicated endpoints. If the last endpoint was replaced, its extra detour bits and private bit are all present in $t_v$. These routes cover every required label.

Finally $t_w$ attains every path label by the unguarded path. For another label $y$, fix a merged endpoint $z$ and use $F_z(y)$. Both ends share its fresh entry. Among guarded words only this last, intact copy can qualify since nothing was attached to it. Any intervening unguarded word is some $t_u$. Its local $F_z$ bits encode $u$ just as in that copy. Thus every intervening label belongs to $[w,y]$. Coverage gives equality.

This verifies all the one-factor conditions in §20.

<!-- page -->

<!-- part VI   /   SYNTHESIS -->

## 21. What transfers between the problems?

The most useful connection is a proof technique. Freeze part of the description and ask how many full answers can still be compatible with it. The right object to freeze depends on what the observer knows.

| Freeze | What must remain consistent | Consequence |
|---|---|---|
| All smaller row views | Counts after each deletion | A parity class, §3 |
| One message | Readers unaffected by edits | A ball, §4 |
| A column's recipients | Repairs at every input | Incompatible cores, §8 |
| An input direction | Two projected derivatives | A common face, §13 |
| A start and a goal | Rivals on every lift | A hitting set, §15 |

### A precise bridge between the first and last parts

Suppose a full-cube map is onto. If its outputs use disjoint sets of essential inputs, every interval covers its projected interval. To realize any intermediate label, take each output's input block from the desired endpoint. For attainment of a target, change only the necessary blocks and within each use an inclusion-minimal edit. No unchanged bit can move in the interval. Thus all goals pass.

Conversely, if two outputs share an essential input, take a smallest face on which they share any input. If it is an edge, both change there. Otherwise an edge changing one and a parallel edge changing the other must occur at opposite contexts, by minimality. There is just one of each in that direction. Each output is constant across the two layers of that direction away from its exceptional context, in the sense that the two values on each such parallel edge agree.

To see the stronger conclusion, for the first output any variation in that common background along a different axis would give dependence on that axis on both layers. The second output depends on that axis on at least one layer because its exceptional edge has unequal ends. This contradicts minimality. The background cube with one point removed is connected. Both outputs therefore have just one exceptional vertex, and these vertices must be opposite or a smaller face contains both exceptions. From one, requesting the other exceptional value forces both outputs to change in a minimal edit.

Thus the disjoint prediction errors in Part IV quantify distance from the full-cube rule, with constants allowed. The examples in Part V show what changes on restricting the legal states.

<!-- page -->

## 22. Questions with concrete next steps

### Can one bit hide almost everything in linear size?

With $D=5s+2$, §2 hides a cost of $d/2$ behind one bit. With two active inputs per output, §3.4 hides $d-o(d)$ behind $o(d)$ bits. Section 3.6 gets one versus $d-o(d)$ with a superlinear input budget. Can all three requirements hold together?

The normal form of §3.7 gives a restriction worth trying first. Suppose all $d$ rows belong to its center and there are no unused columns. The statistic

$$
\sum_c (|c|-1)(d-|c|)
$$

is determined by pair views. On the easy side only columns omitting one row contribute, each by $d-2$. Thus at most $O(D/d)$ columns of the other task can have weight between $d/4$ and $3d/4$. A linear-size example in this case would have to concentrate near the extremes in relative weight. This excludes a simple construction from many independent dense random columns.

### What survives four-output observation?

For every fixed order, §4.1 gets arbitrarily close to maximal separation with a linear input budget whose constant depends on the requested gap. At orders two and three one constant works as the gap vanishes. The first unsettled case here is four. Complementing the list erases odd sign moments and preserves even ones. It cannot hide a discrepancy in the fourth moment.

### How large must a simultaneous counterexample be?

Section 14.6 improves both dimension bounds. The lower bound uses the distance between derivative supports in a single direction. The upper bound exploits many independent blocks. A possible improvement would control the sum of the smaller influences over all directions from the distance constraints and the small fraction of bad starts jointly.

### Is there a general composition rule for legal spaces?

Section 20 proves additivity after subtracting one from the testing threshold for products of block graphs. In §16 the maximum local extension count can exceed the true threshold by an arbitrary factor. Does the shifted threshold itself add for those spaces? The first finite case is the product of the seven-state space at $m=2$ with a three-point path.

*Notes.* These are questions left by the present arguments. They are not claims about the absence of solutions elsewhere.

<!-- page -->

## 23. What was checked

The companion contains the source manuscript, the PDF renderer, and six Python suites with their exact output. Run `python3 check.py` from the extracted directory. The mathematical checks use only the standard library.

| Suite | Cases and properties checked |
|---|---|
| `pricecheck.py` | All pair counts, ranks and codes through $s=100$ |
| `paddingcheck.py` | Four affine constructions, 319,770 four-row lists |
| `ratecheck.py` | Rank counts, swaps, covers and 12,340 cut inequalities |
| `stabcheck.py` | 65,536 three-input function pairs and both oracle examples |
| `geomcheck.py` | 435 graph growth histories, three grids and §16 |
| `productcheck.py` | 1,802,267 pairs in 21 guarded alphabets |

### What the counts mean

The first suite checks every nonzero difference in the expanding input cubes for $1\le s\le16$, a total of 262,124. It checks all difference weight classes through $s=100$. Testing individual raw inputs checks the linear constructions on a basis. The lower bound against arbitrary decoders is a proof.

The balancing test uses small arbitrary matrices in place of asymptotic hard instances. It verifies all added columns, both ranks and every pair count. The four-row enumeration identifies lists of eight columns up to input permutation and requires all eight active. The moment argument for growing dimension establishes existence. The small matrices have no asserted asymptotic hardness.

The stability tests count all 1,164 pairs independent on every face of the three-input cube. They check the interpolation constants for $k=2,\ldots,128$. Large address constructions use scalar checks. The guard examples in §14.6 were exhaustively checked on single blocks through $h=4$.

The graph counts include repeated isomorphism types. The grid checks cover 1,022,683 ordered intervals. The final suite checks the one-factor conditions of §20 on unordered pairs of distinct detailed words. The passage to arbitrary products is by proof.

> The proofs and experiments are separate evidence. No independent replication, peer review or formal proof assistant verification is claimed.

<!-- page -->

## 24. Where to enter the literature

The following are starting points for the underlying methods. The cost comparisons in this note depend on the information and wiring available to the readers. Those assumptions should be checked before identifying any of the formulas with a theorem from a neighboring model.

### Local views and communication

**[1]** E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov. On the volumes and affine types of trades. Compare the cancellation of projected multiplicities in §3 with combinatorial trades.

**[2]** A. Khalesi and P. Elia. Multi-User Linearly-Separable Distributed Computing. A related distributed computation model using covering codes. Section 5 uses a linear cover twice at two different stages of the calculation.

**[3]** Stanford EE376A. Information theory notes. The binary Hamming rate–distortion function provides the reference curve in §§4–7. The direct inputs here are constrained by fan-out.

### Influence and testing

**[4]** Hypercontractivity and Friedgut’s junta theorem. The low-degree estimate in §10 is included with proof. Requiring approximations for distinct outputs to use disjoint sets introduces the shared derivative question.

**[5]** A. Bogdanov and B. Wang. Learning and Testing Variable Partitions. Related work on identifying variable partitions. Our two oracle models in §§14–14.2 charge for different observations.

**[6]** V. Anantharam, A. Gohari, S. Kamath and C. Nair. On maximal correlation and hypercontractivity. For the tensorization principle used in §14.5.

**[7]** CMU 36-710. Bounded differences and concentration. Apply the bounded-differences inequality to Hamming distance in §14.6.

*Notes.* Related work is selective. The arguments are exploratory research. The titles Minimal change and independence and Who needs to see which inputs? refer to earlier notes in this series.
