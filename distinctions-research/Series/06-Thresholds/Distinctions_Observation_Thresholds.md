<!-- part RESEARCH NOTE   /   25 DECEMBER 2026 -->

# How many outputs reveal a computation?

**How much communication can local observations conceal?**

Two machines do the same kind of work. Each receives independent switches and computes a list of parities. An observer may inspect any few answers together, including their complete response to flipping each switch. The switch names can change between inspections. Could the observer tell whether a short common message will let everyone compute their answer?

The previous note found a pair of machines that looked identical two answers at a time yet needed one versus 101 bits. We can now say how far that gap can grow and where it stops.

| Easy machine's budget | Observe pairs | Observe triples | Observe fours |
|---|---:|---:|---:|
| 1 bit | 50% | 0% | 0% |
| 2 bits | 75% | 50% | 0% |
| 3 bits | 87.5% | 75% | 0% |
| 4 bits | 93.75% | 87.5% | 0% |

The entries are sharp suprema of the hard machine's communication cost per output, with at most linearly many inputs. A zero in the last column means a bounded number of bits suffices, even with arbitrarily many inputs. The linear input constant may depend on how close to a positive entry we want to get.

### What moves the boundary?

**More inputs.** With the easy side held to one bit, hiding nearly the full cost from pairs first becomes possible at $d^{3/2}$ inputs for $d$ outputs. The leading constant is one.

**A growing message.** With linear input size, every fixed observation order can miss nearly the full cost. A construction using lines in a finite plane and a parity identity handles all orders at once.

**Other kinds of evidence.** The last two parts study near independence and minimal changes of legal states. They give smaller counterexamples to statistical tests and an additive geometric bound that is exact on a new class of products.

*Notes.* A continuation of Local evidence and global computation. The results answer questions in this series. Attribution and verification are recorded at the end. No priority claim is intended.

<!-- page -->

## A map of the results

The starting assumption matters. Throughout Parts I–III the task is binary linear, while the competing encoders and decoders may compute arbitrary functions. Part IV drops linearity. Part V changes which states are legal. Each part specifies its own observations.

<!-- figure envelope -->

*Figure A.* The upper envelope for pair views from §§7 and 11.2. The vertical scale starts near 50%. With only one bit on the easy side, the flat segment ends at $C=2^{-3/2}$. With three bits the curve reaches 100% at $C=1/\sqrt7$. The horizontal coordinate is the limiting input coefficient $C$.

| Start with a question | Read |
|---|---|
| How can one bit conceal half of the answers? | §§1–1.1 |
| Why is the input threshold a power of 1.5? | §§2–2.4 and §10 |
| What do the third and fourth observations reveal? | §§3–4.1 |
| Can the upper bounds actually be reached? | §§5–7.4 |
| What happens as the easy budget grows? | §§8–9.1 |
| What changes if some answers may be wrong? | §§11–11.2 |
| Can nearly independent answers still rely on the same data? | §§12–15.2 |
| How many alternatives must a goal contain to expose a failure? | §§16–20.4 |

For the shortest route to the main result, read the two-machine example, then §§3–4 and §8. The final pages explain the remaining gaps and distinguish the verification runs from the asymptotic arguments.

*Notes.* The interactive companion lets you change the easy budget and the input coefficient, calculate the error tradeoff, and test the parity construction on a five-by-five plane.

<!-- page -->


<!-- part I   /   BROADCAST WITH ONE BIT -->

## 1. From input names to a cost

Let $A$ be a binary matrix with $d$ rows and $D$ columns. On input $x\in\{0,1\}^D$, reader $i$ must return $(Ax)_i$ over $\mathbb F_2$. Equivalently each input toggles the set of rows in its column. A column is active if that set is nonempty. Repeated columns are separate inputs.

Before the input arrives, assign each input to at most one reader. The sender sees the whole input and broadcasts the same $b$ bits to all readers. Readers also see their assigned inputs. The **price** $B(A)$ is the minimum $b$ allowing exact computation for every $x$. All functions, including the sender's, may be nonlinear. We charge for the common message alone.

**Two basic bounds.** If a message is held fixed, changing $h$ inputs can change at most $h$ answers. And if two inputs are to give different answers to readers who see the same local data, those inputs must receive different messages.

### What a view contains

For a named set of rows, retain their entries and forget the order of the columns. This multiset is a view. Two tasks agree through order $t$ if all views on at most $t$ rows coincide. Each view can use a separate input permutation. With permanent input names, the individual rows already specify the matrix.

For a pair, equality means equal $D$, individual row weights and intersection size. Equivalently all sums of multilinear monomials in the column bits through degree two agree. The analogous equivalence holds at every order by expanding pattern indicators. Complementation changes a bit $u$ to $1-u$.

### One bit has a rigid form

Suppose $B(A)\le1$. At zero input, let $S$ be the output support when the other message is forced. Flipping any column of weight at least two must change the actual message. At that new message at most one local answer can differ from the forced answer at zero. Thus every column is zero, a singleton, or differs from $S$ in at most one position.

Conversely, send the parity of the heavy inputs to every row of $S$, using direct wires for their corrections and the singletons. This proves the normal form. We use $\oplus$ for addition modulo two, $|c|$ for column weight and base-two logarithms unless specified.

<!-- page -->

## 1.1. The example that sets the scale

Use ordinary rows $Y=\{y_1,\ldots,y_{s+2}\}$ and helper rows $h_1,\ldots,h_s$. Let $Y_i=Y\setminus\{y_i\}$. Each entry below names the rows affected by an input. The first four lines repeat for each $1\le i\le s$.

| Inputs | Easy | Hard |
|---|---|---|
| One | $\{y_i\}$ | $\{y_i\}$ |
| One | $Y\cup\{h_i\}$ | $Y_i\cup\{h_i\}$ |
| One | $\{h_i\}$ | $\{y_i,h_i\}$ |
| Two | $Y_i,\ Y_i$ | $Y,\ Y$ |
| Two more in total | $Y_{s+1},\ Y_{s+2}$ | $\{y_{s+1}\},\ \{y_{s+2}\}$ |

There are $d=2s+2$ rows and $D=5s+2$ active columns. Each ordinary row occurs $3s+1$ times and each helper twice. Helpers never meet, each meets each ordinary row once, and distinct ordinary rows $j,k$ meet $3s-\mathbf1_{j\le s}-\mathbf1_{k\le s}$ times. Thus all pair views match. Both lists span all output vectors by elimination using their singleton columns.

The easy task has center $Y$. The other can send the $s$ helper answers and the parity of the inputs in lines two and four. Each ordinary row corrects this parity by its singleton and, if present, its helper answer.

For necessity, vary the $s$ inputs $\{y_i,h_i\}$ and one $Y$ input. Changing $\ell$ pair inputs alone flips $2\ell$ answers. If the $Y$ input changes too, exactly $s+2$ answers change. Every nonempty change moves more answers than inputs. By §1 all $2^{s+1}$ settings must get distinct messages.

### The new converse

Until now this gave a lower example of $d/2$ bits. Sections 2–2.1 show that no construction with one bit on the easy side and $D=O(d)$ can beat that by more than a bounded amount. The same method reveals precisely where a larger supply of raw inputs changes the limiting answer.

*Notes.* The finite pair above is from §2 of Local evidence and global computation. Readers mainly interested in the change from two to four observed rows can go directly to §3.

<!-- page -->

## 2. A sharp threshold for one common bit

**Theorem.** Suppose two tasks agree on every pair of rows and one costs at most one bit. Write $b$ for the price of the other. If $D/d^{3/2}\to C<\infty$, then

$$
\frac bd\le\min\{1,\max\{1/2,C^{2/3}\}\}+o(1).
$$

Every value on this curve is attained along a sequence of onto tasks with all inputs active. In particular, hiding a price $d-o(d)$ behind one bit requires at least $(1-o(1))d^{3/2}$ inputs, and this leading constant suffices.

### A constraint on the center rows

Let $S$ be the center in the one-bit normal form, with $s=|S|$. No two outside rows ever share an input, so sending all $s$ center answers always suffices. For $i\in S$ let $u_i$ count the columns of the easy task restricted to $S$ that are a singleton at $i$ or omit just $i$. We only need $s\ge3$. Then $\sum u_i\le D$. In the other task the binary row vectors satisfy

$$
\|v_i-v_j\|^2=u_i+u_j\qquad(i\ne j),
$$

since pair views preserve Hamming distances. All norms here are real Euclidean norms. If $u_i=0$, complement every center column containing $i$. The new supports are disjoint by the distance formula. One parity of the complemented inputs restores all answers on $S$.

Otherwise put $w_i=1/u_i$, $W=\sum w_i\ge s^2/D$. Complement columns on $S$ so each has weighted mass $z\le W/2$. Each such column satisfies $z(1-z/W)\le1$. Indeed, for any coefficients summing to zero, expanding the distances gives

$$
\left\|\sum_i a_i v_i\right\|^2=\sum_i u_i a_i^2.
$$

For column $c$ take $a_i=w_i(c_i-z/W)$. The right side and the selected coordinate on the left before squaring both equal $z(1-z/W)$. Hence $z\le2$, then $z\le1+4/W$.

<!-- page -->

## 2.1. From weighted counts to private inputs

We show that if $D\le(1-\epsilon)s^{3/2}$ for fixed $\epsilon>0$ and $s\to\infty$, then all but $O(D/s)$ center rows have disjoint supports after the complementation. Here $W\to\infty$. For the new supports $B_i$ put

$$
e_i=(|B_i|-u_i)/2,\qquad E=\sum_i w_i e_i.
$$

The distance formula gives $|B_i\cap B_j|=e_i+e_j$. At most one $e_i$ is negative and $w_i e_i\ge-1/2$. Summing over columns,

$$
W(1+2E)=\sum_c z_c^2
\le(1+4/W)(s+2E).
$$

Indeed the diagonal part of the squared masses contributes $W+2\sum_i w_i^2e_i$, and the other terms contribute $2WE-2\sum_i w_i^2e_i$. It follows that $E\le(1+o(1))s/(2W)$. If no $e_i$ vanishes, positive values are at least $1/2$, so $E\ge(W-2)/2$. This would imply $W\le(1+o(1))\sqrt{s}$, impossible.

### One zero changes the count

Now all $e_i$ are nonnegative integers. Let $r$ be the number positive. Cauchy–Schwarz gives $r^2\le DE$, hence $r\le(1+o(1))D/\sqrt{2s}$. The remaining $n=s-r$ rows have disjoint supports and $n$ is a positive fraction of $s$. Each exceptional row meets each of these supports in $e_i$ positions. Consequently $u_i+2e_i\ge n e_i$, giving $r\le D/(n-2)=O(D/s)$.

Send the outside answers, the exceptional answers and one parity. Thus $b\le d-s+O(1+D/s)$. If $s/d$ exceeds both $1/2$ and $C^{2/3}$ by a fixed amount, this bound applies. Otherwise use $b\le s$. This proves the stated upper limit.

<!-- page -->

## 2.2. Reaching every output in a few flips

We will construct a list of columns in which each pair of rows occurs exactly once, yet every output vector is a sum of $o(d)$ columns. For any such list, $d-o(d)$ common bits are necessary even for nonlinear decoders. Indeed, suppose every output is attainable from zero with at most $h=o(d)$ flips. For a fixed message the forced answers on these inputs lie in one radius-$h$ ball about the forced answer at zero. Thus

$$
2^d\le2^b\sum_{j=0}^h\binom dj=2^{b+o(d)}.
$$

The last estimate follows from $\sum_{j\le h}\binom dj\le(ed/h)^h$ for $1\le h\le d/2$.

### A small family within one group

On $t$ rows we can select subsets called blocks so that no pair occurs twice, and every set of rows is a disjoint union of $o(t)$ blocks and singletons as $t\to\infty$. We can forbid any prescribed $O(t)$ pairs from occurring in a block.

Fix $k\ge4$. Choose $M=\lceil 10(2k)^k t\rceil$ independent uniform $k$-sets. Any given set of $\lceil t/k\rceil$ rows contains each draw with probability at least $(2k)^{-k}$ for sufficiently large $t$. If it contains $N$ draws, then

$$
\Pr(N<t)\le 2^t\mathbb E 2^{-N}\le 2^t e^{-5t}.
$$

A union bound covers all row sets. The expected number of draws meeting a forbidden pair is $O_k(1)$, since each fixed pair occurs with probability $k(k-1)/(t(t-1))$. The expected number of pairs of draws sharing two rows is also $O_k(1)$ by the same calculation. With positive probability fewer than $t$ deletions remove all conflicts while leaving a block in every set of $\lceil t/k\rceil$ rows.

Greedily remove contained blocks, then use singletons. This takes at most $2t/k$ pieces. Let $k$ increase sufficiently slowly with $t$ to obtain the claim.

<!-- page -->

## 2.3. Completing the pair counts

Take $t\ge7$ prime, $p=t^2$ and $d=p^2$. In a square array of order $m$ over a field label the rows of the task by points $(g,i)$. The $m^2$ columns

$$
\{(g,ag+b):g\in\mathbb F_m\},\qquad a,b\in\mathbb F_m,
$$

cover each pair in different groups $g$ exactly once and no pair within a group. We use orders $p$ and $t$. A field of size $p$ is obtained by adjoining a square root of a nonsquare modulo $t$. Such a nonsquare exists since nonzero squares have two roots.

Apply this construction first at order $p$. Within each of the $p$ groups apply it again at order $t$. Only pairs within the resulting groups of size $t$ remain. In each use §2.2, include every singleton once, and fill each uncovered pair by that pair alone. Every output vector now uses $o(d)$ columns, by treating the groups of $t$ separately.

### Adjusting an integer remainder

Call the list $\mathcal C$ and write $A=\sum_{c\in\mathcal C}(|c|-1)$. In each final group reserve the pairs of the $t$ cyclic triples

$$
\{i,i+1,i+3\}\pmod t
$$

as forbidden pairs in §2.2. No pair repeats since the six signed differences are distinct. The three pair columns of any reserved triple can be replaced by the triple itself. This lowers $A$ by one, preserves pair counts and keeps all blocks and singletons. We have $d$ independent replacements, enough to arrange $A\equiv d-1\pmod{d-2}$.

The first array contributes $p^2$ columns of size $p$. Each row belongs to $p$ of them, $t$ second-level columns and at most $t$ final columns including its singleton. Thus $A=p^3+O(dt)$, $|\mathcal C|=O(dt)$ and every row degree is $p+O(t)$.

<!-- page -->

## 2.4. Matching the one-bit task

Form two lists on the same rows. Put

$$
R=\frac{A-(d-1)}{d-2},\qquad x=A-d.
$$

The easy list contains $R$ copies of each column omitting just one row. The hard list contains $\mathcal C$ and $x$ full columns. Both parameters are positive integers for large $t$. The pair degrees agree since $(d-2)R=1+x$. So do the sums of column sizes minus one per column, since

$$
d(d-2)R=A+(d-1)x.
$$

Add singleton columns to the side with lower degree in each row until the degrees agree. This changes neither invariant. The number of columns is the sum of all row degrees minus the second invariant, so the list lengths now agree too. These counts determine all pair views.

If $a_i$ is the degree in $\mathcal C$, the hard degree minus the easy degree before adjustment is $a_i-1-R=O(t)$ since $R=p+O(t)$. The added singletons therefore cost only $O(dt)$ inputs. Append all units to both sides to ensure surjectivity. All columns are active, and

$$
D=dR+O(dt)=d^{3/2}+O(d^{5/4}).
$$

The easy task uses one parity of the nonsingleton inputs, correcting the missing positions locally. Some input affects two readers, so one bit is necessary. Fixing the extra inputs to zero leaves the hard task of §2.2.

### Filling out the curve

For $2^{-3/2}\le C\le1$, append private rows with their own inputs so the original dimension is asymptotically a fraction $C^{2/3}$ of the new dimension. The prices do not change. For $C>1$ repeat unit columns instead to reach the desired input ratio. Below $2^{-3/2}$ use the half-price family with $2s+2$ rows and $5s+2$ inputs, again padding by units if needed. These choices give the claimed limiting ratios.

<!-- page -->

## 2.5. The size of the correction below the threshold

For $D=o(d^{3/2})$ the upper bound sharpens to

$$
b\le d/2+D/(2d)+O(1).
$$

In particular linear input size allows only a bounded gain over half. We can assume $s\ge d/2$. Keep the notation of §2.1 and write $H=\sum e_i\ge r$. The exceptional rows contribute at least $(n-2)H$ to $\sum u_i$. In the disjoint supports of the ordinary rows there are $nH$ exceptional incidences. Repeated incidences in one column beyond the first cost at most the number of exceptional pairs there. Summed across all columns this is $(r-1)H$. Thus the ordinary rows contribute at least $(n-r+1)H$ and

$$
D\ge(2n-r-1)r\ge(d-3r-1)r.
$$

Since $r=O(D/d)=o(\sqrt d)$, this gives $r\le D/d+o(1)$. Average $b\le s$ and $b\le d-s+r+1$.

### The leading correction can be attained

Take $r\to\infty$, $n/r^2\to\infty$. Use $n$ ordinary rows $Y=\{y_i\}$, $n$ outside rows $T=\{t_i\}$ and $r$ exceptional rows $P$. Put $S=Y\cup P$. On $P$ alone use §2.2, include all singletons and add pair columns until every pair occurs twice. Call this list $\mathcal A$, with $A=\sum_{c\in\mathcal A}(|c|-1)\le r(r-1)$. Put $m=n+A-r(r-1)$, between zero and $n$.

Start the hard list with $\mathcal A$, all pairs between $Y$ and $P$, and two copies of each $\{y_i,t_i\}$. Toggle membership of every row of $S$ in one copy of each doubled pair and in $m$ of the $Y,P$ pairs. Use distinct ordinary endpoints for these $m$ pairs and distribute exceptional endpoints cyclically. Add $F=n+m+(n+r-3)r$ full copies of $S$.

<!-- page -->

## 2.6. Verifying the correction

Regard each added copy of $S$ as a toggled empty column. Before toggling let $B_i$ be the support of row $i\in S$. Put $e_i=1$ on $P$, zero on $Y$, so $|B_i\cap B_j|=e_i+e_j$ for distinct center rows. Let $\ell_i$ count the toggled columns in $B_i$, and let $M=n+m+F$ count all toggles.

Take the following easy list.

| Column | Multiplicity |
|---|---|
| $S\setminus\{i\}$ | $\ell_i-e_i+r$ |
| $\{i\}$ for $i\in S$ | $\lvert B_i\rvert-\ell_i-e_i-r$ |
| $S\cup\{t_j\}$ and $\{t_j\}$ | One each per $j$ |

These counts are nonnegative since $\ell_i\le2$ on $Y$ and $\ell_i\le\lceil n/r\rceil$ on $P$. The nonsingleton count is $M+2r$ by the choice of $F$. Hence on both sides the degree of $i$ and the pair degree of $i,j$ in $S$ are

$$
M+|B_i|-2\ell_i,\qquad M-\ell_i-\ell_j+e_i+e_j.
$$

Each outside row meets each center row once and no other outside row. Easy length minus hard length is $n-m+A-r(r-1)=0$. Both maps are onto. The easy columns span $S$ and all units by subtraction. The hard list has every exceptional unit, an untoggled pair for each ordinary row and all ordinary-outside pairs.

### A lower bound for arbitrary decoders

Vary the $n$ untoggled ordinary-outside pair inputs freely. Independently choose one input pattern of weight at most $h=o(r)$ in $\mathcal A$ for each exceptional output. Two settings sharing a message and differing in $k$ pair inputs have exceptional outputs at distance $j$ satisfying $2k+j\le k+2h$. If $j=0$ their chosen patterns coincide, forcing $k=0$. Thus each message covers at most one setting per exceptional output, all in one radius-$2h$ ball. We get $b\ge n+r-o(r)$. Since $d=2n+r$ and $D=2nr+O(n+r^2)$, this is $d/2+(1/2-o(1))D/d$.

<!-- page -->

<!-- part II   /   LOCAL OBSERVATIONS -->

## 3. The price of seeing another row

Fix an integer $b\ge1$. Let $H_t(b)$ be the supremum of the limiting upper price per output of a second task over sequences with $D=O(d)$, $d\to\infty$, matching views through order $t$, and first-task price at most $b$. The constant in $D=O(d)$ may depend on the sequence. Put $m=2^b$.

**Theorem.** The same answers hold with or without requiring onto tasks and all inputs active.

$$
\boxed{\displaystyle H_2(b)=1-\frac1m,\qquad H_3(b)=1-\frac2m,\qquad H_t(b)=0\quad(t\ge4).}
$$

At order four there is a finite statement without any restriction on $D$. The second task costs at most $2m-1$ bits. The proof includes a description of what can be recovered from the observations.

### A small set of exceptional readers

For a protocol for the easy matrix $A$, replace each column by the vector of answers at the message sent on that unit input, but with all local inputs set to zero. Call the new matrix $C$. Each replacement differs from the original column only at its owner, if any. At most $2^b-1$ distinct nonzero columns occur, since the message at input zero has zero forced output there.

Take a basis among the columns of $C$, and set aside the readers who own these basis inputs. At most $m-1$ readers are lost. On inputs supported on the basis positions every remaining reader sees zeros locally. The projected answers must therefore take at most $m$ distinct values. But these answers are exactly the linear combinations of the projected basis columns. Thus the remaining matrix of replacements has binary rank at most $b$.

It follows that the remaining rows have labels $v\in\mathbb F_2^b$ and every column a tag $u\in\mathbb F_2^b$ such that

$$
A_{ij}=\langle v_i,u_j\rangle\oplus E_{ij},\qquad |E_{\cdot j}|\le1.
$$

> Even a nonlinear protocol leaves a linear structure after removing at most $2^b-1$ readers. The small exceptional set comes from who owns the basis inputs.

<!-- page -->

## 3.1. Pairs recover groups of rows

Group the readers by their labels from §3. Within one group the replacement bits agree, so the distance between any two corresponding rows is $u_i+u_j$, where here $u_i$ counts errors in row $i$ of $E$. These counts sum to at most $D$ over all groups. The same distance equations hold on the hard side by equality of pair views.

To prove a limiting upper bound, pass to a subsequence on which all group proportions converge and the price per output approaches its upper limit. Set aside groups of vanishing proportion. For each remaining group separately, apply the weighted argument in §§2–2.1. Group size is proportional to $d$, so the hypothesis for the disjoint-support conclusion holds. Set aside the $O(1)$ exceptional rows it supplies in each group.

On the remaining rows of each group, every hard column consists of a common bit for that group and at most one deviation. Each row has exactly its easy error count of deviations. In the zero-label group this holds directly with common bit zero, since its easy rows have disjoint supports and both degrees and pair counts are preserved.

### Saving the largest group

The largest remaining group has at least $d/m-o(d)$ rows. Broadcast all answers outside it. For the group itself, send one parity corresponding to its common bits, and wire the inputs at deviations directly. Hence the limiting price per output is at most $1-1/m$.

More can be saved whenever two groups never have deviations on the same column. We can keep both of those groups, using one parity for each. Triple views give a systematic way to find such pairs.

### A zero label never interferes

Take an input affecting a particular zero-label row. In the easy matrix all other groups must be constant on that column. For any two rows of a different group, the count of columns where they disagree and the zero-label row is one is zero. This is a triple statistic, so the same holds in the hard task. A group with more than two retained rows that is constant on the column has no deviation there.

*Notes.* We may freely discard rows in a lower-dimensional comparison of views. Counts of surviving row deviations remain fixed when other rows are removed.

<!-- page -->

## 3.2. Triples detect a parity relation

Consider three distinct large nonzero groups with labels $v,w,v+w$. In each column of the easy task the three common bits have even parity. Select a row uniformly and independently from each group. If $x_{gj}$ is the fraction of that group's rows deviating in column $j$, the expected number of columns with odd selected parity is

$$
\sum_j(x_{1j}+x_{2j}+x_{3j}).
$$

Indeed the easy task has at most one deviation anywhere in a column. The hard task has the same expectation by its triple views. Moreover the same sum of fractions holds there by the row counts in §3.1.

On the hard side put $x,y,z$ equal to the three fractions in a column. Each is zero or the reciprocal of a large group size. For even common parity the odd probability is

$$
p=x+y+z-2(xy+xz+yz)+4xyz.
$$

For odd common parity it is $1-p$. The total difference between $\sum p$ and $\sum(x+y+z)$ is $O(D/d^2)=o(1)$. But changing a single common parity to odd adds $1-2p=1-O(1/d)$ to the expectation. For sufficiently large $d$ this is impossible. So all common parities are even.

Now $x+y+z-p$ is nonnegative and strictly positive if at least two fractions are positive. Equality of expectations rules this out in every column. Thus no two of these three groups ever need a local wire for the same deviation.

### Pairing all labels

Choose a large nonzero group with label $v$. Pair every possible label $w$ with $w+v$, including absent labels of size zero. Each of the $m/2$ pairs permits simultaneous local correction. For the pair containing zero use §3.1. For any other pair of present groups use the argument above with the chosen group.

Keep a heaviest pair, of total size at least $2d/m-o(d)$, and broadcast the rest plus the common parities. If there was no large nonzero group, the zero group already suffices. This proves the triple upper bound.

*Notes.* The exact step from small to zero relies on discreteness. An entire column with wrong common parity would cost nearly one unit of the expected count.

<!-- page -->

## 4. Why four rows suffice

Return to the full partition from §3 before dropping small groups. Use $n_g$ for the size of a nonempty group. In a column let $w_g$ be its weight on the group, and put $k_g=\min(w_g,n_g-w_g)$ and $K=\sum_g k_g$. Thus $K$ counts the fewest changes needed to make the column constant within every group.

**Certificate.** With $z_g=w_g(n_g-w_g)/n_g$, form the following nonnegative polynomial in the column bits.

$$
Q=\sum_g\frac{w_g(w_g-1)(n_g-w_g)(n_g-w_g-1)}{n_g^2}
+\sum_{g\ne h} z_g z_h .
$$

For every column,

$$
\frac18 K(K-1)\ \le\ Q\ \le\ K(K-1).
$$

Indeed $k_g/2\le z_g\le k_g$. For $k_g\ge2$, the larger side has size at least $n_g/2$ and its size minus one is at least $n_g/4$. Thus the first term for that group lies between $k_g(k_g-1)/8$ and $k_g(k_g-1)$. The cases zero and one contribute zero.

In the easy task $K\le1$ everywhere. The sum of $Q$ over columns vanishes. Its degree is at most four, so the hard sum vanishes too. Hence each hard column differs in at most one place from a union of whole groups. Broadcast a parity for each group, one answer for every exceptional reader of §3, and route the corrections locally. This costs at most $m+(m-1)$ bits.

> The four-row test checks whether two deviations can occur together. A sum of nonnegative terms turns equality of aggregated statistics into a statement about every input column separately.

### A necessary price on the easy side

If the hard task costs $B$ bits, agreement through order four forces $b\ge\log(B+1)-1$. In particular an almost full linear price on the hard side forces at least logarithmically many bits on the other. This bound does not require a linear encoder, a small input count or surjectivity.

<!-- page -->

## 4.1. The precision of the observations

The quartic certificate survives approximate measurements. Suppose all groups in the partition being tested have at least $\alpha d$ rows. Small groups may be put among $r$ discarded readers. Let $\Delta_4$ be the average total variation distance between the two pattern distributions on a uniformly chosen four-row subset, when the input column is drawn uniformly from the $D$ columns. Use all $d$ rows for this average.

**Bound.** For $d\ge4$, if the first task has at most one deviation per column on the retained groups, the second costs at most

$$
r+\#\{\text{groups}\}+\frac{4D d^2}{\alpha^2}\Delta_4 .
$$

To see this, expand $Q$ in ordered choices of four distinct rows. The first part counts two ones and two zeros in one group. The second counts a one and a zero in each of two groups. Use the order one, zero, one, zero throughout. The two sums use disjoint sets of ordered quadruples. Each weight is at most $1/(\alpha d)^2$. The change of a pattern probability on a fixed quartet is at most its total variation distance. Summing over fewer than $d^4$ ordered choices shows $\sum_j Q_j\le Dd^2\Delta_4/\alpha^2$ on the hard side.

Whenever $K\ge2$ the certificate contributes at least $1/4$. Pay one bit to broadcast the raw input of each such column, subtract its effect from the task, and use §4 on the remaining columns. This proves the bound.

### Why an average discrepancy can be misleading

For fixed $b\ge2$ the triple-matched examples in §§5–6 have a positive price per output but $\Delta_4=O(d^{-2})$ at $D=O(d)$. To see this, only the edge constructions and the balancing lists contribute discrepancies. Each edge construction changes a view only when both endpoints are present. For $b=2$ use the version allowing unused inputs described in §6.1. These examples show the power $d^2$ in this estimate cannot be reduced in general.

*Notes.* The total variation distance is half the sum of absolute probability differences. The estimate concerns normalized column frequencies, rather than random input evaluations of the entire parity map. Those evaluations alone give identical uniform output distributions for all onto tasks.


<!-- page -->

## 5. Making the bounds sharp

We need a computation that is hard even though each raw switch changes just two outputs. It will also serve as the part of a larger task that costs a prescribed fraction of its size.

**Graph lemma.** Split $n$ rows into $M\ge2$ equal classes. Divide each into chunks of $g$ rows, ignoring fewer than $g$ leftovers per class. Align the chunks in blocks of $Mg$ rows. Within every block take one input for every pair of rows from different classes, toggling both endpoints.

For any fixed wiring, some set $S$ of readers owns inputs whose columns, projected to readers outside $S$, have rank at least

$$
n(1-1/M)-o_g(1)n-O_M(g).
$$

Here $M$ is fixed, $o_g(1)\to0$ as $g\to\infty$, and owners may be anywhere, even outside the $n$ rows. Unassigned inputs can be given to arbitrary readers. Since the readers outside $S$ see no changes when these inputs vary, this rank lower-bounds the message length.

### Choosing the owners

Write $K=\lceil\sqrt g\rceil$. If some vertex of a block has fewer than $K$ distinct owners of its incident edges, select all of those owners. This exposes the whole star of $(M-1)g$ edges there. Its columns are independent by their distinct leaf positions.

In the remaining blocks every vertex sees at least $K$ owners. Independently include each owner of an edge in these blocks with probability $K^{-1/2}$. To avoid a count depending on the size of the ambient task, if there are $N$ readers in total we first incur $O(N/\sqrt K)$ expected owners. In all applications here $N=O_M(n)$.

Each vertex has at least $\sqrt K/2$ selected incident edges except with probability at most $4/\sqrt K$. Indeed the number of selected owners among any $K$ distinct ones has mean $\sqrt K$ and variance at most $\sqrt K$. By averaging, we can make both the number of selected owners and the number of exceptional vertices $o_g(1)n$, including the deterministic choices in the other blocks.

*Notes.* In the lemma we take the number of possible owners to be $O_M(n)$. More generally keep the extra $O(N/\sqrt K)$ term, which will also suffice below.

<!-- page -->

## 5.1. From graph rank to matched observations

In any connected component on $v$ vertices the binary edge columns have rank $v-1$. They have even weight, and the edges of a spanning tree are independent by removing leaves. A component containing a nonexceptional vertex has at least $\sqrt K/2$ vertices. Therefore the randomly covered blocks lose only $o_g(1)n$ rank to their number of components. Summing with the stars gives the desired rank before projecting. Projection costs at most $|S|$ more, completing the lemma.

### Hiding each edge from pairs

Use all $M=2^b$ labels in $\mathbb F_2^b$ for the classes. For a tag $u$ write $c(u)_i=\langle v_i,u\rangle$. For each edge with endpoints $i,j$ use the following two columns at a chosen tag.

| Easy columns | Hard columns |
|---|---|
| $c(u)\oplus e_i,\ c(u)\oplus e_j$ | $c(u),\ c(u)\oplus e_i\oplus e_j$ |

Every view omitting at least one endpoint already agrees. On the two endpoints the difference in the sum of sign products is proportional to $(-1)^{\langle v_i+v_j,u\rangle}$. Use two nonzero tags giving opposite signs. They exist for $b\ge2$, since $v_i\ne v_j$. Take each class large enough that every chosen mask has weight greater than two. No column vanishes.

The easy protocol sends the sum of active tags in $b$ bits and corrects each singleton locally. A hard protocol plus $b$ extra bits computes the edge task. Keep one edge column per edge, freeze the others at zero, and subtract the common masks by sending the sum of the corresponding tags. The cut in §5 now applies. Append all unit columns to both lists for surjectivity.

For fixed $M,g$ the number of columns is linear in $n$. Letting $g$ be a sufficiently large constant approaches $1-1/M$ as closely as desired. Section 1.1 handles $b=1$.

> The rank lower bound holds even though the wiring is chosen by the decoder designer. The proof locates many independent changes whose assigned readers cannot relay them.

<!-- page -->

## 6. Hiding the same edges from triples

Use the affine half of the labels with first coordinate one. Thus $M=2^{b-1}$. Adding the first unit to a tag complements the whole column mask. For $b\ge3$ choose two tags distinguishing the edge as in §5.1, this time avoiding both constant masks. This is possible because $v_i+v_j$ has zero first coordinate, so each sign has nonconstant representatives.

For each tag also use its complementary tag. Every odd sign moment vanishes on each side after this pairing. Pair moments match, so every triple view matches. The rank bound is unchanged. For $b=1$ the claimed limiting value is zero and taking identical tasks suffices.

### The small alphabet at two bits

For $b=2$ the two labels occupy two groups, each of size $n/2$. All four combinations of the two group bits occur as masks. Use all four tags for each edge. Each edge construction now leaves one zero column on the hard side, and none on the easy side. We remove this defect without changing any triple view.

Put $a=n-4>0$. Repeat an existing edge construction as needed until the number of edge constructions is a multiple of $a$. For every $a$ constructions append the following balancing list. For a group-bit mask $c$, call its sign $\sigma$ positive if the two bits agree and negative otherwise.

| Mask type | Easy | Hard |
|---|---|---|
| Positive | $a$ copies of $c$ | $c\oplus e_i$ once for each $i$ |
| Negative | $c\oplus e_i$ once for each $i$ | $a$ copies of $c$ |

Each type has two complementary masks. The lengths agree and the odd sign moments vanish. For a fixed pair, the sum of its sign products over the $n$ flipped columns is $(n-4)$ times the unflipped product. Thus even the contribution at each mask to each pair moment agrees.

There are $a$ extra zeros on the easy side of the balancing list, coming from the all-zero mask. With group sizes at least three there are no other zeros in that list. Delete equal numbers of zero columns on both sides of the combined construction. Every input is now active. All easy columns still admit the same two-bit protocol. Keep the hard edge inputs in the reduction and append the private units as before.

*Notes.* This completes §3 for every fixed budget. The constructions are deterministic. The random choice used in §5 finds a cut for the lower bound after the wiring is fixed.

<!-- page -->

## 6.1. A stability limit and a counting identity

The triple construction at $b\ge3$ shows how little the average four-row statistic needs to change. Each constant-size edge construction changes only views containing both endpoints. A random set of four rows contains a given pair with probability $12/[n(n-1)]$. Total variation of a mixture with the same weights is at most the weighted sum of the component distances. Thus

$$
\Delta_4\le 12/[n(n-1)] .
$$

The row classes have constant positive proportions for fixed $b$. The bound in §4.1 now gives the same order as a lower bound when $D=O(n)$ and the hard price is linear. For $b=2$ this argument applies directly to the four-tag construction if unused columns are allowed, before the balancing step. The all-active sharpness example for the power of $n$ already holds at $b=3$.

### When all smaller views agree

For any particular quartet whose proper subviews agree, write $N_A(x),N_B(x)$ for counts of the pattern $x\in\{0,1\}^4$. The difference $f=N_A-N_B$ changes sign whenever one bit flips, since summing over that bit gives zero. Therefore

$$
f(x)=f(0)(-1)^{|x|},\qquad
\operatorname{TV}(N_A/D,N_B/D)=8|f(0)|/D .
$$

This converts the average precision result into a combinatorial statement. When $D=\Theta(n)$, only an $O(1/n)$ fraction of the quartets in the examples can distinguish the tasks. Conversely for the fixed-size graph blocks with a positive price per output and no balancing step, the fraction is $\Theta(1/n)$. Every quartet meets only a bounded number of affected edge constructions, since there are just six pairs and the graph is simple. Each nonzero discrepancy is therefore $\Theta(1/D)$.

> A random inspection needs order $n$ independent four-row choices for a constant chance of seeing a discrepancy in these examples. One inspection here returns an exact multiset. Sampling the switches themselves introduces a separate statistical problem.

*Notes.* No lower bound for optimally chosen adaptive quartets is implied. The two tasks are fixed by construction, and one may exploit their labels if those are known.


<!-- page -->

## 7. The full pairwise tradeoff

How many inputs are necessary to push beyond the first column of the opening table? Let $m=2^b$ with $b\ge1$ fixed. To hide a limiting price fraction $f>1-1/m$ behind a budget of $b$ bits, the smallest possible leading coefficient in $D\sim C d^{3/2}$ is

$$
\boxed{\displaystyle
C_b(f)=\min_{1\le k\le m-1}
\frac{\big[1-(m-k)(1-f)\big]^{3/2}}{\sqrt k}.}
$$

Here we require a hard price of at least $(f-o(1))d$, and allow subsequences of dimensions. In particular $C_b(1)=1/\sqrt{2^b-1}$. For $b=1$ the formula gives $f^{3/2}$ as in §2. At the endpoint $f=1-1/m$ the required coefficient is zero by a diagonal choice of the block sizes in §5.

### Why this much input is necessary

Use the group partition in §3, discarding the bounded number of exceptional readers. Write $s_g$ for group sizes and $U_g$ for the sum of row correction counts in each group. Then $\sum_g U_g\le D$. Pass to a subsequence where the ratios $s_g/d$ and $U_g/d^{3/2}$ converge. Unbounded $D/d^{3/2}$ needs no lower bound.

Call a group large here if its limiting fraction $\gamma_g$ exceeds $1-f$. Such a group cannot have label zero. More generally it cannot have $\lim U_g/d^{3/2}<\gamma_g^{3/2}$. The proof of §§2–2.1 uses only the sum of the $u_i$ in that group in place of $D$, so either case would let the decoder keep that entire group except $o(d)$ rows with one common parity. Paying for all other rows would cost less than $fd$ by a linear amount.

If there are $k$ large groups then $1\le k\le m-1$ and they cover at least a fraction $1-(m-k)(1-f)$ of the outputs. Summing $\gamma_g^{3/2}$ and using convexity gives the displayed lower bound.

*Notes.* Sections 7.1–7.3 construct the fully expensive groups. Section 7.4 combines them with the graph lemma. All groups share the same $b$ broadcast bits on the easy side.

<!-- page -->

## 7.1. Sharing a fixed number of bits across groups

**Theorem.** For any fixed $b\ge2$, write $q=2^b-1$. There are pair-matched onto tasks with all inputs active, costs at most $b$ and at least $d-o(d)$ respectively, and

$$
D=(1+o(1))d^{3/2}/\sqrt q.
$$

The idea is to run the construction of §2 in $q$ groups, using the same $b$ bits across them. For use in mixed constructions, the argument also works if only some nonzero labels are assigned these families. All nonzero labels must still have rows, and group sizes may differ.

### Putting a tag on a column

Index groups by nonzero vectors $\alpha\in\mathbb F_2^b$. A column with tag $v\in\mathbb F_2^b$ assigned to group $\alpha$ has constant value $\beta\cdot v$ throughout every other group $\beta$. We specify its entries within $\alpha$ separately. We call a tag active for $\alpha$ if $\alpha\cdot v=1$, and inactive otherwise. There are $m=2^{b-1}$ tags of each kind.

In the easy list, the local column differs in at most one position from the constant $\alpha\cdot v$. Send the $b$ coordinates of the sum of the tags weighted by their input bits, and route any one correction locally.

We will match tag multiplicities and all local pair views. For cross-group views it is enough that, in each local row, the degree difference between the two lists at tag $v$ be

$$
-\delta(-1)^{\alpha\cdot v}
$$

for a constant $\delta$ independent of $v$. Indeed this sums to zero both over all tags and over those satisfying $\beta\cdot v=1$ for each different $\beta$. This proves agreement of the degrees and pair degrees involving that row and any external group. For columns assigned to neither group only tag multiplicities matter.

The same argument allows a further group with signature zero. Such rows are zero on all the tagged families just described.

<!-- page -->

## 7.2. Balancing the active tags

Work in one group with $s=p^2$ rows, $p=t^2$, $t$ a sufficiently large prime. Use the local list $\mathcal C$ of §2.3 with each pair covered once, and put $A=\sum_{c\in\mathcal C}(|c|-1)$. This time arrange

$$
R=\frac{A-(s-1)}{s-2}\equiv -1\pmod m,\qquad
\delta=(R+1)/m.
$$

This requires fewer than $m(s-2)$ triangle replacements. To supply them, reserve $mt$ triples in each final group of $t$ rows, using the translates of

$$
\{0,a,3a\},\qquad a=4^j,\quad 0\le j<m.
$$

Their signed pair differences for each shape are $\pm a,\pm2a,\pm3a$, distinct across all shapes for large $t$. Also reserve the $t$ pairs of cyclic difference $4^m$ as pair columns for the next step. These restrictions forbid only $O_b(t)$ pairs, so §2.2 still applies. The resulting list has $R=p+O_b(t)$, and $0<\delta<p$.

### A uniform difference at each active tag

Choose integers $z_v>\delta$ on active tags, as equal as possible, with sum $2R+1$. This is possible for large $R$ since $m\delta=R+1$. For each such tag use the following local lists.

| Task | Columns |
|---|---|
| Easy | $z_v-\delta$ copies of each column omitting one row |
| Hard | $z_v$ empty columns and $s(z_v-\delta)-z_v$ full columns |

The lists have equal length. In each row the easy degree exceeds the hard one by $\delta$. Across active tags the easy list has $R$ copies per omission and the hard list has $sR-(2R+1)=(s-2)R-1$ full columns. Local empty columns are globally active since $b\ge2$ and each nonzero tag has dot product one with at least two signatures.

<!-- page -->

## 7.3. Balancing the inactive tags

Distribute $\mathcal C$ among the inactive tags on the hard side. Give tag zero $\delta$ complete slopes of the first affine array and $p\delta$ of the $s$ reserved pair columns. Its excess incidence is exactly

$$
\delta p(p-1)+p\delta=s\delta.
$$

Split the remaining slopes evenly among the other inactive tags and distribute all remaining columns among those tags arbitrarily. Every local row has degree $\delta+O_b(t)$ at each inactive tag, since each slope covers each row once and there are only $O_b(t)$ further incidences per row.

At each tag top up hard degrees to at least $\delta$ with singletons. Use only singletons on the easy side, matching each hard degree minus $\delta$. Pad the shorter list at that tag with empty columns. At tag zero no padding is needed, because the hard excess is exactly $s\delta$. Thus there are no globally empty columns. The entire inactive part costs $O_b(st)$ inputs.

### Checking the counts and the price

Each pair has local degree $(s-2)R$ on the easy side. On the hard side the full columns and the single occurrence in $\mathcal C$ give the same number. The row differences have the prescribed signs. Both local lists together with their tags therefore meet §7.1. Each side uses $sR+O_b(st)=s^{3/2}+O_b(s^{5/4})$ inputs in this group.

Take $q$ such groups of equal size, and append all global unit columns to both tasks. Restrict the hard task to inputs of the local lists $\mathcal C$. Their tags are inactive in their own groups. Thus broadcasting just $b$ additional tag parities and subtracting the group values removes the effects in all other groups while preserving every local computation. Every global output can now be reached in $o(d)$ flips, so §2.2 proves the lower bound. Summing the input counts gives the stated constant.

<!-- page -->

## 7.4. Why the two lower bounds add

Take a minimizing $k$ in §7, put $M=m-k$ and $y=1-f$. For $b=1$ the construction of §2 already suffices. For $b\ge2$, give $k$ nonzero groups the same size $s=t^4$ as in §7.2. Give each of the other $M$ labels, including zero, a number of rows asymptotic to $yd$. Concretely choose $d$ near $ks/(1-My)$, distributing any rounding error evenly. When $y=0$, a minimizer has $k=m-1$ and the zero group may be omitted.

On the $k$ groups use §§7.1–7.3. On the remaining $M$ groups use §5.1 with their actual distinct labels. If $M=1$ there are no edges. The two nonzero tags chosen for an edge act on **all** groups. Thus even a tag that vanishes on the smaller family can be used, because every nonzero label has many rows globally. Give all rows private units. These lists have matching pair counts by addition, and the shared easy message is still the same sum of tags.

Take the graph block parameter $g\to\infty$ with $g=o(\sqrt d)$. The graph costs $O_b(dg)=o(d^{3/2})$ inputs. Hence

$$
D\sim k s^{3/2}\sim\frac{(1-My)^{3/2}}{\sqrt k}\,d^{3/2}.
$$

### A cut and a ball

On the hard side restrict to the two families of inputs used in the lower bounds, and remove all tag effects with $b$ additional bits. The first family now reaches all $ks$ bits in $o(d)$ changes. On the graph rows choose the set of owners from §5, of size $o(d)$. Their inputs can realize at least $(M-1)yd-o(d)$ independent output bits outside that set. These changes can be made freely without changing any local observations outside the set.

Project away the chosen owners. Even if some were in the first family, only $o(d)$ dimensions are lost. Thus at least $2^{fd-o(d)}$ distinct projected answers are achievable. At any fixed message the free changes are invisible and the remaining changes can move only $o(d)$ answers. A Hamming ball of that radius has $2^{o(d)}$ words. Counting messages yields the required price.

<!-- page -->

<!-- part III   /   FINITE GEOMETRY AND CODES -->

## 8. Beyond four observations

The four-row bound depends on the easy budget being fixed. We next let that budget grow. For every fixed observation order $t$, there are onto tasks with $d$ rows, $(2^t+1)d$ active inputs, and identical views through order $t$, whose prices satisfy

$$
B(A)=O_t(\sqrt d\log d),\qquad B(A')=d-o(d).
$$

This answers the fourth-order question for all fixed orders. The construction can also use a growing $t$.

### A parity identity in an affine plane

Take $L=p^2$ points of the affine plane over the field of prime order $p$. Fix $k=t+1$ parallel classes of lines, possible for $t\le p$. For each point $a$, write $\ell_1,\ldots,\ell_k$ for the indicator vectors of its chosen lines. Their punctured versions $h_j=\ell_j\oplus e_a$ have disjoint supports. Form two lists, each of length $2^t$, from

$$
v_J=e_a\oplus\bigoplus_{j\in J}h_j,\qquad J\subseteq\{1,\ldots,k\}.
$$

Use odd $|J|$ on the easy side and even $|J|$ on the other. Inspect any $t$ points. At least one punctured line misses them all. Toggling its membership pairs the two lists without any observed change. Even if the inspected points include $a$, that point has value one throughout.

For odd $|J|$, $v_J$ is just the sum of the corresponding whole lines. Across all choices of $a$, these columns lie in the span of at most $kp$ lines. For even $|J|$ the list includes $e_a$ itself.

<!-- figure plane -->

*Figure 1.* At the marked point four lines give four disjoint supports after removing that point. Any three inspections miss at least one of them. Adding its punctured line reverses the parity of the choice.

<!-- page -->

## 8.1. Installing a hard computation

Replace each point $g$ by $q$ output rows. Choose a binary $q\times q$ matrix $R^g$ for each point. Each base column in the two lists of §8 becomes $q$ columns, indexed by $u=1,\ldots,q$. The entry in row $(g,i)$ is

$$
(v_J)_g\,R^g_{iu}.
$$

Thus a selected row can see only its own point of the base column. The matching argument of §8 applies at each fixed $a,u$. There are $d=Lq$ outputs and $2^t d$ inputs so far.

On the easy side, for each of the at most $kp$ chosen lines and each $u$, send the sum of inputs using that line and index. Each reader forms the right sum with its own matrix coefficients. This costs at most $kpq$ bits. On the hard side, restrict to $J=\varnothing$. What remains is the block diagonal task with matrices $R^g$.

### Getting the dimensions right

Take $q=\lceil(\log L)^2\rceil$. Sections 9–9.1 show that some choice of the matrices costs $d-o(d)$ bits, even when readers can see inputs belonging to other blocks. We can require every matrix column to be nonzero. Indeed the probability of any zero column among independent random matrices is at most $Lq\,2^{-q}=o(1)$. Every expanded column is then active because its base vector is one at $a$. Add one private unit per output to both for surjectivity.

Since $kpq/d=k/p$, the easy fraction vanishes whenever $t=o(p)$. Even $t$ proportional to $\log d$ permits a polynomial input count. In that regime the construction costs $O(t\sqrt d\log d)$ on the easy side. These claims hold along the displayed sequence of dimensions.

### The size of the input list

Agreement through order $t$ with a global difference requires at least $2^t$ inputs. Indeed take a smallest distinguishing view of size $j>t$. Deleting any coordinate equalizes multiplicities. The difference counts alternate in sign as in §6.1, so each side must contain a full parity class of $2^{j-1}$ words.

*Notes.* The construction uses at most a factor $d$ above this bound before appending the units. When $t/\log d\to\infty$ and $t=o(p)$, even the leading exponential order of the list size is determined.

<!-- page -->

## 9. Why random blocks cost almost everything

This section gives the counting argument needed for §8. It is useful independently because separate hard tasks need not in general have additive broadcast costs.

**Lemma.** On $L$ groups of $q$ inputs and $q$ outputs each, take independent uniform binary square matrices $R^g$. Put $d=Lq$ and assume $q/\log d\to\infty$. With probability tending to one, every exact protocol needs $d-o(d)$ common bits. With $b$ bits its chance of getting the entire answer right on uniform inputs is at most $2^{b-d+o(d)}$.

Fix a wiring. Ignore readers with more than $T$ inputs, at most $d/T$ readers. At a single forced message fix arbitrary Boolean tables at all remaining readers. There are at most $(d+1)^d2^{d2^T}$ choices over all wirings and tables. For one choice let $Z$ count how many inputs give every retained answer correctly.

### Counting simultaneous successes

Expand $\mathbb E Z^K$ over ordered $K$-tuples of inputs. In each group these inputs form a $q\times K$ matrix. If it has rank $r$, there are at most $2^{qr+rK}$ possible such matrices, by factoring through $r$ dimensions. At $r$ independent columns, the outputs of $R^g$ are independent uniform $q$-vectors. Across groups these constraints are also independent.

For the fixed tuple the required table answers are already determined, even for readers assigned inputs from other groups. Every ignored reader costs at most $K$ constraints across the tuple. Consequently

$$
\mathbb E Z^K
\le 2^{Kd/T}\prod_{g=1}^L\sum_{r=0}^{\min(q,K)}
2^{qr+rK}\,2^{-qr}
\le 2^{Kd/T}\big[(K+1)2^{K^2}\big]^L .
$$

The cancellation of $qr$ is the important step. It accounts for inputs with dependencies as well as generic tuples.

*Notes.* This is a simplified version of the rank-moment proof in §3.3 of Local evidence and global computation. It deliberately uses a loose rank count to display the cancellation.

<!-- page -->

## 9.1. A uniform guarantee and a rank barrier

By Markov's inequality and a union bound, with probability at least $1-2^{-d}$ every choice from §9 satisfies

$$
\frac{\log\max(1,Z)}{d}\le
\frac1T+\frac{K}{q}+\frac{\log(K+1)}{qK}
+\frac{\log(d+1)+2^T+1}{K}.
$$

Choose $T=\lfloor(\log\log d)/2\rfloor$ and $K=\lceil\sqrt{q\log d}\rceil$. The right side tends to zero. Each possible message accounts for at most $2^{o(d)}$ successes on the entire input cube, proving both claims.

### A link to recovery codes

The construction in §8 arranges many ways to include the same point in a low-dimensional binary space. Two such ways meet only there. This resembles disjoint recovery sets in coding theory, where separate sets of coordinates can reconstruct the same symbol. The following calculation states exactly how far this mechanism can go.

Let $V$ be a binary subspace of dimension $r$ on $L$ coordinates. Suppose for each $i$ two vectors of $V$ have supports meeting precisely at $i$. Denote coordinatewise multiplication by $\ast$. Then every unit $e_i$ lies in the span of products $u\ast v$ for $u,v\in V$. For a basis $b_1,\ldots,b_r$, bilinearity and symmetry give

$$
L\le\dim\operatorname{span}\{b_i\ast b_j:i\le j\}
\le r(r+1)/2.
$$

This shows that the $\sqrt L$ order of the line span in §8 is optimal for this particular mechanism at fixed $t$. The odd list includes each individual whole line, so the argument applies to its actual span. The bound is on the base space, with no inference that every possible easy protocol must send that many bits.

> A construction that beats this square-root rank scale would have to use some other feature of the problem. The four-row theorem only forces a logarithmic price, so a substantial gap remains.

*Notes.* The product-space argument is closely related to the redundancy bound for linear codes with disjoint recovery sets. See the references at the end.


<!-- page -->

## 10. What optimal concealment looks like

The optimal one-bit threshold has a structural consequence. Assume the easy machine costs at most one bit, the hard machine costs $d-o(d)$ bits and $D\sim d^{3/2}$. In the notation of §2 we must have $s\sim d$. We now show that the affine geometry of §2.3 reflects a necessary incidence pattern.

**Rigidity at the threshold.** Orient the hard columns on the center rows by weighted majority as in §2. After deleting $o(d)$ rows, every pair of remaining rows lies in exactly one oriented column. Each such row occurs in $(1+o(1))\sqrt d$ columns. All but a vanishing fraction of the incidences are in columns of size $(1+o(1))\sqrt d$ on these rows.

### The equality conditions

If some $u_i$ vanishes, one parity suffices on the center. If some $e_i$ vanishes, the argument in §2.1 gives at most $(1/\sqrt2+o(1))s$ exceptional rows even at the threshold. Its subsequent counting step would then reduce the exceptional set to $O(\sqrt s)$. Both cases contradict the hard price.

Consequently $E\ge(W-2)/2$ while $W\ge s^2/D\sim\sqrt s$. The upper bound $E\le(1+o(1))s/(2W)$ therefore forces $W\sim\sqrt s$ and $E\sim W/2$. The positive half-integers $e_i$ must equal $1/2$ except on a set of total weight $o(\sqrt s)$, allowing one negative term as in §2.1. By Cauchy–Schwarz that set has $o(s)$ rows. Also

$$
\sum_i |u_i-\sqrt s|
\le\sqrt{D\left(\sum_i u_i-2s\sqrt s+sW\right)}
=o(s^{3/2}).
$$

Retain $s-o(s)$ rows where both $e_i=1/2$ and $u_i/\sqrt s\to1$ uniformly. Pair intersections now equal one. Column sizes $k$ on these rows satisfy $k\le(1+o(1))\sqrt s$ by the bound on $z$ in §2. Since $\sum k\sim s^{3/2}$ and $\sum k(k-1)\sim s^2$, the average $k$ seen by a random incidence is asymptotic to its upper bound. This proves the final assertion.

*Notes.* This gives pairwise balanced incidence and concentration of sizes. It does not classify the resulting designs up to isomorphism.

<!-- page -->

## 10.1. Triple views forbid the same optimum

Suppose $b\ge2$ is fixed and the price hidden by agreement through triples is $d-o(d)$. For $C=\lim D/d^{3/2}$, a necessary bound and a sufficient construction are

$$
\underbrace{\frac{\sqrt2}{\sqrt{2^b-1}}}_{\text{necessary lower bound}}
\ \le\ C_{\mathrm{triple}}(b)\ \le\
\underbrace{\frac{2}{\sqrt{2^{b-1}-1}}}_{\text{sufficient upper bound}}.
$$

Here $C_{\mathrm{triple}}(b)$ is the infimum of achievable limiting coefficients. All inputs may be required active. We do not determine the exact constant. The order of growth and the increased minimum relative to pair views follow from the two bounds.

### Why a pair design cannot simply be reused

Take a positive-proportion group of §3 with size $s$, and apply §2's weighted orientation. If any $u_i$ vanishes this whole group is cheap, impossible. Let $P$ consist of the rows with $e_i=1/2$. Their oriented supports meet pairwise in exactly one column. We show $|P|=o(d)$ whenever $C$ is finite.

Write each original hard sign entry as $z_j(1-2x_{ij})$, where $z_j$ is the common sign of column $j$ and $x_{ij}$ its oriented bit. Write $L=\sum_j z_j$ and let $S_I$ sum $z_j$ over columns in the common support of the rows in $I$. Use primed variables for the easy group, with its own common signs and at most one deviation per column. In particular $S'_I=0$ for $|I|\ge2$.

Equality of single sign sums gives $S_i-S'_i=(L-L')/2=\lambda$ for every row. Expand the product of three signs and use equality of its sums. Cancelling the single terms gives

$$
S_{ij}+S_{ik}+S_{jk}-2S_{ijk}=\lambda
$$

for every three distinct rows. The right side is the same for all triples. On $P$ each pair sum is the sign of its unique meeting column.

<!-- page -->

## 10.2. Three pair signs and a contradiction

If no column contains three members of $P$, each pair needs its own column, so $\binom{|P|}{2}\le D=O(d^{3/2})$ and $|P|=o(d)$.

Otherwise take three such members in a common column of sign $z$. The triple identity gives $\lambda=z$. If a fourth member of $P$ were outside that column, combine it with each of the three pairs inside. The triple intersection vanishes and the inside pair already contributes $z$. Thus the three signs linking the outsider to the insiders would be pairwise opposite, impossible.

Consequently all of $P$ belongs to one column, of weighted mass at most two. Cauchy–Schwarz gives $|P|^2\le2D$ in this case as well.

### The cost of the remaining rows

Rows with $e_i=0$ have disjoint oriented supports and so there are only $o(d)$ of them, or the hard task would save a positive fraction. Discard these, the set $P$, and at most one negative row. On the $s'=s-o(d)$ remaining rows we have $e_i\ge1$. Keep the original orientation and restrict the sums to these rows. With $W'=\sum w_i$ and $E'=\sum w_i e_i$, the exact identity from §2.1 gives

$$
W'(1+2E')\le(1+o(1))(s'+2E'),\qquad E'\ge W'.
$$

Indeed each column's restricted mass can only decrease and $W\to\infty$. Thus $W'\le(1+o(1))\sqrt{s'/2}$, requiring total row corrections at least $(\sqrt2-o(1))s^{3/2}$ in this group. Sum over at most $2^b-1$ positive-proportion nonzero groups and use convexity, as in §7. The zero group has negligible size.

### A one-bit upgrade from pairs to triples

Take the fully expensive pair construction for $b-1$. Append a marker row of zeros to both lists, then append the complement of every resulting column. All odd sign moments now vanish and all pair moments match. Every column is active, since the old ones were active and their complements carry the marker. The original columns span the old coordinates and the marker supplies the last dimension. The easy sender XORs each pair of input copies before running its protocol and sends one additional parity of the complemented inputs. Freezing those inputs preserves the hard lower bound. This proves sufficiency.

<!-- page -->

## 11. How much error changes the answer

Return to fixed $b$ and $D=O(d)$. At observation order $t\ge2$, put $f=H_t(b)$ from §3. Allow either at most $\delta d$ errors per input or at most that many on average under fair inputs. Define

$$
R(u)=\begin{cases}1-h_2(u)&0\le u\le1/2,\\0&u\ge1/2,\end{cases}
\qquad h_2(u)=-u\log u-(1-u)\log(1-u)
$$

on the binary entropy domain with $0\log0=0$.

**Theorem.** The supremum of the limiting upper price per output of the hard task, in either error model, is

$$
\boxed{f R(\delta/f)}
$$

with value zero for $f=0$. With $\lfloor\beta d\rfloor$ bits, let $p$ be the best probability of at most $\lfloor\delta d\rfloor$ errors. The supremum of the limiting upper exponent $-d^{-1}\log p$ is $[fR(\delta/f)-\beta]_+$.

### Why a fraction $f$ appears twice

The upper bounds of §§3–4 actually solve all but $l\le fd+o(d)$ answers with a bounded number of common parities. Send an approximation to the remaining $l$ answers using a Hamming cover of radius $e=\lfloor\delta d\rfloor$. If $V$ is its ball volume, taking $\lceil(2^l/V)(1+l\ln2)\rceil$ independent uniform centers leaves fewer than one word uncovered in expectation. Hence a deterministic cover of that size exists.

The logarithm of the size is at most $lR(e/l)+O(\log(l+1))$. Indeed for $e<l/2$ the binomial term at $e$ is within a factor $l+1$ of $2^{l h_2(e/l)}$ by considering the mode of a binomial law at bias $e/l$. A larger radius covers at least half the cube. The price is nondecreasing in $l$.

Truncate a worst-case protocol by keeping its most probable messages and mapping the rest arbitrarily to retained ones. Each discarded bit costs at most a factor two in success. This proves the upper bounds on both rate and exponent. Section 11.1 supplies matching examples.

<!-- page -->

## 11.1. Translating the graph cut into entropy

For any fixed $\eta>0$, the graph tasks of §§5–6 can expose at least $r\ge(f-\eta)d$ independent answer coordinates outside a set $S$ of owners by varying inputs owned in $S$. Choose $g$ large but fixed. Charge $b$ extra bits to remove masks. The resulting edge computation may have other inputs fixed at zero for a worst-case bound. For the uniform-input statement, keep all those inputs at their actual values and add back the sum of **all** tag masks. The change in the corrected answers on the designated edges is still the graph incidence map.

### A random displacement with no local trace

Take a uniform original input $X$. Choose an independent uniform $r$-bit displacement and one input change pattern inside the cut for each such displacement. The changed input $X'$ is uniform, and its projected corrected target is uniform independently of $X$. Given $X$, no local input changes at the projected readers. Each message forces a unique answer there.

With $B$ transmitted bits including any extra tag parities, at most $2^B V(r,e)$ targets can be answered within $e$ errors. For mean error $e$ the conditional entropy of the projected target given $X$ and the message is at most $r(1-R(e/r))$. This follows by recording the error vector, using entropy subadditivity and concavity of the capped entropy $1-R$. Thus $B\ge rR(e/r)$. Letting $\eta$ decrease to zero gives the two claimed suprema.

### The one-bit edge construction

For $b=1$ and pairs, use two equal classes of size $s\ge3$ and the edge construction at both tags, zero and one. Let $S_1$ be the class with label one. Repeat an edge as necessary to make the number of constructions divisible by $s-2$. Each construction contributes one extra zero on the hard side.

For each $s-2$ constructions add $s-2$ zero columns and every one-row omission of $S_1$ once to the easy side. Add $s-2$ full copies of $S_1$ and one singleton per member of $S_1$ to the hard side. Lengths, individual degrees and pair degrees of these two lists agree. Remove equal numbers of zeros. This supplies the missing graph case without changing the cut.

*Notes.* A rate of zero allows sublinear communication. An exponent of zero does not by itself specify the limiting probability of success.

<!-- page -->

## 11.2. A joint law for size and accuracy

For pair views we can extend §11 to every finite input coefficient $C=\lim D/d^{3/2}$. Inverting §7 with $m=2^b$, define

$$
f_b(C)=\min\left\{1,\max\left\{1-\frac1m,\
\max_{1\le k<m}\left(1-\frac{1-C^{2/3}k^{1/3}}{m-k}\right)\right\}\right\}.
$$

This is the upper envelope shown in the opening guide. The three answers are now given by a single function.

| Objective | Sharp asymptotic supremum |
|---|---|
| Exact price per row | $f=f_b(C)$ |
| Price with error fraction $\delta$ | $fR(\delta/f)$ |
| Exponent at rate $\beta$ | $[fR(\delta/f)-\beta]_+$ |

**Proof.** The necessity argument of §7 works if we replace price by the fraction left over after keeping the largest group with zero label or with limiting coefficient strictly below its own $s_g^{3/2}$ threshold. Within such a group all but $o(d)$ rows are computed by local wires and one parity. Thus the cover argument of §11 applies to at most $fd+o(d)$ remaining answers.

For the other direction, apply §7.4 and select independent projected target coordinates outside the chosen owners. Their number is at least $fd-o(d)$. Each displacement can be realized by changing graph inputs owned inside the cut together with $o(d)$ further inputs for the expensive groups. Conditional on an original uniform input, use these patterns to translate to any projected answer as in §11.1. Forced local answers can now move by $o(d)$ in Hamming distance. Adding $o(d)$ to either error allowance changes neither limiting expression.

At $C=0$, use a diagonal sequence of graph sizes increasing sufficiently slowly. When the coefficient used by a construction is smaller than prescribed, pad both lists with the same private unit columns. Freezing those columns preserves the exact lower bound, and translating inputs without changing them preserves the distributional proof.

*Notes.* For example, at one bit and $C=1/2$, the exact fraction is $2^{-2/3}$, about $0.630$. An allowed mean error of $0.1$ per output then reduces the sharp price to about $0.232$ bits per output.

<!-- page -->


<!-- part IV   /   STABILITY -->

## 12. One intersection at a time

For two output bits consider two discrepancies. The first is the largest total variation distance from the product of their marginals, over all product laws on the inputs. The second is the uniform fraction of starts where some goal fails under minimal edits, defined in §13. Prediction errors use uniform bits. Each predictor receives its own set of input positions and the sets are disjoint.

**Theorem.** Both discrepancies can be at most $\varepsilon$ while some prediction error is at least $1/4$ for every such assignment. The input dimension and each output's total influence satisfy

$$
D=O(\varepsilon^{-3/2}\log(1/\varepsilon)),\qquad
I=O(\log(1/\varepsilon)).
$$

Let $n=2^h$, $h\ge2$. Use $n$ square arrays of side $n$, with an independent $h$-bit word in each cell. Each reader has a private selector. The first can select any one row and the second any one column, specifying the array too. Each has $L=n^2$ lines. An active reader outputs the parity of the number of extreme words on its line, all zeros for the first and all ones for the second. An inactive selector dictates a constant. XOR $J=162$ independent copies for each reader.

### Why this helps

Condition on both selectors in one copy. Two lines share at most one word. In that cell the two flags are mutually exclusive. If the probabilities are $p,q$, their distance from independence is $2pq\le2\cdot4^{-h}$, since each bit contributes a factor at most $1/4$ to $pq$.

Replacing the flags by independent copies changes the pair of answers by at most that distance in total variation. Each conditional marginal depends only on its own selector. Averaging over independent selectors therefore gives the right independent law after replacement. Replacing successively across copies bounds the first discrepancy by $2J/n^2$, even with arbitrary product biases.

<!-- figure selector -->

*Figure 2.* Schematic of one copy. A row and a column in the same array share a single word. Private inputs select the lines. The next step limits which lines are reachable by a minimal edit.

<!-- page -->

## 13. Restricting the reachable lines

For each of the $L$ lines use a private word of length $k=64h$. Write $F(j)$ for the fair probability of weight at most $j$. Let $T$ be largest with $F(T)\le1/L$. Read the first word of weight at most $T$. At weight $T$ return one, at $T-1$ return zero, and below that activate its line. If none qualifies, return zero.

We have $T\ge24h$ by $F(3k/8)\le e^{-k/32}<1/L$. For this tail bound the centered weight has exponential moment at argument $-1/2$ equal to $\cosh(1/4)^k\le e^{k/32}$. For $j\ge T-2$ the ratio $F(j+1)/F(j)\le(k+1)/(j+1)\le3$ by adjacent binomial coefficients. Thus $F(T-2)>1/(27L)$ and each line activates with probability at least

$$
(1-1/L)^{L-1}/(27L)>1/(81L).
$$

### Which starts pass?

For a set of desired outputs, project all solutions with inclusion-minimal sets of input flips. The result should be exactly the desired outputs with inclusion-minimal sets of changed output bits. Both values of either bit are reachable by private selectors. So all goals pass if every minimal edit toggling one bit preserves the other. Indeed each desired neighbor is reachable with the other bit fixed. If the opposite corner competes with a neighbor, any edit to that corner contains a minimal edit reaching that neighbor.

A minimal toggle uses one copy. If it changes data, the final line must be active and its selector word initially had weight below $T$. Otherwise, holding other selector words at their final values, the route through weights $T,T-1$ offers both constants without data. The edit changes just one cell on the line, since one toggled flag suffices.

To disturb an active opposite line it must touch their intersection. That cell must initially be the other reader's extreme. To leave one's own extreme, one flip suffices and cannot reach the other extreme. Given the opposite line, only $n$ candidate lines intersect it. The line event depends only on private bits. The chance of a specified opposite extreme is $1/n$. Thus a union bound gives at most $2JnF(T)/n\le2J/n^2$ bad starts.

<!-- page -->

## 14. Why separate predictors still fail

Grant both predictors all selector words. On a selected line, call a cell incomplete if the reader lacks even one bit in it. For $r$ incomplete cells the expected absolute conditional mean of the output sign equals

$$
(1-2/n)^r\le e^{-2r/n}\le 1-(1-e^{-2})r/n.
$$

Indeed a known cell contributes absolute bias one. In an incomplete cell the conditional probability of its extreme is at most one half and averages to $1/n$. The absolute biases multiply by independence. The last inequality uses convexity on $[0,1]$.

Write $u$ for a reader's fraction of incomplete cells across all arrays of one copy. Every cell belongs to exactly one of that reader's lines. By the activation bound in §13, averaging over selectors gives expected absolute bias at most $1-(1-e^{-2})u/81$.

The two readers' fractions sum to at least one in each copy. Some reader's sum across copies is at least $J/2$. Once again biases multiply. For conditional sign mean $m$ the optimal error is $(1-|m|)/2$. Thus the worse error is at least

$$
\frac{1-\exp(-J(1-e^{-2})/162)}{2}>\frac14.
$$

### Accounting for the inputs

Influence sums the uniform probabilities that single input flips change an answer. Conditional on the selectors, each of the $nh$ bits on an active line has flip probability $2/n$. A selector bit matters only if its word has weight at most $T$ before or after the flip. Therefore each total influence is bounded by $J(2h+2kLF(T))\le J(2h+2k)$.

The input count is $J(hn^3+2k n^2)$. Taking the least $h\ge2$ with $2J/n^2\le\varepsilon$ proves the theorem.

The construction pays for the same line in two different ways. Even after fixing both selectors, statistical dependence comes from at most one cell. Under uniform starts only a small fraction of all possible line choices share any cell at all. The next question is whether changing the arrangement of lines can improve the exponent.

<!-- page -->

## 15. A matching bound for private selection

Partition shared bits into $N$ words of arbitrary lengths. Given their separate private inputs $a,b$, readers XOR private constants with flags on the words. Each flag is any event on that word, possibly empty. For each $a,b,i$ the two events on word $i$ must be disjoint. This includes §§12–14 by treating unselected flags as empty.

Suppose both discrepancies are at most $\varepsilon$ and every disjoint prediction has worse error at least $\delta$. Write $p_{ai},q_{bi}$ for uniform event probabilities. Fixing both private inputs and all other words gives $2p_{ai}q_{bi}\le\varepsilon$.

### A flow through the words

With uniform private masses $P_a,Q_b$, form a layered network from source through $a,i,b$ to sink. The four successive arc capacities are

$$
P_a,\quad P_a p_{ai},\quad Q_b q_{bi},\quad Q_b .
$$

Assign source-side words of any cut to the first reader and the rest to the second. Predict by ignoring unowned flags. Each private state pays its mass or the summed capacities of its omitted flags, either covering its error by a union bound. So max flow is at least $\delta$.

Divide incident flows by private masses to get $f_{ai}\le p_{ai}$ and $g_{bi}\le q_{bi}$ with respective row sums at most one. Their column averages equal the same throughputs $x_i$. Let $H=\sum_i(f_{ai}+g_{bi})$ over cells with both flows positive. Conditional failure probability is at least $1-e^{-H}$. If either event occurs, editing just that word minimally into the opposite event toggles both outputs and fails a literal goal.

Since $H\le2$, independence gives

$$
\sum_i x_i^2=\mathbb E\sum_i f_{ai}g_{bi}
\le\sqrt{\varepsilon/2}\,\mathbb E[H/2]
\le\frac{\varepsilon^{3/2}}{\sqrt2(1-e^{-2})}.
$$

Use the geometric mean bound twice. Since $\sum_i x_i\ge\delta$, Cauchy–Schwarz requires $\Omega(\delta^2\varepsilon^{-3/2})$ positive columns. Each such word has length at least $\tfrac12\log_2(2/\varepsilon)$ by the two nonempty event probabilities. This matches §12 for fixed separation in this class.

<!-- page -->

## 15.1. What if both outputs are increasing?

For fixed $\delta>0$, just the uniform statistical test forces $D=\Omega(1/(\varepsilon\ln(1/\varepsilon)))$ for increasing outputs. This follows from Talagrand's correlation inequality. Here is a proof using a weaker, coordinatewise estimate.

Represent inputs and outputs as signs. Let $T_r$ average over independently retaining each input with probability $r$ and resampling otherwise. On products of $j$ distinct signs it acts by $r^j$. For increasing $f,g$ the half differences $a_i,b_i$ across coordinate $i$ are indicators with means $\alpha_i,\beta_i$. Expanding in that orthonormal basis gives

$$
2\varepsilon\ge\operatorname{Cov}(f,g)
=\int_0^1\sum_i\mathbb E[a_i T_r b_i]\,dr.
$$

Each term is nonnegative. We use $\|T_{\sqrt r}u\|_2\le\|u\|_p$ for $p=1+r$. On one sign $x$, put $M=\mathbb E|A+xt|^p$. For $1<p<2$, differentiating twice gives

$$
(M^{2/p})''\ge2(p-1) M^{(2-p)/p}\mathbb E|A+xt|^{p-2}\ge2(p-1)
$$

by Jensen. The first derivative is continuous across isolated zeros. Integrate from zero to get $A^2+rB^2\le\|A+xB\|_p^2$. For more signs split $u=A+xB$ in the last one. By induction the squared left norm is bounded by

$$
\|A\|_p^2+r\|B\|_p^2\le\|A^2+rB^2\|_{p/2}
$$

by concavity after normalizing both summands. Apply the one-sign inequality pointwise. Endpoints follow by continuity.

For $w_i=\alpha_i\beta_i>0$ and $0\le r\le1/(8\ln(e/w_i))$, the variance of $T_{\sqrt r}a_i$ is at most $\alpha_i^{2/p}-\alpha_i^2\le\alpha_i^2/2$. Likewise for $b_i$. Since $T_r=T_{\sqrt r}^2$ with self-adjoint factors, Cauchy–Schwarz gives $\mathbb E[a_i T_r b_i]\ge w_i/2$.

Assign each bit to its more sensitive reader. Refreshing the omitted signs costs at most half their summed influences by a union bound, so $\sum_i\sqrt{w_i}\ge2\delta$. Integrating, then using convexity of $w/\ln(e/w)$ and Cauchy–Schwarz, gives

$$
2\varepsilon\ge\frac{4\delta^2}{16D\ln(eD^2/(4\delta^2))}.
$$

This proves the claim.

<!-- page -->

## 15.2. An increasing example

For some fixed positive separation, increasing outputs achieve the dimension in §12. Use one copy. Replace parity by OR of the all-one flags along a row and OR of all-zero flags along a column. At either selector return one if all weights exceed $T$. Activate a line if its weight equals $T$ and all others exceed $T$. Otherwise return zero. Private bits alone can force either constant.

Both raw answers increase with their selector bits. Increasing a weight from an active state can only retain the line or give constant one. Complement the second answer and its private inputs. Both outputs are now increasing. These reflections preserve all tests, so analyze the raw answers.

### Edits in either direction

The statistical bound is unchanged. In a minimal edit using data, the final line must be active. To raise an answer, selector weights can only increase, since removing any downward selector flip preserves success. The selected weight was therefore initially at most $T$, and one newly extreme cell suffices. This gives the same bad-start bound $2/n^2$ as §13.

To lower an answer, fix its final selector. The data edits must destroy every initial extreme on that final line. One flip per such cell suffices, so minimality forbids anything else. No opposite extreme changes, even when the selected line moves.

### Prediction

For large $h$ we have $T<28h$, since the fair mass at $28h$ is at least $(7/9)^{4h}/(64h+1)>1/L$ by stepping down from the central binomial term. The same adjacent ratios give mass at $T$ at least $2F(T)/9$. Each line thus activates with probability $\Omega(1/L)$.

For an incomplete cell let $z$ be the conditional flag probability. Since $z\le1/2$ and $\mathbb E z=1/n$, we have $\mathbb E(1-z)^2\le1-3/(2n)$. In a complete cell this moment is $1-1/n$. Multiplying over the line, the expected conditional variance of the OR is at least

$$
(1-1/n)^n(1-e^{-r/(2n)})=\Omega(r/n)
$$

for $r$ incomplete cells. This lower bounds prediction error. Averaging as in §14 gives a constant error for one reader.

<!-- page -->

## 15.3. The same barrier for sparse OR events

The flow argument from §15 can also cover the increasing construction. Allow each selector to output a private constant or the OR of its flags, with a possible complement. For the raw flags require the following inequalities at each pair of private states.

$$
\sum_i p_{ai}\le1,\qquad \sum_i q_{bi}\le1,\qquad
p_{ai}+q_{bi}\le1/2\quad\text{for every }i.
$$

Represent a constant answer using empty flags and an appropriate complement. Require disjoint events on each shared word as before. Section 15.2 satisfies the conditions since each selected line has $n$ flags of probability $1/n$ and $n\ge4$.

### Isolating one event

For a fixed pair of selectors one can freeze all other words outside both events, so $2p_{ai}q_{bi}\le\varepsilon$ as in §15. Omitting a flag changes the output only when that flag occurs. Thus the same cut and flow argument gives throughputs $x_i$ of total mass at least $\delta$.

At fixed selectors use $H$ from §15. The probability that every flag on both sides is absent is

$$
\prod_i(1-p_{ai}-q_{bi})\ge
\exp\left(-2\sum_i(p_{ai}+q_{bi})\right)\ge e^{-4}.
$$

Here $\ln(1-x)\ge-2x$ up to $1/2$. For each word with both flows positive, consider either event occurring there with every other word silent. These cases are disjoint across words. Their total probability is at least $e^{-4}H$. Each forces a failed literal by the same minimal edit between events. Any private complements just rename the requested values.

It follows that $\mathbb E H\le e^4\varepsilon$. The collision count of §15 again requires $\Omega(\delta^2\varepsilon^{-3/2})$ positive words, each of length at least $\tfrac12\log(2/\varepsilon)$.

> Both parity and OR now have matching size estimates for these specified classes. The lower bounds rely on the private selections, separate shared words and disjoint events. Removing those hypotheses is an open problem here.

<!-- page -->


<!-- part V   /   LEGAL STATE SPACES -->

## 16. When a larger destination forces a smaller one

Take finite legal subsets $X,Y$ of Boolean cubes and an onto map $\pi:X\to Y$. The interval $[x,z]$ consists of legal words agreeing wherever $x,z$ agree. From $x$, an offered word $z$ is minimal if no other offer lies in $[x,z]$.

A goal $G\subseteq Y$ passes if projecting the minima of $\pi^{-1}G$ gives the minima of $G$ from $a=\pi(x)$. Write $T(Y)$ for the least goal size through which passing at every start guarantees every goal, uniformly over $X,\pi$.

Suppose pairs pass. For every lift $z$ of $v$, its image $C_z=\pi([x,z])$ contains $I=[a,v]$. Otherwise a minimal lift inside $[x,z]$ survives against a missing member of $I$. Apply this coverage property between points of $[x,z]$ to see that $C_z$ is convex, meaning closed under intervals.

A minimal lift image avoids

$$
U_a(v)=\{c\ne v:v\in[a,c]\},
$$

since an earlier lift of $c$ would force an earlier lift of $v$. Call $v$ attained if some lift has $C_z=I$. Descending to a minimal one retains equality. Attainment supplies every required minimum, and coverage removes every dominated offer.

### Two ways to certify attainment

Count the minimal strict convex extensions of $I$ avoiding $U_a(v)$, writing $k(a,v)$ for their number. If attainment fails, every minimal lift image contains one such extension. Offer $v$ and one new point from each extension. The abstract minimum $v$ disappears, witnessed by at most $1+k(a,v)$ offers.

There is a second test. Draw $v\to y$ at start $a$ if $v\in[a,y]$, $v\ne y$, and no such extension fits in $[a,y]$. If $y$ is attained, descend inside its exact interval to a minimal lift of $v$. Its image cannot strictly extend $I$. So failure of attainment travels forward along every arrow.

<!-- page -->

## 17. An additive upper bound

Let $R(Y)$ be the largest $k(a,v)$ at a vertex $v$ with no outgoing arrow, maximizing over all starts $a$. Arrows strictly enlarge intervals, so every failure reaches such a vertex. Section 16 gives

$$
T(Y)\le\max\{2,1+R(Y)\}.
$$

**Theorem.** For all finite nonempty legal spaces,

$$
R(Y\times Z)=R(Y)+R(Z).
$$

Every nonempty convex set in a product is a product of convex sets. Intervals are products, so the set contains all coordinate mixtures of its points. Its projections are convex by the same interval rule.

Hence a minimal strict extension enlarges just one factor. If one projection contains a forbidden point, combining it with the other target coordinate gives a forbidden point of the product. Conversely every forbidden point in the product has a forbidden component. The minimal admissible extensions are therefore precisely the single-factor ones. Their counts add.

An arrow moving in just one factor exists exactly when it exists there separately. Moreover any arrow moving in both factors gives arrows in both, since a fitting extension in either factor would fit in the product. Thus the terminal vertices are exactly products of terminal vertices. Taking maxima proves the formula.

### A lower bound that survives deletion

Restrict $Y$ to $W\subseteq Y$ and $X$ to $\pi^{-1}W$. At retained starts every goal in $W$ offers exactly the same words as before. Comparing two offers uses just the endpoints and the candidate between them. Consequently every such goal has exactly its old outcome.

A witness to $T(Y)\ge s$ therefore survives whenever the start label and all $s$ labels of its first failing goal survive. All smaller goals still pass. This allows us to build the witness in a larger space where the geometry is simpler.

<!-- page -->

## 18. Two full ends and a narrow middle

Take a chain of levels, encoded by nested prefixes of ones. At each end keep one or two consecutive full layers of an $n$-bit cube. Between them keep any positive number of layers with only the empty support. Call the resulting legal space $Y$.

**Theorem.** $R(Y)=1$, regardless of the cube dimension or length of the middle.

Take start $(i,A)$ and target $(j,B)$ in level and support coordinates. If $j$ is a middle level, extend through it to the first full level beyond it at empty support. If the start differs, this gives an arrow. Indeed an extra in the enlarged interval at a middle level beyond $j$ is forbidden. Any extra at the new full level forces its empty support by convexity with the target. This too is forbidden. Equal start and target have $k=0$.

### Targets in full layers

By reversal assume $i\le j$. For a full target layer, a convex extension avoiding forbidden points cannot vary any cube bit on which $A,B$ agree. Otherwise it contains the corresponding single flip at the target. Extras therefore have level below $i$ or above $j$.

A full layer above $j$ cannot contain an extra. It would force support $B$ there, which is forbidden. A middle extra above $j$ forces the first middle point. Then $j$ is at the left end and no extra can lie below $i$. If $i<j$, $i$ is the first level. If $i=j$, a preceding layer is full and would force $B$ there, again forbidden.

For extras below $i$, a full layer at $i-1$ forces $(i-1,A)$. Suppose $i-1$ is in the middle. If $A\cap B$ is empty, the original interval contains $(i,\varnothing)$, so all earlier extras force $(i-1,\varnothing)$. Otherwise the shared ones exclude every middle point. Then $i$ is the first right layer. For any earlier extra $t$ in the left layers, $[(i,A),t]$ contains $(h,A)$ at the last left level $h$.

Thus all possible extras force a common new point whenever any exist. Two minimal extensions sharing a new point coincide by intersection, so $k\le1$. For equality start at the second level with empty support and target the first with all cube bits set. The target has no successor and the third level supplies a strict extension.

<!-- page -->

## 19. Exact composition for the new family

Let $Y_1,\ldots,Y_s$ be spaces from §18. Allow also connected block graphs $B_j$ with at least three vertices, formed by gluing cliques at single vertices and encoded so that intervals are their unique shortest paths. Put $K_j=\max k(a,v)$ in $B_j$. With at least one factor,

$$
T\left(\prod_i Y_i\times\prod_j B_j\right)
=1+s+\sum_j K_j.
$$

The upper bound follows from §§17–18 since $R(B_j)\le K_j$.

### Which labels must survive?

Use the construction in *Local evidence and global computation*, §§17–20. For a product of block graphs it gives a first failure with $1+\sum K_j$ offers. Each factor has a chosen start, target and $K_j$ rivals. The goal consists of the target tuple and the rivals taken one at a time, with all other coordinates at their starts. For a chain of at least three levels, $K=1$.

Temporarily fill in all missing cube layers. Apply this construction to the level chains and block graphs, and take the product of the map with the identity on all cube bits. Choose every cube support empty throughout the witness. Why does adjoining the identity preserve passing all smaller goals? For a start with cube coordinate $u$ and offer $(v,w)$, discard offers whose cube coordinate lies outside $[u,w]$. A second offer with first coordinate $v$ in this interval eliminates $(v,w)$ on both sides. Otherwise project the retained goal onto its first coordinates. A lift of $(v,w)$ survives exactly when its first coordinate survives in that projected goal, and likewise for abstract minimality. The projected goal is no larger.

Restrict to the desired layers. Every witness label remains, so §17 gives the matching lower bound.

### The seven-state case

In §16 of the earlier note the three special bits $(r,p,q)$ take the values $100,000,010,011$ in chain order. Only the third level restricts the remaining bits to empty support. With one remaining bit there are seven states. Its product with a three-point path has threshold **three**. More generally $s$ such factors have threshold $s+1$, even though the earlier unpropagated count grows without bound.

<!-- page -->

## 20. A cycle that no lift can realize

Convexity does not capture all the constraints on an interval image. Fix a start label $a$, a target $v$, and a convex candidate image $C$ containing $[a,v]$ and avoiding $U_a(v)$. Form a directed graph on $C\setminus\{v\}$. For distinct $p,q$ draw $p\to q$ when some $r\in C$ and $d\in[a,r]$ satisfy

$$
q\in[p,r],\qquad v\in[q,d].
$$

These edges refer to intermediate labels inside a single image. The arrows in §16 concern different destinations from a common start.

**Theorem.** Under coverage, the graph of every minimal lift image is acyclic.

Normalize the detailed start to empty support. Let $z$ be a minimal lift of $v$ with image $C$. Fix any representative $s$ of $p$ below $z$. Choose a representative $t$ of $r$ below or equal to $z$. Coverage gives a representative $u$ of $q$ between $s,t$ and a representative $h$ of $d$ below or equal to $t$.

Coverage between $u,h$ forces a representative of $v$ there. It must be $z$, by minimality. Thus $u\cup t=z$. The bits of $s$ outside $t$ must belong to $u$. The bits of $s$ inside $t$ also belong to $u$ because $u\in[s,t]$. Hence

$$
s\subsetneq u\subsetneq z.
$$

Each directed edge forces strict progress starting from **any** representative. A cycle would give an infinite strictly increasing sequence inside a finite interval.

### A two-cycle to look for

Normalize the abstract start to empty support and write $V$ for the target. For distinct $i,j\in V$ and $f\notin V$, put

$$
Q_i=V\setminus\{i\},\qquad U_i=Q_i\cup\{f\},
$$

and similarly for $j$. If all four labels occur in $C$, then $Q_i\to U_i$ via $r=U_j,d=Q_j$, and $U_i\to Q_i$ via $r=d=Q_j$. The candidate image is impossible.

<!-- page -->

## 20.1. The stronger bound still adds

Discard the minimal extensions whose graph in §20 has a cycle. Repeat §§16–17 with the surviving list, using it both to count extensions and to decide where failure propagates. Call the new maximum at terminal vertices $R_*(Y)$.

Every minimal lift image strictly larger than the basic interval contains a surviving extension. Indeed it contains some minimal extension, and every cycle there would remain a cycle in the larger image. Thus

$$
T(Y)\le\max\{2,1+R_*(Y)\}.
$$

### Why a product cannot create a new cycle

Normalize the abstract start to zero. Along an edge $p\to q$, no target bit already present in $p$ can disappear. If it did, $q\in[p,r]$ would force the bit absent from $r$, hence from $d\subseteq r$, violating $v\in[q,d]$. Along a cycle all target bits therefore stay fixed.

Consider a product extension. Its unchanged factors are basic intervals and all its factors avoid their forbidden points. Project a cycle onto a coordinate in which it moves. Its projection can never equal the factor target. Otherwise it would contain every target bit throughout, and avoidance would force that coordinate to be constant. Dropping stationary steps leaves a nonempty closed directed walk in the factor graph, since the edge conditions project. A basic interval cannot have such a walk, as its vertices use only target bits.

Conversely any cycle in a factor extension lifts by setting the other coordinates to their target values in all labels and witnesses. Hence the surviving extensions are exactly the single-factor survivors. The same terminal-vertex argument as in §17 gives

$$
R_*(Y\times Z)=R_*(Y)+R_*(Z).
$$

One useful test for terminality follows already from §16. If a bit shared by start and target can be flipped legally at the target, that flip gives an arrow. Every extra inside the enlarged interval must differ on this bit and so forces the forbidden flip by convexity.

<!-- page -->

## 20.2. Removing a code from a cube

**Theorem.** Delete a set of words at pairwise Hamming distance at least three from a Boolean cube of dimension $D\ge3$. The remaining legal space has $R_*=0$. In particular every Cartesian power needs only pair tests.

A target has at most one missing neighbor. At a terminal pair every shared bit must point toward a missing neighbor by §20.1. With no shared bit the basic interval already fills the legal space. Otherwise there is exactly one shared bit $f$. Translate the start to zero. The target is now the set $V$ of all bits except $f$, and the deleted neighbor is the all-ones word.

### An extra forces a square

Suppose an extension contains a new word $t$. It must use $f$ and miss some $i\in V$. Choose any $j\in V$ different from $i$. All words at distance one or two from the deleted neighbor are present. Using the notation of §20, convexity forces

$$
U_i\in[t,V],\qquad
U_i\setminus\{j\}\in[\varnothing,U_i],\qquad
U_j\in[U_i\setminus\{j\},V].
$$

The basic interval already contains $Q_i,Q_j$. This gives the forbidden two-cycle.

With one deleted word the earlier bound has $R=1$. Start at its antipode and target a neighbor of the deletion. There is no farther destination. Every strict extension contains all $U_i$ by the preceding argument, so there is exactly one minimal extension. The same argument bounds every other terminal pair.

### A consequence for composition

Adjoining any number of these factors to a product in §19 leaves its exact threshold unchanged. For the upper bound use §20.1, since deleting extensions can only add propagation arrows and reduce counts. For the lower bound tensor the old witness with the identity as in §19 and keep the added coordinates fixed.

<!-- page -->

## 20.3. An unbounded gap after propagation

The improvement can be arbitrarily large in a single space. Split the bits into blocks $A,B$ of sizes $m\ge2$ and $n\ge3$. Keep every word except that whenever $B$ is constant, $A$ must also be constant. Then

$$
R(Y)=m,\qquad R_*(Y)=0,\qquad T(Y)=2.
$$

### Where can a terminal pair occur?

If the target has nonconstant $B$, every flip in $A$ is legal. At most one flip in $B$ is missing. That requires nonconstant $A$ and exactly one exceptional bit in $B$. If it were shared with the start, every other bit would have to change by the terminality test. This would make the start illegal, with constant $B$ and nonconstant $A$. Thus no extension is possible here.

If the target has constant $B$, its $A$ is constant too. Every flip of $B$ is legal, so the start has the opposite constant $B$. Its $A$ must be constant. If both blocks change the interval fills the space. Otherwise complement whole blocks to make the start zero and the target the support $V$ consisting of all $B$ bits.

### Counting the surviving possibilities

Every extra $t$ uses some bit $f$ in $A$ and omits some $i$ in $B$, since a word containing $V$ is forbidden. For each other $j$ in $B$, the argument in §20.2 forces $U_i,U_j$. All intermediate words used there are legal because $n\ge3$. Thus no extension survives.

Before filtering, the words using no $A$ bit except possibly $f$ form a strict convex extension avoiding forbidden points. These $m$ extensions meet pairwise in the basic interval. Every admissible extension contains all $U_i$ for at least one $f$, so two minimal ones associated with the same $f$ coincide. This gives exactly $m$.

The only farther word is all ones. Its interval contains every extension, so this pair is terminal for the original rule. Finally a detailed chain listing zero and then two distinct singleton $B$ bits first gives a failing pair. This proves equality.

<!-- page -->

## 20.4. A smaller set of tests

Call $p,q$ adjacent when $[p,q]=\{p,q\}$ and $p\ne q$. These pairs alone suffice to certify coverage, for every finite legal space.

Fix a detailed start $x$ projecting to $a$. Order abstract labels by inclusion of their change supports from $a$. Every immediate predecessor $p$ of $q$ in this order is adjacent to $q$, since any third point between them would lie strictly between them in the order.

Take any lift $z$ of $q$. If $p$ were absent from the image of $[x,z]$, descend inside that interval to a minimal lift of $q$. It would survive the adjacent pair despite $p$ being preferred. Thus every immediate predecessor has a lift below $z$. Repeat down a chain of immediate predecessors to obtain a lift of any label in $[a,q]$. This proves coverage.

### Completing the test

At each abstract start $a$, take each terminal destination in the filtered rule of §20.1. If there are surviving extensions, form one goal comprising the destination and one new label from each surviving extension. Test it from every detailed start over $a$.

The edge tests already supply coverage. The selected goals then force attainment at every terminal destination. Backward induction along the arrows of §16 gives attainment everywhere. If $R_*=0$, only the edge tests are needed.

### How many pairs remain?

Delete $h$ words at pairwise distance at least three from a $D$-cube, $D\ge3$. Adjacency among the remaining labels coincides with ordinary unit edges. For two labels differing in at least two positions, flip either of two differing bits at the first label. The two resulting intermediate words have distance two, so at least one remains.

Each deletion removes $D$ distinct edges. By §20.2 a complete test therefore uses just

$$
D(2^{D-1}-h)
$$

distinct goals, each checked at every start. This counts a sufficient set without claiming it is minimal.

<!-- page -->

<!-- part VI   /   RESULTS AND SCOPE -->

## 21. What happened to the four questions?

**One bit against linear input size.** Solved. The upper price is $d/2+O(1)$ at $D=O(d)$ and the earlier example reaches $d/2$. The sharp order for concealing $d-o(d)$ behind one bit is $d^{3/2}$ with leading constant one. The argument also identifies the structure of nearly optimal examples.

**Four-output observation.** Solved. Any fixed observation order permits $o(d)$ versus $d-o(d)$ with linearly many active inputs. At a fixed easy budget, four-output agreement forces bounded cost even if we drop the restriction on the number of inputs. The quantifiers on the budget are essential.

**Simultaneous near independence and rare bad edits.** Partially solved. At fixed positive prediction separation the upper dimension drops from $O(\varepsilon^{-2}\log(1/\varepsilon))$ in the previous note to $O(\varepsilon^{-3/2}\log(1/\varepsilon))$. Sections 15 and 15.3 match the latter order for specified private-selection models. For general Boolean maps the previous lower bound remains only $\Omega(l^2/\log l)$ with $l=\log(1/\varepsilon)$, from the separation of two derivative supports and concentration on the cube.

**Composition of legal spaces.** Solved for the proposed seven-state example, all its powers, and the mixed products of §19. A new necessary condition on lift images yields a second additive upper bound. Equality for arbitrary legal spaces remains open.

### A common proof pattern

A useful route through these results begins by looking for a quantity that cannot be negative. In §4 it is the number of pairs of necessary local corrections. In §15 it is a collision of two units of flow routed through the same word. In §20 a strict inclusion of supports records progress. In each case one can now ask whether observations force the quantity to vanish, keep it small, or force progress around a cycle. The answers translate local information into a global restriction.

*Notes.* A proof of the prior product-of-block-graphs lemma used in §19 is included as a separate background text in the source package.

<!-- page -->

## 22. Problems opened by these results

### The first unresolved fixed-order scale

How small can the easy price be if four-output views agree, $D=O(d)$ and the hard price approaches $d$? We have

$$
\log d-O(1)\ \le\ B_{\rm easy}\ \le\ O(\sqrt d\log d)
$$

in the sense of a necessary lower bound and an existence construction. The upper bound comes from two whole lines meeting in a singleton. Their products already span the base coordinates. A sharper general converse would need to explain why that mechanism, or a different expensive one, is unavoidable.

### The triple threshold

At a two-bit budget §10.1 leaves the leading coefficient for near-full concealment between $\sqrt{2/3}$ and $2$. A design with only one occurrence of each pair cannot reach its pairwise optimum while respecting the triple sign identity. The first candidate to test is a design with two occurrences of each pair and opposite signs. Can the two occurrences be arranged without duplicating the entire design?

### The role of the outcome aggregator

The lower bounds of §§15 and 15.3 depend on the ability to isolate a shared word. What other Boolean functions of the flags allow this? For majority, a shared word is decisive only near a threshold of the remaining votes. An analogous proof would have to charge flow for this additional event.

### Are acyclic images realizable?

For a finite legal space enumerate each candidate image passing the cycle test of §20. A minimal counterexample to sufficiency would be a surviving extension that cannot occur as any minimal lift image in any coverage-preserving map. A stronger goal is to realize several survivors simultaneously, as the product constructions require. Either conclusion would improve the current understanding of $R_*$.

> The observation order, size of the input alphabet and communication budget can be varied separately. A theorem that holds after one is fixed can fail when that parameter grows.

<!-- page -->

## 23. Finite checks and evidence

The seven standard-library Python suites reproduce the following checks. Run `python3 check.py` in the extracted package. The captured transcript includes individual counts. The graphical companion has a separate JavaScript check.

| Suite | Selected finite checks |
|---|---|
| `trade2.py` | 2,881,200 matched pairs at $d=2401$ |
| `trade2b.py` | 25 local tag families, 31,683 pairs with external representatives |
| `graph2.py` | 22 graph examples, both zero repairs, marker augmentation |
| `plane.py` | 323,054 moments, 8,360 quartic tests and 568 weighted cases |
| `stab2.py` | 500 flow networks, 28,224 increasing pairs on four inputs |
| `geo2.py` | 48 layer spaces and 4,606 ordered pairs in five products |
| `geo2cycle.py` | 15,328 minimal-lift intervals across 1,216 covering maps |

### What the checks establish

The $d=2401$ example has 150,924 active inputs. The program checks nested finite-field incidence and integer balancing, using 113 triangle substitutions. Separately a 17-row packing is tested against 131,072 targets. These are finite tests of the identities. The argument giving $o(d)$ flips is probabilistic and asymptotic.

At observation order four the finite-plane program checks a core of 800 inputs and 50 outputs on all nonempty row sets of size at most four. At order five it uses 25 outputs. It checks ranks and actual projected moments. No claim is made that the small random blocks realize the asymptotic lower bound.

The selector programs check fair binomial tails through $h=128$, reduced edit tables, event pairs, and flow inequalities. The largest networks in the proofs are handled symbolically. The geometry suite checks every map of a four-state square into the eight-word cube with its legal image, plus selected families of larger examples.

*Notes.* The finite calculations test specific identities and examples. The arguments have not undergone independent review or formal verification. The interactive script was tested with a local document model. Its browser layout was not visually inspected.

<!-- page -->

## 24. Mathematical connections

The references below locate methods and neighboring models. They are a selective reading list. The extremal questions are posed here with fixed input ownership and anonymous column views. Transferring any claim to a different model requires checking those assumptions.

### Combinatorics and computation

**[1]** E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov. On the volumes and affine types of trades. A trade preserves incidence counts through a fixed order. Sections 6.1 and 8 use elementary alternating differences to exhibit and detect this structure.

**[2]** V. K. Mareedu and P. Krishnan. Uniprior Index Coding. Compare the role of private side information. In our model the assignment is optimized, and a requested answer can be a parity of the entire input.

**[3]** S. Rao and A. Vardy. Lower Bound on the Redundancy of PIR Codes. An entry into the square-root bounds associated with disjoint recovery. The direct dimension argument of §9.1 applies to the whole-line mechanism used here.

**[4]** M. Giulietti, A. Sabatini and M. Timpanella. PIR codes from combinatorial structures. The partial packing viewpoint also motivates looking for sets with controlled intersections in §§2 and 8.

### Probability and information

**[5]** Stanford EE376A. Information theory notes. Binary rate–distortion and the use of error vectors to bound conditional entropy underlie §11.

**[6]** G. Kalai, N. Keller and E. Mossel. On the correlation of increasing families. See the discussion of Talagrand's correlation inequality. Section 15.1 derives the weaker coordinatewise estimate needed here.

### Within the series

**[7]** *Local evidence and global computation*. The one-bit pair, rank counting method, earlier dimension estimates and constructions for products of block graphs originate in that note. The proof of §19 uses its product witness. The remaining main arguments here are supplied directly.

*Notes.* No claim is made that the links above exhaust related work. Verification of priority and comparative novelty remains a separate task.
