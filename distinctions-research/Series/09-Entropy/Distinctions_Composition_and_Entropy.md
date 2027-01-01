<!-- part RESEARCH NOTE   /   DECEMBER 2026 -->

# Composition and the entropy cone

**What can we learn about a collection of computations by measuring every small group of them?**

Imagine a room full of readers, each with one bit. Choose two readers. Ask the first for the sum of their bits modulo two. Everyone else simply reports their own bit. Every task in the first part of this note has this form. Any one type, repeated a million times, costs exactly a million public bits.

We can arrange these tasks so that **every mixture of up to a thousand distinct types** still costs one bit per instance, at every length. Yet the limiting cost across all mixtures cannot be expressed as the maximum of any finite list of linear formulas.

<!-- figure opening -->

*Figure 1.* Every arrow represents a task. Its tail wants a bit held by its head. On the left the three types together cost three bits per repetition. Closing the cycle saves one bit. The theorem allows arbitrarily large thresholds for the first detectable cooperation.

### Two results about the cost of computing together

**I. Mixtures of simple tasks.** A fixed finite family realizes the closed entropy cone as a linear section of a set of optimal mixtures. For four variables the construction uses 102 readers and 870 elementary task types before subdivision. On one mixture, arbitrary codes outperform binary linear codes by a positive amount per repetition.

**II. Repetitions of one task.** For unit triangular binary matrices, two ones per row suffice for an elementary formula. At three ones per row and column, finite attainment becomes undecidable, even given the limiting rate and a one-bit bound on overhead. This resolves the exact-cost version of the sparsity question from *The last bit*.

*Notes.* Research draft. The arguments combine established ideas in network coding, entropy and finite geometry. Sections 12–13 discuss scope, sources and remaining questions. No publication priority is assumed.

<!-- page -->

<!-- part I   /   MIXTURES OF ELEMENTARY TASKS -->

## 1. What changes when the tasks change?

There are $D$ readers. In one instance the sender knows all of $x\in\mathbb F_2^D$. Reader $i$ knows only $x_i$ and needs $(Ax)_i$. For a batch of instances the sequence of matrices is public. The sender broadcasts one fixed-length binary message. Each reader may process all its own bits together. The price is the minimum number of public bits that makes every answer correct on every input. Functions can be nonlinear. Logs are binary.

For a directed edge $u\to v$ with $u\ne v$, take $A=I+E_{uv}$, where $E_{uv}$ has just one nonzero entry. Removing the known diagonal leaves a single demand for $x_v$ by reader $u$. Use $m_e$ instances of type $e$ for each edge. Collect their demanded bits as one word on $e$. Write $B(m)$ for the price and $|m|=\sum_e m_e$.

### A cycle has an exact price

On a directed cycle of any length $k\ge2$,

$$
B(m)=\sum_{i=1}^k m_i-\min_i m_i.
$$

Pair up one bit from every edge, as often as possible. In each such group send successive differences along a path through the $k$ bits. Every reader on the cycle knows one bit and can recover all of them. Send the leftovers directly.

Conversely, fix the message, and fix all private bits other than the edge words. The word on a shortest edge determines every other word on correctly decoded inputs, by following the cycle. There are at most $2^{\min m_i}$ successful assignments per message. Counting messages proves the formula.

> Compare a cycle of $k$ types with a directed path of $k$ types on the same number of readers, adding one idle reader to the cycle. All mixtures omitting a type have identical prices in the two systems. With $n$ copies of every type the prices differ by $n$ bits.

An acyclic graph costs $|m|$. With side bits fixed, the message determines every active word in topological order. A constant number of exceptional copies of one type can therefore save only a constant number of bits on this cycle.

<!-- page -->

## 2. Counting consistent edge assignments

For each vertex take a deterministic rule sending its incoming words to its outgoing words. Call a complete edge assignment consistent if every rule is satisfied. Let $C(m)$ be the largest possible number of consistent assignments over choices of the rules. A zero-length edge carries a single possible word.

**Lemma.** For $s=|m|$,

$$
s-\log C(m)\ \le B(m)\ \le s-\log C(m)+O(\log(s+2)).
$$

Indeed at one message fix all other private bits. Every reader knows exactly the incoming words on its incident task instances and needs every outgoing word. Thus the message covers at most $C(m)$ assignments. The converse direction uses a maximizing set of assignments. Any binary translate works as well, since local rules can subtract and restore the fixed shifts. With $M$ random independent translates the expected number of uncovered inputs is at most $2^s\exp(-MC(m)/2^s)$. Take $M=\lceil(s+1)2^s/C(m)\rceil$ and send a covering index.

### The asymptotic function

For a real vector $c\ge0$ of edge counts per unit of scale, define

$$
\gamma(c)=\lim_{n\to\infty}\frac{\log C(\lfloor nc\rfloor)}n,\qquad
b(c)=\lim_{n\to\infty}\frac{B(\lfloor nc\rfloor)}n
=|c|-\gamma(c).
$$

Concatenation gives superadditivity of $\log C$. Adding a bit can leave it fixed by ignoring the bit and requiring zero. It can raise it by at most one, by fixing that bit to its more frequent value on a maximizing set and hardwiring this value. The same argument handles any set of removed bits.

Thus the first limit exists by superadditivity along the rounded ray, and $\gamma$ is 1-Lipschitz in the sum norm. It is homogeneous by integer rescaling, then rational rescaling and continuity. It is concave by concatenation. In particular $b$ is convex, and rounding by a bounded number of bits is harmless.

*Notes.* The graph formulation belongs to the tradition of guessing games and network coding [1]. The normalization is by $n$. Divide by $|c|$ for bits per actual task at a nonzero mixture.

<!-- page -->

## 3. Embedding the entropy cone

Let $h$ be a normalized, monotone set function on subsets of $[d]$, $d\ge2$. Thus $h_\varnothing=0$ and $0\le h_A\le h_B$ if $A\subseteq B$. Write $T=h_{[d]}$ and $h_i=h_{\{i\}}$. The closed entropy cone $\mathcal E_d$ is the closure of positive multiples of the vectors of joint entropies of finite random variables.

**Theorem.** There is a fixed directed graph and a linear assignment of nonnegative capacities $c(h)$ to its edges. A designated list of feedback edges has total capacity $L(h)$. Let

$$
\delta(h)=L(h)-\gamma(c(h)).
$$

Then $\delta\ge0$ and

$$
\boxed{\ \delta(h)=0\quad\Longleftrightarrow\quad h\in\mathcal E_d.\ }
$$

In fact, with distance measured by the largest coordinate difference,

$$
\frac{\operatorname{dist}_\infty(h,\mathcal E_d)}{2(d-1)}
\le\delta(h)\le K_d\operatorname{dist}_\infty(h,\mathcal E_d)
$$

for an explicit finite constant $K_d$. Thus the extra cost above the lower bound $|c(h)|-L(h)$ measures a geometric distance, up to constants. The proof occupies §§3.1–5.

### The design

Create one lower test for every nonempty $A$, and one upper test for each $A$ of size at least two. In an upper test use $i=\min A$ and $B=A\setminus\{i\}$. A lower test makes the entropy of certain words $V_A$ at least $h_A$. An upper test charges at most $h_A-h_B$ for adding $V_i$ to $V_B$.

The tests all act on the same words. Their inputs cannot be chosen independently to suit the individual tests. We will enforce this by giving them a single common word $X$ and making each test responsible for one distinct return message.

*Notes.* The construction adapts the lower and upper entropy tests of Chan and Grant [2]. The extra step here implements them with private bits and one new parity per task. The quantitative estimates are proved below.

<!-- page -->

## 3.1. One graph for all profiles

Use one edge for each transmission described below. Parentheses indicate capacities per unit of scale. A source with one input may send distinct functions of it to different destinations. In the achievable code it simply copies. In the converse we can reveal the source value in place of any of those functions.

### Common part of the graph

For each test $t$ make a decoder $D_t$ returning a word $U_t$ of capacity $T$ to a dedicated vertex. That vertex sends $U_t$ to a common mixer and to every $D_s$ with $s\ne t$, each on an edge of capacity $T$. The mixer sends $X$ of capacity $T$ to a distributor. It sends $V_i$ of capacity $h_i$ to a separate vertex for each $i$. Write $V_A=(V_i)_{i\in A}$.

Each lower decoder receives $V_A$ and a supplementary word from the distributor of capacity $T-h_A$. Each forwarded single word $V_i$ uses capacity $h_i$.

### Upper test for A

Give this test its own second decoder returning $K_t$ of capacity $h_i$ to a dedicated vertex. This vertex sends $K_t$ to $D_t$ and a new vertex that also receives $V_i$. That vertex sends $W_t$ of capacity $h_i$ to a relay serving both decoders. Every transmission of $K_t$ or $W_t$ has capacity $h_i$.

| Decoder | Available words | Supplement from distributor | Must return |
|---|---|---|---|
| $D_t$ | Other $U$ words, $K_t,W_t$ | $T-h_i$ | $U_t$ |
| Second decoder | $V_B,W_t$ | $C_t$ of capacity $h_A-h_B$ | $K_t$ |

The second decoder gets no other inputs. All supplements are functions of $X$. Deleting the return edges for all $U_t,K_t$ leaves a directed acyclic graph. Therefore all words in a consistent assignment are determined by the return words. With $m$ tests in total,

$$
L(h)=mT+\sum_{\text{upper tests } t} h_{i(t)},\qquad
m=2(2^d-1)-d.
$$

This proves $\gamma(c(h))\le L(h)$. The edge lengths determine $h$ from $T$ and the lower supplements, so the map to capacities is injective.

<!-- page -->

## 4. Converse with a quantitative error bound

Use maximizing consistent sets at capacities $\lfloor nc(h)\rfloor$. Put the uniform law on each set. Take a subsequence on which all joint entropies divided by $n$ converge. This is possible because there are finitely many edge words and their normalized entropies are bounded. Write $H$ and $I$ for these limiting quantities. All usual entropy inequalities and exact functional dependencies pass to the limit.

The joint entropy of the return words is $L-\delta$. For any subset of return words, its entropy given the others is at least the sum of its capacities minus $\delta$, by subtracting the maximum entropy of the others. In particular for each test $t$,

$$
H(U_t\mid U_{-t},K_{\rm all})\ge T-\delta.
$$

Given all these other words, the inputs of $D_t$ are functions of $X$. Thus $H(X\mid U_{-t},K_{\rm all})\ge T-\delta$. In a lower test, the supplement contributes at most $T-h_A$, so

$$
H(V_A)\ge h_A-\delta.
$$

### The upper test

Suppress $t$ in $K,W,C$. At the upper decoder $D_t$, the supplement contributes at most $T-h_i$. Therefore

$$
H(W\mid K)\ge h_i-\delta,\qquad H(V_i\mid W,K)\le\delta .
$$

For the second bound use that $W$ is determined by $V_i,K$ and $H(V_i)\le h_i$. Also $K$ and $X$ together determine $(U_t,K)$ given the other $U$ words and other keys. Consequently $H(X,K)\ge T+h_i-\delta$, so $H(K\mid X)\ge h_i-\delta$.

The second decoder recovers $K$ from $W,V_B,C$, where $V_B,C$ are functions of $X$. This gives

$$
H(W\mid X)\ge H(K\mid X)\ge h_i-\delta,\quad
I(W;X)\le\delta.
$$

The same deficit controls all these tests. The calculation never assumes that a nearly maximal set of assignments contains an exactly independent subset.

<!-- page -->

## 4.1. Recovering a joint entropy profile

Combine the last two bounds. Since $V_i,V_B,C$ are functions of $X$ and the second decoder recovers $K$,

$$
\begin{aligned}
H(V_i\mid V_B,C)
&=H(V_i\mid V_B,C,W)+I(V_i;W\mid V_B,C)\\
&\le H(V_i\mid W,K)+I(X;W)\le2\delta.
\end{aligned}
$$

The capacity of $C$ now gives the induction step

$$
H(V_A)\le H(V_B)+h_A-h_B+2\delta .
$$

Begin at $H(V_i)\le h_i$. The joint profile $v_A=H(V_A)$ belongs to $\mathcal E_d$ by construction, and for every nonempty set

$$
h_A-\delta\le v_A\le h_A+2(|A|-1)\delta .
$$

This proves the distance lower bound. For the other direction take $K_d$ to be the sum of the absolute values of all coefficients in $L$ and in all edge lengths. The Lipschitz bound of §2 gives $|\delta(h)-\delta(h')|\le K_d\|h-h'\|_\infty$. It remains to prove zero deficit on the closed entropy cone.

### A stronger statement at finite integer capacities

For integral $h$ this entire proof works without limits. Take $\delta=L-\log C(c(h))$ in bits. At $\delta=0$ every $V_A$ has entropy exactly $h_A$. Further, $X$ is uniform on $2^T$ values and independent of the other return words of any one test, excluding that test’s $U_t$.

In the lower test fix those other words. The available $V_A$ and supplement must distinguish every $X$, since the decoder recovers $U_t$ and $X$ is a bijective function of $U_t$ for fixed others. At most $2^{T-h_A}$ values of $X$ give any particular $V_A$. Each atom thus has probability at most $2^{-h_A}$. Equality of entropy forces uniformity on exactly $2^{h_A}$ values.

*Notes.* A tuple for which all nonempty subtuples are uniform on their respective supports is called quasi-uniform. It need not have independent coordinates.

<!-- page -->

## 5. Building the code from a distribution

Suppose first that $h$ is the entropy profile of a quasi-uniform tuple with integer entropies. Index its joint support by the $T$-bit words. Let all return words vary freely. The mixer sends the binary sum of the $U_t$ as $X$. The distributor looks up the associated tuple and sends the individual indices $V_i$.

In each lower test the supplement indexes $X$ inside its fiber over $V_A$. There are exactly $2^{T-h_A}$ choices. The decoder recovers $X$ and hence the one missing $U_t$, using all the others.

In an upper test send $W=V_i+K$. With $K$, decoder $D_t$ recovers $V_i$ and uses its supplement as in a lower test. The other decoder is given the index of $V_i$ inside the possibilities conditional on $V_B$. The number of choices is $2^{h_A-h_B}$. It therefore recovers $V_i$ and subtracts it from $W$ to return $K$.

### Exact public messages

For every actual assignment, evaluate this consistent assignment on its actual feedback words. Send the differences between actual and intended words on every nonfeedback edge. Each reader recovers its intended incoming words from its private bits and the differences. It can compute its intended outgoing words and restore their differences. Feedback differences are zero.

Together with §4.1 this proves an exact equivalence at integral $h$. Price $|c(h)|-L(h)$ is attained precisely when a quasi-uniform tuple with those entropies exists. Indeed a code at that price forces $\log C=L$ by §2.

### Passing to real entropies

For a distribution with rational probabilities take a uniform random list with exactly the specified empirical counts at length $r$, along common multiples of the denominators. Coordinate permutations act transitively on each projected type class, giving quasi-uniformity. The log sizes of the projected supports divided by $r$ approach the joint entropies by the multinomial formula.

The support sizes need not be powers of two. Use the floor of the log joint size for every $U_t$ and $X$, selecting that many bits of distinct indices. Round up the log sizes of all other alphabets and conditional fibers, using the same rounded width for $K,W,V_i$. The construction still works. Continuity, scaling and closure prove §3.

<!-- page -->

## 6. A consequence for every finite test plan

A polyhedral cost is a maximum of finitely many linear forms on the nonnegative orthant. Suppose the function $b$ of §2 for this graph were polyhedral. Then the profiles satisfying

$$
b(c(h))=|c(h)|-L(h)
$$

would form a polyhedral cone. Indeed $b$ is bounded below by the right side on these profiles, so equality requires only the finitely many upper inequalities and the monotonicity constraints on $h$.

For $d\ge4$ this contradicts the nonpolyhedrality of the closed entropy cone [3]. Equivalently, the cone is recovered by taking the face where the feedback bound is tight in the hypograph of $\gamma$ and restricting it to the given linear family of capacities.

### Hiding the interaction from all small mixtures

Choose any $k\ge1$. Replace every edge by a directed path of $k+1$ edges with dedicated internal vertices. Give each segment the capacity of the original edge. Along that linear slice the consistent assignment count is unchanged.

To see this, copy the original word through every relay. Conversely, each relay takes a deterministic function of its incoming word. Retain the first word of each path and compose the remaining functions into the reader at the path’s end. These retained words determine every other word, giving the reverse inequality. Thus the new price on the slice differs from the old one only by the linear cost of the added bits.

Every mixture supported on at most $k$ distinct types now has an acyclic active graph. Its exact cost is the sum of its counts. The full price function remains nonpolyhedral. For comparison, take the same number of types on a directed path and pad both families with idle readers. The two families agree on **every** such small mixture, at **every** multiplicity.

> Even perfect cost measurements at all batch sizes and every fixed order of interaction can miss the geometry of the joint rate when the number of types is allowed to grow.

*Notes.* The bound $k$ is chosen before constructing the family. A fixed finite collection of course has only finitely many distinct types. Nonpolyhedrality alone gives no undecidability claim about evaluating its rate.

<!-- page -->

## 6.1. A positive advantage for nonlinear coding

Take independent fair bits $C,D$ and let $A=C\land D$, $B=C\lor D$. Write $h$ for their four-variable entropy vector. The Ingleton expression

$$
J=I(A;B\mid C)+I(A;B\mid D)+I(C;D)-I(A;B)
$$

is negative. Given either input, at least one of the outputs is constant, so both conditional terms vanish. Thus $J(h)=-\eta$ where

$$
\eta=2h_2(1/4)-3/2=0.122556\ldots
$$

and $h_2$ is binary entropy.

### Why this forces a linear loss in bits

If the public encoder is binary linear, use its zero-message subspace with all unused private input bits set to zero. Its dimension is at least the number of active bits minus the message length. Each outgoing tuple is determined by the incoming tuple on this subspace. Those functions can be chosen linear there, by factoring one projection through another. The resulting entropy vector is a vector of subspace ranks even if the original decoders are nonlinear.

Such ranks satisfy $J\ge0$. Indeed let $P$ be the intersection of the row spaces for $A,B$. Its dimension equals $I(A;B)$. Modulo $C$, the projected intersection has dimension at most $I(A;B\mid C)$, and similarly for $D$. The sum of the two projected dimensions is at least $\dim P-\dim(C\cap D)$ by inclusion and exclusion. This proves the inequality.

Run the estimates of §4 on these subspaces, taking the limiting deficit $\delta_{\rm lin}$ from the feedback bound. In the entropy expansion of $J$, the positive terms are $AC,BC,AD,BD,AB$ and the negatives are $ABC,ABD,CD,A,B$. Each positive term increases by at most $2\delta_{\rm lin}$, each negative one drops by at most $\delta_{\rm lin}$. Hence

$$
b_{\rm lin}(c(h))-b(c(h))\ge\eta/15>0.00817 .
$$

Here linear price is the minimum with a linear encoder, with the same scaling convention as §2. The inequality gives a positive gap per unit of scale. Per elementary task the bound is divided by $|c(h)|$.

<!-- page -->

<!-- part II   /   A SINGLE SPARSE TASK -->

## 7. Where the sparsity threshold falls

Now repeat a single fixed unit lower triangular binary matrix. Write $B_n$ for its exact price on $n$ copies. Each reader again holds the matching input bit. We measure sparsity **including** the diagonal.

**Theorem.** With at most two ones per row, $B_n=sn$ where $s$ is the number of distinct off-diagonal columns in use. With at most three ones per row and per column, it is undecidable whether $B_n=Nn$ ever holds for $n\ge1$, even when $N$ is supplied and $B_n\in\{Nn,Nn+1\}$ at every length.

The first assertion follows by sending the $s$ requested words. Conversely fix a message and reveal all other words. Every requested word is a function of an earlier known word in the dependency order, starting with readers whose own words were revealed. More explicitly, draw $i\to j$ for each off-diagonal request. Every vertex has outdegree at most one, and the graph is acyclic. Follow paths from the vertices with no incoming arrow. They reach all vertices. Hence $sn$ bits are necessary.

### The idea behind three

Two terms beyond the diagonal allow a reader to request the difference between consecutive partial sums. Its own word can then determine that difference. Repeating this step implements dependencies among many variables without increasing the size of a single request.

We first force abstract functional dependencies on an alphabet of $2^n$ elements. At equality, seven such variables supply the points of a Fano plane. After relabeling, their operations must use binary addition. The remaining variables force a system of identities between binary linear operators. The encoding and decoding functions in this converse may be completely nonlinear.

> An explicit 9,111-reader example obtained below has $B_n=5467n+1$ at every positive length. Its size is a cost of this proof. We have not minimized it.

*Notes.* In Part I the different tasks may require different triangular orders. Part II uses the same triangular matrix on every repetition. There is no contradiction between the two regimes.

<!-- page -->

## 8. From dependencies to small requests

A dependency $Z\leftarrow(S_1,\ldots,S_a)$ requires the value of $Z$ to be determined by the listed values on the allowed set. Assume each named variable occurs as a target, every list has at least one input, and $r$ designated root variables generate all variables by repeatedly applying dependencies. Let $f$ be the number of dependencies and $t$ their total arity.

Make one occurrence of a symbol for every dependency targeting it. Each occurrence is a path of raw coordinates with two endpoints. For every pair of neighbors, add a fresh private check coordinate requesting their sum beyond its own bit. At a fixed message and fixed check inputs the values along the path differ by constants. Either endpoint determines the entire path.

### One use per interior coordinate

Reserve a distinct interior coordinate for every use of this occurrence as an input. In a defining dependency use the first occurrence of each source symbol. Introduce partial sums $u_1,\ldots,u_{a-1}$ as fresh raw coordinates. Let $u_0=0$ and let $u_a$ be the first endpoint of the target occurrence. At step $j$ the reader of the reserved interior coordinate for $S_j$ requests

$$
u_{j-1}+u_j
$$

beyond its own bit. Hence on a successful set $u_a$ is a sum of functions of the individual source symbols. This implies the requested dependency. Conversely every linear map of the joint input can be implemented in this form.

Order the occurrences of each symbol cyclically. Add one new interior coordinate in each occurrence whose reader requests the second endpoint of the next occurrence. This includes a self-link for a single occurrence. Thus every occurrence determines the next, so all occurrences of one symbol determine one another.

### Counting the coordinates

The $2f$ endpoints, $t-f$ partial sums and $t+f$ interiors give $M=2t+2f$ noncheck coordinates. There are $t+2f$ neighbor checks. Order endpoints and partial sums first, then interiors, then checks. Add the own bit to every request. This gives a unit lower triangular matrix of size $3t+4f$. Each endpoint is used in one step and one check, each partial sum in two steps, and each interior in two checks. Every row and column has weight at most three.

<!-- page -->

## 8.1. Equality and one-bit defects

**Lemma.** Put $N=M-r$. The task of §8 costs at least $Nn$ bits. If equality holds, the abstract dependencies have a realization with the $r$ roots ranging over the full product of their $n$-bit alphabets. Conversely, any binary linear realization on a subspace of root inputs of codimension $k$ gives a code using at most $Nn+k$ bits.

### Lower bound

Fix the message and every private check word. The first occurrence of each root determines its other occurrences by the links. As soon as the inputs of a dependency are known, its defining computation determines its target occurrence, hence all occurrences of that symbol. This recovers all paths. It also determines every partial sum in order.

There are at most $2^{rn}$ successful assignments of noncheck words at these fixed values. Thus one message succeeds on at most a fraction $2^{-Nn}$. At equality with $2^{Nn}$ messages, some message and check slice must realize all root tuples. Taking the first occurrence of each symbol then gives all required dependencies. The constant offsets in the checks merely change the functions.

### Upper bound

Suppose the signals are linear functions on the stated root subspace. Any determined output factors linearly through its determining list there. Indeed, the kernel of the list map lies in the kernel of the output. Extend the resulting linear map from the image of the list to its whole ambient space.

Give every coordinate along each path the intended symbol value, and use the separate linear terms to set the partial sums. This yields a subspace of dimension $rn-k$ inside the $Mn$ noncheck bits. The dimension is exact because the root values themselves occur. All noncheck requests can be answered locally on that subspace, and the neighbor sums vanish.

Broadcast the coset of the input modulo this subspace, using $Mn-(rn-k)$ bits. From a public representative of the coset, readers can subtract its effect on their private bits, use the local rule on the subspace, and add back its effect on their requested answers. The check inputs themselves are always free.

*Notes.* The lower bound uses arbitrary functions. The upper bound uses a linear witness. We need no assertion that all realizations of general dependencies can be implemented by sums of unary functions.

<!-- page -->

## 9. Seven signals force binary addition

Give each variable at most $q=2^n$ possible values. Let $X,Y,Z$ range over their full product, with $q$ possibilities each. For each triple below require that any two of its entries determine the third.

$$
XYU,\quad XZV,\quad YZW,\quad UVW,\quad
XWR,\quad YVR,\quad ZUR .
$$

**Lemma.** After relabeling each alphabet separately, the roots are words in $\mathbb F_2^n$ and $U=X+Y$, $V=X+Z$, $W=Y+Z$, $R=X+Y+Z$.

### Deriving the operation

Write $U=f(x,y)$ and $V=g(x,z)$. Each function is a bijection in either argument with the other fixed, by the reverse dependencies and the size bound. Choose zeros in the three root alphabets. Label $U,V$ so $f(x,0)=g(x,0)=x$, then label $Y,Z$ so $f(0,y)=y$ and $g(0,z)=z$. Finally label $R$ so $R(x,0,0)=x$, possible by the line $XWR$.

The dependencies through $(U,Z)$ and $(V,Y)$ first give $R(x,y,0)=f(x,y)$ and $R(x,0,z)=g(x,z)$. Substituting on general inputs gives

$$
R(x,y,z)=g(f(x,y),z)=f(g(x,z),y).
$$

Setting $x=0$ gives $g(y,z)=f(z,y)$. The display now says that $f$ is associative. With its two-sided identity and bijective translations it is a group operation. Write it as multiplication, so $U=xy$, $V=zx$ and $R=zxy$.

By $XWR$ we can label $W$ by $R(0,y,z)=zy$, where the earlier label $0$ denotes the group identity. By $UVW$, evaluating at $x=0$ on all $y,z$ forces $W=VU$ everywhere. Thus $zy=zx^2y$ for every $x$. The group has exponent dividing two and is abelian, since $(xy)^{-1}=y^{-1}x^{-1}$. Its order is $2^n$, proving the lemma.

<!-- page -->

## 9.1. Naming an unknown linear map

For each operator symbol $H$ introduce six signals $A_H(E,F)$ indexed by ordered pairs of distinct roots. For each triple of distinct roots $E,F,L$ impose the dependencies

$$
\begin{aligned}
A_H(E,F)&\leftarrow E,F,\qquad E\leftarrow A_H(E,F),F,\\
E+L&\leftarrow A_H(E,F),A_H(L,F),\\
A_H(E,F)&\leftarrow A_H(E,L),F+L .
\end{aligned}
$$

Every pair sum on the left or right is a signal of §9. For the identity operator simply use those sums. We claim that after relabeling the six new signals each must have the form

$$
A_H(E,F)=E+H(F)
$$

for a **single** binary linear map $H$, with no invertibility assumption.

### First obtain a common shift

Normalize the label at $F=0$ so that $A_H(E,0)=E$, possible by the first line. The decoder for $E+L$ on the second line sees every pair of labels already when $F=0$. It must therefore add its two inputs everywhere. For fixed $F$ we obtain

$$
A_H(E,F)+E=A_H(L,F)+L .
$$

The two roots vary independently, so both sides are a function $f_F$ of the second root alone, vanishing at zero. Here the subscript denotes which root supplies the argument.

### Then obtain additivity

The last line says $e+f_F(y)$ is determined by $e+f_L(z)$ and $y+z$. Taking $z=0$ specifies that decoder everywhere. Hence

$$
f_F(y)+f_L(z)=f_F(y+z).
$$

Taking $y=0$ identifies the two functions, then varying the ordered triple identifies all three. Additivity is linearity over the binary field. This proves the claim. Conversely the displayed linear forms satisfy all the dependencies.

<!-- page -->

## 9.2. Addition, composition and zero

Use a separate symbol for each intermediate result of a straight-line program in unknown linear maps, the identity, addition and composition. We show how dependencies can require each calculation to be correct.

For two symbols $H,K$ introduce a fresh signal $P$ with

$$
P\leftarrow A_H(X,Y),Z,\qquad
P\leftarrow A_K(X,Z),Y,\qquad X\leftarrow P,Y,Z.
$$

Use the last dependency to normalize $P(x,0,0)=x$. The second dependency gives $P(x,0,z)=x+Kz$, which specifies the first decoder when its first argument is arbitrary. Thus

$$
P(x,y,z)=x+Hy+Kz .
$$

### Addition

To impose $L=H+K$, add $P\leftarrow A_L(X,Y),Y+Z$. When $y=0$ this decoder is forced to send $(u,v)$ to $u+Kv$. Its correctness everywhere says $x+Hy+Kz=x+Ly+K(y+z)$, as required.

### Composition

To impose $K=HJ$, add $P\leftarrow X,A_J(Y,Z)$. When $z=0$ this decoder is forced to send $(u,v)$ to $u+Hv$. Substitution gives $K=HJ$.

### Vanishing

To impose $E=0$ require $A_E(X,Y)\leftarrow X$. Exactness forces $Ey=0$ on every input. Conversely, if each final operator $E$ vanishes on the same codimension-$k$ subspace of $Y$, the canonical linear signals satisfy all dependencies on that restriction of the root space. The other roots stay free.

By §8.1 the resulting price is at least $Nn$, with equality precisely when the system has an exact operator solution in dimension $n$. The common codimension-$k$ restriction gives an upper bound of $Nn+k$. This conclusion depends on the dimension of the combined failure, even if the program contains many tests.

*Notes.* The Fano relations and use of functional dependencies have a long history in network coding. The point here is the two-sided bound on a unit triangular task with three ones per row and column.

<!-- page -->

## 10. A concrete matrix at weight three

For completeness we give the algebra from §16 of *The last bit*. Use six unknown operators $A,B,T,C,D,U$ with $DA=UT=I$. Form

$$
E_1=A^2+B^3,\quad E_2=TA+BT,\quad E_3=C(AB+BA)+I .
$$

Require $E_iR_i=0$ and $S_iR_i=I$ for three more pairs of symbols. For exact solutions this just says $E_i=0$.

An exact solution in positive finite dimension would make $A,B$ similar invertibles of the same finite order $s$. The common power $A^2=B^3$ would have order both $s/\gcd(s,2)$ and $s/\gcd(s,3)$, so $s$ is coprime to six. Then $A,B$ are powers of that common element and commute, contradicting $C(AB+BA)=I$.

### Matching all but one basis vector

For $n=2m$ with $m=1$ or $m\ge3$, identify the binary space with two coordinates over the field of size $2^m$. Let $s$ now denote a generator of the field’s multiplicative group. Use

$$
A=s^3\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B=s^2\begin{pmatrix}0&1\\1&1\end{pmatrix}.
$$

Then $A^2=B^3=s^6I$ and $AB+BA$ is $s^5$ times the exchange matrix. Take $C$ to invert it. The element $s^6$ generates the field over $\mathbb F_2$. This is immediate for $m=1$. Otherwise its order is at least $(2^m-1)/3>2^{m/2}-1$, too large for any proper subfield.

With $u=(1,0)^\top$, the binary span of the vectors $A^ju$ for $j\ge0$ is closed under $s^6$, hence under the full field. It contains two field-independent vectors $u,Au$. The same holds for $B$. In each list the first $n$ vectors form a basis, since a dependence would stop the span growing. Send one basis to the other by $T$. Then $TA+BT$ vanishes on the first $n-1$ vectors of the first basis.

<!-- page -->

## 10.1. The common missing bit

At $n=4$ encode rows as integers, with the low bit denoting column one. Take

$$
A=(14,9,4,6),\qquad B=(3,4,6,11).
$$

Both are invertible. The first residual has rows $(10,10,0,0)$, of rank one, and $AB+BA$ has rows $(14,12,11,3)$, of rank four. Take $C$ to be its inverse. The successive vector lists $(4,13,12,14)$ for $A$ and $(3,4,6,11)$ for $B$ are bases. Map the first to the second as above.

For odd $n>1$ append a one-dimensional identity block to $A,B,T,C$ from the preceding even dimension. The first two residual ranks are unchanged and the third increases from zero to one. At $n=1$ use identities. In every case set $D=A^{-1}$ and $U=T^{-1}$.

Each $E_i$ has rank at most one. Choose an invertible right multiplier $R_i$ taking its row space into the span of the first coordinate functional, and $S_i=R_i^{-1}$. Then $E_iR_i$ vanishes whenever the first bit of $Y$ is zero. The same single restriction works for all tests in §9.2.

### Accounting for the matrix

The program in the package has 12 free operators and 25 intermediate operators, with eight tests of vanishing including the five inverse requirements. The identity uses existing pair sums. After duplicate dependencies are removed there are 254 variables, 906 dependencies and 1,829 input appearances. With three roots this gives

$$
D_{\rm task}=3(1829)+4(906)=9111,\qquad
N=2(1829)+2(906)-3=5467 .
$$

The impossible exact solution supplies the strict lower bound in §8.1. The codimension-one restriction gives the matching upper bound. Thus for every $n\ge1$,

$$
\boxed{B_n=5467n+1.}
$$

*Notes.* The programs verify all dependencies on the indicated root subspace for $1\le n\le10$. The finite-order proof, rather than finite enumeration, excludes exact solutions at all lengths.

<!-- page -->

## 11. No general test for finite attainment

Given a finite group presentation, let $\mu$ be the least positive dimension of a nontrivial representation by invertible binary matrices, or infinity if none exists. This is finite precisely when there is a nontrivial finite quotient. Any such representation has finite image. Conversely a finite quotient acts on its own elements by permutations, giving binary permutation matrices. Adjoining identity blocks permits every dimension at least $\mu$.

Bridson and Wilton [4] proved that no algorithm decides whether a finitely presented group has a nontrivial finite quotient. This is the external undecidability result used here.

### Encoding the presentation

Use one symbol $X_i$ per generator, another for its inverse, impose the inverse identities, and require all relator words to evaluate to the identity. All can be written with the operations in §9.2. Add these to §10, retaining its inverse equations and replacing the three remaining tests by

$$
E_jR_j+\sum_i L_{ji}(I+X_i)M_{ji}=0 .
$$

The multipliers are independent new symbols. For $n<\mu$ all generators must act as the identity. Thus exactness remains impossible, while the trivial representation and zero multipliers give the common one-bit repair.

For $n\ge\mu$ pick a nontrivial representation. For some $i$ the map $P=I+X_i$ is nonzero. Any rank-one matrix $u\varphi$ factors as $LPM$. Choose $v$ with $Pv\ne0$, put $M=v\varphi$, and choose $L$ taking $Pv$ to $u$. This cancels all three residuals, using separate multipliers and setting the unused ones to zero.

The finite program determines $N$ without knowing $\mu$. Its unit triangular binary matrix of row and column weight at most three has

$$
\boxed{B_n=Nn+\mathbf1_{n<\mu},\qquad n\ge1.}
$$

Hence a test for any positive attaining length would decide the problem in [4]. This proves §7. It also excludes any computable bound in matrix size on the first attaining length when one exists. Each individual length admits a finite exhaustive search.

<!-- page -->

<!-- part III   /   RESEARCH DIRECTIONS -->

## 12. When the two effects occur together

Here is one way to make the size of a mixture control the dimension of the operator equations. Use $k\ge2$ task types, counts $n_i$, total $n$, and $h=\min_i n_i$. For the program in §11 there is a common number $M'$ of noncheck coordinates and a family of unit triangular weight-three tasks with exact cost

$$
B(n_1,\ldots,n_k)=M'n-3h+\mathbf1_{0<h<\mu}.
$$

Thus every proper subfamily has the same pure linear cost. Full mixtures have an extensive saving on balanced rays. Whether a finite positive balanced batch ever saves the last bit remains undecidable.

### Construction and proof

In the cycle of occurrences of each signal in §8 insert one extra occurrence per type. Each has the usual two endpoints and an interior coordinate for the link to the next occurrence. Its second endpoint receives the link from the preceding occurrence. In place of a defining dependency, give it a fresh private check requesting its first endpoint on all types except the designated one, and zero beyond its own bit there. Retain the other path checks. For uniform indexing keep a spare own-bit-only interior on the first path of that signal for each such insertion. This adds four noncheck coordinates per signal per type and respects both degree bounds.

Fix the message and check inputs. On an extra occurrence of type $i$, all but $n_i$ coordinates of its first endpoint are fixed. Since the occurrences determine each other, the signal has at most $2^h$ possible values. The three roots determine all noncheck words. Thus the price is at least $M'n-3h$. At equality the roots range over a full product of alphabets of size $2^h$, and §§9–11 apply in dimension $h$.

Conversely embed each signal word of length $h$ linearly into the designated positions on every extra occurrence, and into any $h$ positions elsewhere. Forward links and defining maps by decoding and re-embedding these words. All masked checks vanish. The subspace proof of §8.1 works with dimension $3h$ or $3h-1$ as appropriate. At $h=0$ use just the zero noncheck assignment. This proves the formula.

*Notes.* With the explicit impossible system of §10 and two types, $M'=5470+8(254)=7502$. The extra bit is then needed exactly when both counts are positive.

<!-- page -->

## 12.1. What to investigate next

### First, make the geometry visible

The nonpolyhedral result is existential about the shape of a high-dimensional function. Find a small explicit family and a two-dimensional slice with infinitely many slopes, or determine when all such slices are piecewise linear. Nonpolyhedrality of the full function alone does not establish either conclusion. The strict gap in §6.1 persists at nearby rational mixtures by continuity. A useful step would be to find one with small integer counts and a substantial certified advantage per actual instance.

### Second, seek stability at weight three

The sparse construction has yet to establish the dimension-independent success bound of §17 of *The last bit*. For the system of §10, does every protocol at $5467n$ bits fail with probability bounded below by a positive constant, uniformly in $n$? The immediate difficulty is the passage from a dense set of triples to a common approximate binary addition table. The exact proof relabels whole alphabets. A quantitative version must control the errors introduced by those relabelings.

### Third, ask what an observer can identify

For a labeled task family, call two systems equivalent if every finite count vector has the same price in both. A coarser experiment records only limiting rates on all rays. The examples of §12 let us compare the resolving power of those two experiments on systems where the last bit is the only difference.

**An undecidable comparison.** For each input presentation compare the program in §11 with a second copy in which the repair terms are disabled. Replace every $I+X_i$ in a repair by $I+I$ while keeping the same gate counts, free symbols, intermediate outputs and final checks. The added presentation relations are always solvable trivially. Both systems have the same sizes and the same limiting rates. In the second system the last bit is always needed at positive $h$. Thus equality of the entire finite price functions of these two families is undecidable, even though equality on every proper subfamily and every limiting ray is guaranteed.

*Notes.* The comparison uses a prescribed straight-line program with no simplification of constants or unused symbols. The two variants can be generated together. It concerns exact finite prices and does not presuppose any algorithm for computing the general limiting rate.

<!-- page -->

## 13. Context and verification

### Mathematical sources

[1] Søren Riis, Graph Entropy, Network Coding and Guessing Games. The consistent assignments of §2 are a version of the guessing game description of network coding.

[2] Terence Chan and Alex Grant, Dualities Between Entropy Functions and Network Codes, especially Theorems 1 and 2. This is the principal precedent for the entropy tests in Part I. Our proof uses return words, a finite entropy deficit and an explicit translation to mixtures of elementary binary matrices.

[3] František Matúš, Infinitely Many Information Inequalities. The nonpolyhedrality theorem is used in §6. See also [2], Proposition 5.

[4] Martin R. Bridson and Henry Wilton, The triviality problem for profinite completions, Theorem A. This supplies the undecidable input to §11.

[5] Lukas Kühne and Geva Yashfe, On entropic and almost multilinear representability of matroids. Further context for the use of algebraic relations in questions about information.

### Recent related manuscripts

David Ganz’s One extra symbol in linear index coding and Finite attainment and prime spectra in index coding report closely related finite-attainment results, including an unrestricted index coding construction in the second manuscript. Joshua Nunley’s Polynomial-size index graphs for entropy objectives reports a separate route from entropy optimization to index coding.

These December 2026 postings are explicitly labeled primarily AI-generated. They deserve technical comparison. No result in this note assumes their correctness. We make no claim to be first on the underlying phenomena.

*Notes.* The 201-reader obstruction and the representation argument originate in the preceding project note, *The last bit of a shared computation*. Here their realization uses at most three ones per row and column, and the weight-three proof concerns exact attainment.

<!-- page -->

## 13.1. What the programs establish

The companion archive contains the manuscript source, PDF, mathematical checks, example matrices in sparse form, and typesetting code. All mathematical checks use Python’s standard library. The graph and matrix builders are included so that the examples can be changed.

### Entropy and composition

For the four-variable profile $(a,b,a+b,c)$ with independent fair bits $a,b,c$, the construction yields 870 edges, of which 864 have positive capacity. There are 2,285 active bits and 89 feedback bits. The verified broadcast has 2,196 bits. A second profile with different component widths and an empty component has 2,355 active bits and 99 feedback bits.

The code checks every basis direction of these linear protocols, including the recovery of all return words. The four-atom Ingleton calculation is also evaluated numerically. The general nonpolyhedrality and separation conclusions use the proofs in Part I.

### Sparse functional dependencies

| Check | Scope |
|---|---|
| Small one-bit task | All 16,384 diagonals and all 16,384 inputs |
| Repeated definitions | 40 readers, two copies, all 80 basis inputs |
| Weight-three example | 9,111 rows and columns, diagonal and ordering |
| Root restriction | 906 dependencies at each length 1 through 10 |

The tests check all 9,111 requests directly on the linear subspace through length ten. For the 13,175-reader pair of §12, the same test covers all 27 nonempty count vectors through total length six. Each output factors through its reader’s private word there. The proof in §8.1 extends this to a protocol on all inputs.

### Evidentiary status

These are research arguments and computational checks, without machine-checked general proofs. The examples support the feasibility of the construction and can expose mistakes in its implementation. They cannot establish undecidability, a uniform asymptotic bound, or publication priority.
