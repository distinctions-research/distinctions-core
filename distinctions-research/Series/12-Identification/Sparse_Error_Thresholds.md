<!-- part SPARSE BINARY BROADCAST -->

# A five-eighths bound for two repetitions

On a sparse binary broadcast task, each reader knows one private bit and wants a specified parity. At length two the reader can use its two bits jointly with the entire broadcast. Success means every reader answers both instances correctly. All inputs are uniform and independent.

**Theorem 1.** For the operator construction in §§1–2, at the counting budget $2N$ bits the best success probability is one if the equations have a two-dimensional binary linear solution. Otherwise it is at most $5/8$, allowing arbitrary encoding and decoding.

In particular, the 9,111-reader example at 10,934 bits satisfies

$$
\boxed{\quad 32/64\ \le\ p_{\rm opt}\ \le\ 40/64.\quad}
$$

The optimum is an integer multiple of $1/64$. The previous upper bound was $48/64$. The exact answer for nonlinear readers remains open. An improvement over half requires a nonlinear reader at some fixed message. Indeed affine readers give an affine system of success conditions per message. Each resulting nonempty set has density a power of two, so the strict single-message bound in §1 rounds down to half the counting bound.

### What changes below three quarters

With 41 successful triples out of 64, a reader can confuse two input values without immediately losing too many triples. Yet such collisions can affect only **one** of three roots. Removing one value leaves over half the cube. On this common set the proof recovers every operator at once, including those whose initial descriptions contained collisions.

A separate argument studies eight points at a time. Once the signals have their linear form, any false gate excludes at least half of the inputs at length two. This part also gives a half bound for false composition gates in every dimension.

*Notes.* The comparison is with *The success probability of a sparse broadcast*, §§1–2 and 7–8.1. We repeat the construction so the proof can be read independently.

<!-- page -->

## 1. From messages to three words

Let $G=\mathbb F_2^n$, $q=2^n$. On a domain $\Omega\subset G^3$ each named signal takes values in $G$. Three roots take the coordinate values. The rules generate every signal from the roots. Each rule $D\leftarrow E_1,\ldots,E_k$ requires its own permutation $\pi$ and arbitrary unary maps satisfying

$$
\pi(D)=\sum_i g_i(E_i)\quad\text{on }\Omega.
$$

Every signal may be relabeled by a permutation. Write $\rho$ for the maximum domain density.

For $f$ rules of total arity $t$, build one path per rule carrying its target. All requests below are added to the reader's own bit. For each edge a fresh check reader requests the sum of its endpoints. One interior reader per path requests the last endpoint of the next path for that target, cyclically. For each rule set $u_0=0$, let $u_k$ be the first endpoint of its path and introduce $k-1$ partial sum coordinates. A distinct interior reader on the first path for each $E_i$ requests $u_{i-1}+u_i$. Other requests are local. Each row and column has at most three ones. Interior readers and partial sums contribute at most two extra uses in each column, and an endpoint participates in just one edge and one other request.

There are $M=2t+2f$ noncheck coordinates and $t+2f$ checks. Set $N=M-3$. At a fixed message and fixed check inputs, paths differ from their first endpoints by constants on successes. The cyclic links bijectively identify occurrences of a target on attained values. Their bijections extend to permutations. The partial sums enforce the displayed rules. Roots determine all noncheck coordinates, bounding message coverage by $\rho q^{-N}$.

Conversely fill each path with $\pi(D)$ and use the indicated partial sums. This permits local decoding. The fillings form a graph over three first endpoints representing the roots. Translating the other $N$ coordinates gives $q^N$ disjoint copies. Broadcasting the translation lets each reader undo its shift and correct its output. Hence the optimum at $Nn$ bits is exactly $\rho$.

<!-- page -->

## 2. The rules for operators

Call the roots $X,Y,Z$. In each of the following triples require every entry from the other two.

$$
XYU,\quad XZV,\quad YZW,\quad UVW,\quad XWR,\quad YVR,\quad ZUR .
$$

Use $A_I(E,F)$ for the reference $U,V,W$ corresponding to the unordered pair of roots $E,F$. For every other symbol $H$, including intermediate results, and every permutation $E,F,L$ of the roots, require

$$
\begin{aligned}
A_H(E,F)&\leftarrow E,F,\qquad E\leftarrow A_H(E,F),F,\\
A_I(E,L)&\leftarrow A_H(E,F), A_H(L,F),\\
A_H(E,F)&\leftarrow A_H(E,L), A_I(F,L).
\end{aligned}
$$

For each gate $L=H+K$ or $K=HJ$ introduce a fresh $P$ with

$$
\begin{aligned}
P&\leftarrow A_H(X,Y), Z,\\
P&\leftarrow A_K(X,Z), Y,\\
X&\leftarrow P,Y,Z.
\end{aligned}
$$

Add $P\leftarrow A_L(X,Y),W$ for addition or $P\leftarrow X,A_J(Y,Z)$ for composition. To test $E=0$ require $A_E(X,Y)\leftarrow X$.

### Ideal signals

A solution by binary linear operators gives signals

$$
A_H(E,F)=e+Hf,\quad R=x+y+z,\quad P=x+Hy+Kz.
$$

Here lowercase letters denote the input values. Substitution verifies each rule, including those for $I$. The same formulas work on a subset when all gate identities hold and the final zero tests vanish on the $y$ values there.

### The example

Use the equations $DA=UT=S_iR_i=I$ and $E_iR_i=0$ for $i=1,2,3$, with operator $U$ distinct from the reference.

$$
E_1=A^2+B^3,\quad E_2=TA+BT,\quad E_3=C(AB+BA)+I .
$$

Testing inverses by adding $I$ gives 12 free symbols, 25 gates and eight zero tests. Counting repeated rules once gives $f=906,t=1829$, hence 9,111 readers and $N=5467$.

<!-- page -->

## 3. A cube in a false gate

**Lemma 2.** Suppose all pair signals used by a gate have ideal labels on a set. A false composition permits density at most $1/2$. A false addition permits at most $5/8$, improving to $1/2$ if $n=2$.

Choose $t$ with $d\ne0$ as in the table. Use coordinates $(m,y,z)$ with $m=x+Hy+Kz$.

| Gate | $s$ | $d$ |
|---|---|---|
| Addition | $t$ | $(H+K+L)t$ |
| Composition | $Jt$ | $(K+HJ)t$ |

Consider the three steps

$$
u=(0,s,0),\quad v=(0,0,t),\quad w=(d,s,t).
$$

Each preserves the two arguments to one definition of $P$. Hence surviving neighbors have equal $P$. Opposites, separated by $u+v+w=(d,0,0)$, must have different $P$ by recovery of $X$. If $s=0$, the squares spanned by $v,w$ therefore retain at most two points each.

Otherwise these steps partition the space into cubes. No surviving connected component contains opposite vertices, so each has size at most four. With at least five survivors, some component is isolated at one vertex. Indeed an adjacent pair has four distinct external neighbors, so a component of size two is impossible. A three-vertex path also has at least four external neighbors. Thus the only possibility is a vertex, its opposite and the three neighbors of that opposite.

Now $P$ is constant on the four-point star. Its $(y,z)$ pairs form a rectangle. Recovery gives $\pi(x)=a(P)+b(y)+c(z)$, so the four $\pi(x)$ sum to zero. The four $x$ values relative to the star center are

$$
0,\quad Hs,\quad Kt,\quad d+Hs+Kt .
$$

For composition the last is zero while the middle two differ. For $n=2$ every permutation is affine, so the sum after permutation is an invertible linear image of $d$. Both cases exclude the star.

<!-- page -->

## 4. Locating collisions

From here on take $n=2$ and $|\Omega|>40$. The affine group on $G$ has $4\cdot3\cdot2=24$ elements. Thus every permutation is affine and we can absorb each output permutation into the summands of its rule.

Consider the two summands defining each reference from its roots and the first summand defining each $A_H(E,F)$ from $E,F$. All these inputs can be recovered given the signal and its other input. A collision of a summand on two values prohibits their joint appearance at **any fixed value of the other input**, even with different third coordinates. Mark the pair on its root.

Two roots cannot both have marked pairs. In each four-by-four slice fixing the third root, each column allows at most one marked row and each row at most one marked column. The four rectangles obtained by separating the marked rows and columns contain at most $2+2+2+4=10$ points altogether.

On a single root the marked graph contains neither two disjoint edges nor a triangle, since either would limit each line to two survivors. Consequently all marked edges share a vertex. Name the affected root $y$ locally, writing $x,z$ for the others. Delete the shared value $r$, choosing the less frequent endpoint for a single edge. At most eight points are removed. For one edge the two sections together have size at most 16. For multiple edges every occurrence of $r$ costs an additional absence beyond the mandatory one per line, so there are at most $48-|\Omega|$ occurrences.

Denote the retained set by $\Gamma$. We have $|\Gamma|>32$, and all the indicated summands are injective on the retained alphabets. When there are no marks, set $\Gamma=\Omega$. If a root value is absent in this case, call that root $y$ and take the missing value as $r$. With neither marks nor omissions keep the full alphabets. We call these the three-value and four-value cases according to the alphabet of $y$.

<!-- page -->

## 5. Reference labels and a common shift

We use a simple estimate repeatedly. Two independent nonconstant functions of uniform four-point variables agree with probability at most $10/16$. Both laws are convex combinations of permutations of $(3,1,0,0)/4$ and the maximum scalar product is $10/16$. This works for any output in $G$.

Relabel $x,z$ so their reference is $x+z$. Their summands in the other references are permutations as well. Thus the other references can be written $x+v(y),z+w(y)$ on all of $\Omega$. Since the second is recovered from the first and $x+z$, we have

$$
v(y)+w(y)=a(x+z)+b(x+v(y)).
$$

The two right arguments together with $y$ permute the full cube, so their pair is independent of $y$ under uniform sampling. If the left side is nonconstant and either right summand is nonconstant, conditioning on the other summand gives at most 40 agreements. If both right summands are constant then the left side is constant on occurring values. Thus in all cases $v+w$ is constant there. Relabel to make $w=v$, with $v(y)=y$ on the retained alphabet. In the three-value case $v(r)$ may still differ from $r$.

### First inputs $x,z$

For one symbol $H$ relabel its two signals with second argument $y$ as $x+f(y),z+f'(y)$ on $\Omega$. Recovery of $x+z$ gives

$$
f(y)+f'(y)=a(x+f(y))+b(z+f'(y)).
$$

The same independence argument lets us make $f'=f$ by translation on occurring values. Write the other signals starting with $x,z$ as $x+g(z)$ and $z+j(x)$.

The rule recovering $x+f(y)$ from $x+g(z),y+z$ now gives on $\Gamma$

$$
f(y)+g(z)+h(y+z)=k(x+g(z)). \tag{1}
$$

The analogous equation holds for $j$ with $x,z$ exchanged. In unrestricted product sampling the right argument in (1) is independent of $y,z$.

<!-- page -->

## 6. Linearizing the shifts

**Four values.** Every root value occurs. Apply any binary coordinate to (1). A Boolean function on two bits is affine plus a multiple of the product of the two bits. The left side is a polynomial of degree at most two in four bits, so if nonconstant its largest atom is at most $3/4$. Indeed a quadratic term gives at least one occurrence of each bit on every square of its two variables. Thus two nonconstant sides agree on at most $5/8$ by independence.

If the left side is nonconstant, the right side must therefore be constant. If at least two of $f,g,h$ in this coordinate have quadratic terms, the left side has largest atom at most $10/16$. For exactly two terms use their two independent arguments as variables. Each quadratic has bias $\Pr[0]-\Pr[1]$ of absolute value $1/2$, so the product of the biases has magnitude $1/4$. For three terms the quadratic part is $y_1z_2+y_2z_1$, giving the same calculation.

A lone quadratic in $f$ or $g$ leaves an affine dependence on the other variable. A nonzero linear coefficient allows only half the points. A zero coefficient would exclude a whole root value. A lone quadratic in $h$ allows more than half only if the linear parts of $f,g$ coincide, by fixing $y+z$. With no quadratic terms the same coincidence is necessary.

Consequently $f,g,j$ are affine with common slope $H$. Here and below we use the symbol itself for its extracted operator. Translation removes their constants. The signals starting with $y$ now follow too. For instance write $A_H(y,z)=y+l(z)$. Recovery of $x+y$ from this signal and $x+g(z)$ gives the independent-summands argument of §5 with common input $z$. Thus $l+g$ is constant, and exchanging $x,z$ treats the last signal.

<!-- page -->

## 6.1. Three values

Here $\Gamma$ occupies more than 32 points of a $4\times3\times4$ box. Extend $f$ on the three retained values to its unique affine map with slope $H$. Moving this affine term into the other functions, (1) becomes

$$
G_0(z)+B(y+z)=k(x+g(z)),\qquad G_0(z)=g(z)+Hz .
$$

In uniform sampling of the box the arguments of $G_0,B$ range over a four-by-four array minus one perfect matching. If both functions are nonconstant, any fixed sum occurs on at most eight of the twelve edges. Indeed on the full array a match count above eight requires both multiplicity lists to be $(3,1)$ with the two large classes aligned. At least two matches are then deleted. This would allow at most 32 points.

If $G_0$ is nonconstant and $B$ constant, a nonconstant $k$ allows at most $5/8$ agreement by independence. Constant $k$ excludes an entire $z$ section of $\Gamma$. That leaves at most $3\cdot12+4=40$ points of $\Omega$, since the removed value $r$ adds at most four in that section and every original line along $y$ has at most three points. This is impossible. Hence $g$ is affine with slope $H$. Exchanging $x,z$ treats $j$.

### Where a collision might persist

It remains to handle signals starting with $y$. Translate so $A_H(x,z)=x+Hz$. Write the other signal with second input $z$ on the **original** set as

$$
A_H(y,z)=u(y)+l(z),\qquad u(y)=y\quad(y\ne r).
$$

This normalization is possible because the three distinct summand values extend to an affine permutation. Recovery of the reference $x+v(y)$ has the form

$$
v(y)+Hz=p(u(y)+l(z))+b(x+Hz). \tag{2}
$$

We need $l(z)+Hz$ constant. Its apparent exception on a single section is the last obstacle.

<!-- page -->

## 7. Eliminating the exceptional section

Set $c(z)=l(z)+Hz$ and $a(s)=p(s)+s$. On the retained box (2) requires

$$
c(z)+a(y+l(z))=b(x+Hz).
$$

Assume $c$ nonconstant. Any single value of the left side occurs at most ten times among the twelve $(y,z)$ pairs. To see this, a constant $a$ permits at most nine matches. For a nonconstant $a$, each required value can match at most its multiplicity in $a$, capped at three. The largest possible sum is $3\cdot3+1$. If $b$ were nonconstant the independent right side would permit at most $10\cdot3+2\cdot1=32$ points. Absorb its constant into $p$.

We must now have more than eight matching pairs. A constant $a$ would omit an entire $z$ section, excluded in §6.1. Therefore the only possibility is

$$
a(s)=c_0+d\,\mathbf{1}_{s=w},\quad
c(z)=c_0+d\,\mathbf{1}_{z=z_*},\qquad d\ne0 .
$$

Indeed a largest multiplicity at most two gives at most eight, as do two or fewer demands for the majority value. A missing minority value gives an empty section. At $z_*$ the only retained possibility is $y_*=w+l(z_*)$.

### If the reference collapses $r$

Suppose $v(r)=\gamma\ne r$. The sections for $r,\gamma$ have disjoint projections both on $x$ and on $z$ by recovery from the references. If both occur, they together contain at least nine points. With projection sizes $i,j$ for $r$, their combined size is at most $ij+(4-i)(4-j)$ with $1\le i,j\le3$. Reaching nine forces sizes $(1,1)$ or $(3,3)$. One section has size one and the other at least eight. The deletion rule gives $r$ the smaller size, since multiple marks give it at most seven points and a single mark deletes the smaller section.

<!-- page -->

## 7.1. Completing the extraction

In that collapse case $|\Gamma|\ge40$. Equality would require all 36 retained points outside $z_*$ and four at $z_*$. This is impossible since $\gamma$ misses a value of $x$. If $r$ is absent to begin with, $\Gamma=\Omega$ already contradicts the 40-point bound. Thus we may take $v(r)=r$.

Exceeding 40 requires both $r$ and $y_*$ at $z_*$. Write $\tau=u(r)$. Recovery of $y$ given the signal and $z_*$ gives $\tau\ne y_*$. Substitution of $r,z_*$ in (2) then gives

$$
r+\tau=d .
$$

At each of the three ordinary $z$ values at least three distinct $y$ values must occur. Otherwise there are at most $4(2+2+3+3)=40$ triples, using at most two choices in the exceptional section and at most three per fixed $(x,z)$ elsewhere. If all three retained values occur then $w+l(z)=r$. If $r$ occurs then (2) and $r+\tau=d$ give $w+l(z)=\tau$. Consequently the affine function $w+Hz+c_0$ takes values in $\{r,\tau\}$ on three inputs. It does so on the fourth too, since the fourth output is the sum of the other three. Adding $d$ interchanges this pair, so

$$
y_* = w+Hz_*+c_0+d\in\{r,\tau\}.
$$

Both choices were excluded. Hence $c$ is constant. Translation now gives the ideal signal on $\Gamma$. The same reasoning with $x,z$ exchanged finishes the extraction.

### Conclusion of Theorem 1

The same $\Gamma$ works for every symbol. Restore the original names of the roots. Since $|\Gamma|>32$, Lemma 2 forces every gate identity. If $E\ne0$, predicting $x+Ey$ from $x$ succeeds on at most half the cube, so every zero test holds as well. The extracted operators solve the equations.

### The example at length two

In a solution, $A,B$ are similar invertibles of order $s$. Equality $A^2=B^3$ forces $\gcd(s,2)=\gcd(s,3)=1$, so both are powers of this common matrix. They commute, contradicting $E_3=0$.

Take $A=C=D$ swapping the two bits, $B(a,b)=(b,a+b)$ and all remaining free maps equal to $I$. Then $E_1=E_3=0$ and $E_2(a,b)=(0,b)$. Using $y$ with second bit zero attains half by §§1–2.
