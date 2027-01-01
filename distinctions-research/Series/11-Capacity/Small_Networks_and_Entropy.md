<!-- part ENTROPY    /    BOUNDED OBSERVATION -->

# Small networks and the entropy cone

**How few readers can produce a nonalgebraic cost curve? How many inputs must each reader see together to follow it?** We give a construction with 30 readers, down from 102, and prove that five or fewer cannot suffice in this model. We also obtain an exponential improvement in the necessary number of jointly accessible inputs.

An elementary task sends the bit owned by one reader to another. One common sender knows everything. Within a batch each reader pools its private bits and receives the same public message. All decoders may be nonlinear. Every answer must be exact. Logs are binary.

### Two lines through the same batch

The file Thirty_readers.csv specifies three batches. For a proportion $t$ of the second batch the asymptotic public cost per whole batch is as follows.

| Mixture | Lengths | Cost |
|---|---|---|
| $P,Q$ | 240 and 317 | $210+67t+D(t)$ |
| $P,R$ | 240 and 514 | $210+239t+E(t)$ |

Restrict each reader to a common partition into groups of at most $w$ individual tasks, leaving the public sender unrestricted. Write $D_w,E_w$ for the resulting excesses. Put $s=\min(w,1/t)$, allowing $w=\infty$. For sufficiently large $s$,

$$
\begin{aligned}
c\,t/\log s&\le D_w(t)\le C\,t/\sqrt{\log s},\\
c\,t/\log s&\le E_w(t)\le C\,t\log\log s/\log s .
\end{aligned}
$$

The first estimate also holds for the original 102-reader line of *What interactions reveal*, with its original baseline. The unrestricted excesses are zero at the origin. Both curves are non-semialgebraic on every right neighborhood of zero.

*Notes.* The exact logarithmic order on the original line remains open. The better upper estimate applies to a different line. We explain the missing condition in §6.

<!-- page -->

## 1. Counting at a fixed message

An edge $u\to v$ represents a bit held by $v$ and wanted by $u$. Readers know incoming words and want outgoing words. The task is equivalent to requesting one's own bit plus the other bit, leaving all other answers local. Extraneous private bits may be fixed in the converse.

For integer edge counts $m$ let $C(m)$ be the maximum size of a set where every outgoing list is a function of the corresponding incoming list. This is the largest set one public message can cover. Translating the set by any binary vector preserves the property. With $N=\sum m_e$, the expected number missed by $k$ independent random translates is at most $2^N\exp(-kC(m)/2^N)$. Sending a translate index gives optimal cost

$$
N-\log C(m)+O(\log(N+2)).
$$

For counts $c$ per unit of scale the limiting saving is

$$
\gamma(c)=\lim_{n\to\infty}\frac{\log C(\lfloor nc\rfloor)}n .
$$

Concatenation gives superadditivity. Adding one bit increases the log count by at most one, by fixing its more frequent value, and cannot decrease it. This gives the limit along rounded rays, homogeneity, concavity and Lipschitz continuity in sum norm.

### Common groups

With any fixed partition, counts multiply across groups at one message. The translate argument applies to this product. Thus for $w<\infty$ the limiting saving is

$$
\gamma_w(c)=\max_{\substack{x_m\ge0,\ \sum x_m m=c\\1\le |m|\le w}}
\sum_m x_m\log C(m).
$$

Here $|m|$ denotes the sum of entries, and the size restriction indexes the variables. For achievability round scaled frequencies down and handle leftovers singly. For the converse pass to a convergent subsequence of frequencies. The same one-bit Lipschitz bound holds by fixing deleted bits within groups. The finite program gives a piecewise linear rate for every fixed $w$.

<!-- page -->

## 2. A network of thirty readers

Use parameters $z,x\ge0$, total width $T=3+z+x$, and four letters of widths $v_A=v_B=3$, $v_C=v_D=2+x$. Set $(z,x)=(0,0),(1,1),(3,4)$ for $P,Q,R$. Edges describe the dependencies of §1. A copy forwarded in the description has the indicated source width. In a converse it can be any function of incoming words.

Use five main tests $s=A,B,ABC,ABD,CD$. Each decoder $D_s$ returns a word of width $T$ to its relay $U_s$. The relay forwards to all other main decoders and to a mixer. The mixer sends one word $X$ of width $T$ to a distributor. It sends each letter to a dedicated relay. The three nonsingleton decoders receive their listed letters. Each singleton decoder gets a supplement of width $T-3$ from the distributor.

### Checking a conditional width

Use the five ordered pairs $ij=AB,AC,AD,BC,BD$. For each pair a second decoder returns a word of width three to a relay $K_{ij}$. For each $i=A,B$ make one masking vertex and a relay for its output $W_i$ of width three.

| Recipient | Inputs beyond those just specified |
|---|---|
| Masking vertex for $i$ | Letter $i$ and all keys with first index $i$ |
| Main decoder $D_i$ | $W_i$ and all those keys |
| Second decoder for $ij$ | $W_i$, letter $j$, other keys in that row, supplement $Z_{ij}$ |

Each key is the return word forwarded by its relay. The distributor supplies $Z_{AB}$ of width $z$ and the other four supplements of width one. There are $2+4+10+4+10=30$ vertices and 89 edges. Removing the ten returns leaves an acyclic graph. Their width $L=5T+15$ bounds the saving since returns determine all edges.

For either line the excess above the baseline is $\delta=L-\gamma$, or $L-\gamma_w$ with grouping. Summing edge widths and subtracting $L$ gives the two baselines on page one.

<!-- page -->

## 2.1. Why one mask suffices for several tests

For the converse take a uniform input on an optimal consistent set, so total entropy equals the log count. At asymptotic scale pass to normalized limits. All the inequalities here also apply to sums of profiles weighted by group frequency. Any subset of return words has conditional entropy given the remaining returns at least its width minus $\delta$.

Each of $ABC,ABD,CD$ must have entropy at least $T-\delta$, by recovering its main return given all others. Every letter is a function of $X$. Write $K$ for the row of keys with first index $i$. The singleton main test gives

$$
H(W_i\mid K)\ge3-\delta,\qquad
H(i)\ge3-\delta,\qquad H(i\mid W_i,K)\le\delta .
$$

Indeed $W_i$ depends only on $i,K$. Let $K_-$ be the same row with key $ij$ removed. The pair $(X,K_{ij})$ determines the singleton return and $K_{ij}$ given all other returns. Thus $H(X,K_{ij}\mid K_-)\ge T+3-\delta$. Also $W_i,X,K_-$ determine $K_{ij}$ by the second decoder. Therefore

$$
H(W_i\mid X,K_-)\ge3-\delta .
$$

The other keys can carry at most $\delta$ bits about $X$ since the singleton return can be recovered given $X$ and the other returns, including all its keys. More directly $H(X\mid K)\ge T-\delta$. Hence $I(W_i,K_-;X)\le2\delta$.

Given $W_i,K_-,j,Z_{ij}$ we get the missing key and then know $i$ up to conditional entropy $\delta$. Removing $W_i,K_-$ increases the uncertainty by at most their information about $X$, because $i,j,Z_{ij}$ are functions of $X$. Thus

$$
H(ij)\le H(j)+|Z_{ij}|+3\delta .
$$

This is why the other keys can be shared without giving a decoder a way around its conditional width test.

<!-- page -->

## 2.2. Which entropy vectors does the network test?

The target four-letter profile $h$ has empty coordinate zero and entries

| Subsets | Value |
|---|---:|
| $A,B$ individually | $3$ |
| $C,D$ individually | $2+x$ |
| $AB$ | $3+z$ |
| $AC,AD,BC,BD$ | $3+x$ |
| $CD$, every triple and the full set | $T$ |

The estimates above bound each pair other than $CD$ from above by the target plus $3\delta$. They also give lower bounds. For example $H(AB)+H(AC)\ge H(A)+H(ABC)\ge3+T-2\delta$. The targets sum to $3+T$. Repeating for both main letters and both triples bounds each of the five pairs from below by its target minus $5\delta$. Using §2.1 for $AC,AD$ now gives the singleton lower bounds within $8\delta$. All large sets are covered by the three main tests.

### Distance in both directions

Let $\mathcal E_4$ be the closed cone of almost entropic profiles, the closure of scaled finite entropy vectors. Thus $\operatorname{dist}_\infty(h,\mathcal E_4)\le8\delta$. Conversely, without grouping, the deficit is bounded by a constant times this distance.

For the converse inequality take a nearby finite law and use sequences of one joint type. By multinomial counts, log support sizes of all projections approach the corresponding entropies per sample. Within a projection every fiber of a further restriction has equal size by coordinate permutations. Approximate irrational probabilities first. Scaling and passing to the closure are allowed by homogeneity and continuity.

One can now index the joint outcomes by a binary word $X$, rounding its width down. Add all five main returns to make that index. On a nonsingleton test, any missing joint information is supplied by an extra conditional index. The required width is at most twice the profile error per sample, up to rounding. The remaining details follow on the next page.

<!-- page -->

## 2.3. Indexing the observations

Take independent, uniformly ranging key words of the same width as their corresponding first letter. Transmit

$$
W_i=V_i+\sum_{j:\,ij\text{ tested}}K_{ij},
$$

where $V_i$ denotes the index of the projected letter. A singleton decoder knows all the keys in its row, hence gets $V_i$. Its supplement indexes the remaining information in $X$. A second decoder receives $V_j$ and the supplement indexing $V_i$ given $V_j$. It therefore recovers its missing key from $W_i$ and the other keys in the row. A main decoder that gets $X$ recovers its return from all other main returns.

All return assignments are thus consistent. Every used width differs from its target by at most a constant times the profile discrepancy plus vanishing rounding terms after normalization. Extra conditional indices for nonsingletons may be charged as temporary parallel edges. Removing an edge of width $b$ loses at most $b$ in the log count by fixing it. That argument also handles oversized widths. This proves that the unrestricted deficit is comparable, in both directions, to the distance in §2.2.

### Relation to the earlier 102-reader graph

The earlier construction has a separate lower decoder for every nonempty set, with supplement $T-h(S)$, and a separate main decoder for each upper test $ij$ or $iR$ with $i$ the first letter of a set and $R$ its remaining letters. Each upper test has a single key and uses conditional width $h(iR)-h(R)$. The converse of §§2.1–2.2 still works by using just the stated lower and pair tests. Its other tests use the same type-class proof. Hence on the first line both unrestricted deficits agree within constant factors.

At $x=z=0$, use three independent bits shared respectively by $ABCD,ABC,ABD$. The indexing code is then exact with integral widths on a single base batch, in either graph. Thus any sufficiently large fixed $w$ gives zero excess there as well.

<!-- page -->

## 3. The lower bound needs integral scores

A finite group need not be a scaled copy of the batch. It can contain any selection of individual edges. We exploit integrality **before** adding the groups together.

Take the uniform law on a largest consistent set for one such group of size at most $w$. Let $d$ be the sum of its actual return widths minus its log count. Write $r_s,p_s$ for the group's actual main return and main supplement widths, setting $p_s=0$ on absent edges. Put

$$
l_s=r_s-p_s,\qquad H(V_s)\ge l_s-d
$$

for the five lower tests, using the singleton mask as in §2.1. Write $b_i$ for actual letter widths, $a$ for actual width of $X$. At an upper test $ij$ denote the main return and supplement by $r,p$, the mask width by $b$, the missing key width by $k$, and the second supplement width by $q$. The following is an integer upper estimate,

$$
u_{ij}=b_j+q+b_i-(r-p)+b-k+a-r,\qquad
H(ij)\le u_{ij}+2d .
$$

Indeed $H(i\mid W_i,K)\le b_i-(r-p)+d$. To control leakage without assuming any nominal proportions, first note $H(X,K_{ij}\mid K_-)\ge r+k-d$. Recovering the missing key now gives

$$
\begin{aligned}
I(X;K_-,W_i)
&\le H(X)+H(W_i\mid K_-)-H(X,K_{ij}\mid K_-)\\
&\le a+b-r-k+d.
\end{aligned}
$$

Combine these estimates as in §2.1. In the larger graph use the relevant upper main test and an empty $K_-$. No equality between the widths of the several forwarded copies was assumed.

At the full batch capacities every $l_s,u_{ij}$ is precisely the corresponding target entropy. All these estimates are linear in edge counts, so this remains true after summing them with group frequencies.

<!-- page -->

## 3.1. Rounding a non-Shannon inequality

Use the Ingleton deficit $J$ and the four conditional errors $G$,

$$
\begin{aligned}
J&=H(A)+H(B)+H(ABC)+H(ABD)+H(CD)\\
&\quad-H(AB)-H(AC)-H(AD)-H(BC)-H(BD),\\
G&=\sum_{i=C,D}[I(A;i\mid B)+I(B;i\mid A)] .
\end{aligned}
$$

Define $j$ by replacing positive terms of $J$ by $l$ and negative terms by $u$. Define $g$ by expanding $G$ and using $u$ on positive terms and $l$ on negative terms. Then

$$
j\le J+15d,\qquad G\le g+24d .
$$

Indeed each of the four errors uses two upper and two lower terms. Both scores are integers. On the full batch their values are $2z-x$ and zero respectively.

The exponential information inequalities of Dougherty, Freiling and Zeger [1,2] give, for integers $k\ge1$,

$$
J\le\frac{I(A;B\mid C)}{2^k-1}+kG .
$$

In one group the numerator is at most $w$. Choose $k=\lceil\log(2w+1)\rceil$. Then

$$
j-kg\le \tfrac12+(15+24k)d.
$$

If the left side is positive it is at least one, so the half is absorbed by doubling the remaining term. Otherwise the resulting bound holds automatically. Multiply by optimal frequencies and sum. We obtain

$$
\boxed{\delta_w\ge \frac{2z-x}{30+48\lceil\log(2w+1)\rceil}.}
$$

This replaces a linear dependence on group size in the previous denominator by a logarithm. Integrality of the scores makes it unnecessary to bound how small a positive mutual information can be.

<!-- page -->

## 3.2. The width required to follow the curve

Without a group bound the same inequalities still apply on the normalized limit. The conditional information in §3.1 is at most $T$. Take $k=\lceil\log(1+2T/(2z-x))\rceil$ for $2z>x$. Then

$$
\delta_\infty\ge\frac{2z-x}{30+48k}.
$$

The grouped deficit is at least the unrestricted deficit. Combining the estimates yields both lower bounds on page one.

### Necessary growth

By the upper bounds proved below, keeping the grouped excess within any fixed factor of the optimal excess requires

$$
\begin{aligned}
w&\ge 2^{\Omega(\sqrt{\log(1/t)})}
&&\text{on the first line},\\
w&\ge 2^{\Omega(\log(1/t)/\log\log(1/t))}
&&\text{on the second line}.
\end{aligned}
$$

These statements concern the excess over a positive affine baseline. They do not give a diverging ratio of total costs.

### One implication for delayed answers

The companion paper *When does remembering a bit help?* proves that unlimited causal reader state leaves the grouped rate unchanged if answers must be given in the current group. It also proves that deferring an expected $\rho$ answers per batch can improve the price by at most $\rho$. Thus the bound of §3.1 minus $\rho$ remains valid. For instance if $\log w=o(\sqrt{\log(1/t)})$ on the first line, achieving a constant factor of the unrestricted excess requires $\rho=\Omega(t/\log(2w))$.

*Notes.* A fixed group may itself contain hundreds of elementary tasks. Causal state here means private information passed between groups. The sender can still code across the entire workload.

<!-- page -->

## 4. An explicit block from induced matchings

Take a simple bipartite graph with edges partitioned into $m$ nonempty induced matchings, called colors. An induced matching has no additional edges between its two sets of endpoints. At any edge $(i,j)$ of color $k$, the incident color sets at $i,j$ intersect in exactly $\{k\}$. Indeed a second shared color would violate inducedness. The edge is determined by either endpoint and its color.

We adapt the construction of Chandler [3]. To make every readout have a fixed width even for irregular degrees, adjoin two disjoint reserves of $m$ dummy coordinates to the $m$ color coordinates. Extend the incident set at each left endpoint to size $m$ using left dummies. Do the same on the right with right dummies. These padded sets $S_i,T_j$ still intersect in precisely the true color.

### Four records of an outcome

Choose an edge and a word $a$ of $3m$ bits. Record

| Letter | Contents |
|---|---|
| $A$ | $a$ |
| $B$ | $a$ with bit $k$ inverted |
| $C$ | $i$, the bits outside $S_i$, and the parity inside $S_i$ |
| $D$ | $j$, the bits outside $T_j$, and the parity inside $T_j$ |

Any $CD$ supplies everything, since only one bit is missing from both outside lists and parity recovers it. So do $ABC$ and $ABD$, since $A,B$ reveal the color. One long word given the other needs at most $\lceil\log m\rceil$ bits. A long word given either short record needs at most $m-1$ bits, since the inside parity is known, toggled if the long word is $B$.

Let $u=\log m$, $v$ be a common upper bound for the log sizes of the two vertex sets and $e$ the log number of edges. Each short record uses at most $2m+1+\lceil v\rceil$ bits. The joint index can have width $3m+\lfloor e\rfloor$ by taking a subset of outcomes.

<!-- page -->

## 4.1. From a finite graph to a finite group

Write $z=\alpha t$, $x=\beta t$ for $(\alpha,\beta)=(1,1)$ or $(3,4)$. At scale $m$ put

$$
t_m=\frac{u}{\alpha m},\qquad
b=1+|v-(\beta/\alpha)u|+|u+v-e| .
$$

Use the code of §2.3 on the four records. Given either long word one needs at most $\lceil e\rceil$ more bits for the joint outcome. Hence all required edge widths are at most the target widths at scale $m$ plus $O(b)$ bits. In particular the joint width differs from the prescribed $mT$ by $O(b)$. All keys have exactly $3m$ bits. The number of edges is constant.

Trim surplus bits by fixing them on the largest joint slice, and pad unused capacities. Thus the group with counts $\lfloor m c(t_m)\rfloor$ has deficit $O(b)$, where $c(t)$ is the capacity list. It has size at most $C_0m$ for an absolute $C_0$. Singletons can fill the fractional remainder in the frequency program at cost $O(1)$ before division by $m$.

### Transferring to smaller proportions

The zero excess at the base batch and convexity of the grouped deficit imply

$$
\delta_w(t)\le C t\,b/u
\qquad(0\le t\le t_m,\ w\ge C_0m).
$$

For the larger graph on the first line we also need upper and lower tests for all other subsets. The first construction below has equal vertex degrees. Uniformly choose the word and edge before taking the subset. Every projection is uniform on its support. Indeed the two long words give the color and a long word. A long and short record give the long word and the endpoint. The short pair and every triple recover the outcome. Singles are uniform by regularity and the independent word. All projected log counts therefore match the targets up to $O(b)$, and every conditional index uses the difference of two such counts up to rounding.

<!-- page -->

## 5. Two different directions at the endpoint

### Equal slopes

For large odd $m$ take a set $S$ of residues with no nonconstant three-term progression, with $\log(m/|S|)=O(\sqrt{\log m})$. One construction takes $d=\lceil\sqrt{\log m}\rceil$, digits $0$ through $l-1$ in base $2l$, where $l=\lfloor(m/2)^{1/d}/2\rfloor$. Keep a largest class of $d$-digit vectors with equal squared norm. There are at least $l^d/(1+d(l-1)^2)$ such vectors, giving the estimate. All numbers are below $m/2$. There are no carries in a midpoint relation and strict convexity rules out a nontrivial midpoint.

For each color $k$ use the edges $(k-r,k+r)$ for $r\in S$ modulo $m$. These are induced matchings by the midpoint condition [2]. Here $v=u$, $e=u+\log |S|$, hence $b=O(\sqrt u)$.

### Unequal slopes

Use the integer sphere construction from [3, §3]. Take $d$ large, $M=d^4$, $B=d^3$. Let $S$ be a largest equal-squared-norm class in $\{0,\ldots,M-1\}^d$. There are at most $dM^2$ classes. For each color $k\in\{0,\ldots,B-1\}^d$ use the edges $(k+r,k-r)$ for $r\in S$, now over the integers.

The same midpoint argument verifies inducedness. Here $m=B^d$, $u=3d\log d$, $v=d\log(M+B)=4d\log d+O(1)$, and $e=u+\log |S|$. Consequently $b=O(\log d)=O(\log u)$ for ratio $\beta/\alpha=4/3$.

For either sequence choose the largest available $m\le s/C_0$ with $s=\min(w,1/t)$ and $C_0$ sufficiently large. Successive log sizes have ratio tending to one. Thus $u\asymp\log s$ and $t\le t_m$ for large $s$. Section 4.1 proves the upper bounds on page one.

<!-- page -->

## 6. What remains of the logarithmic gap?

The unrestricted excess divided by $t$ vanishes more slowly than every positive power of $t$ on either line. In any nonzero polynomial in $t$ and the excess, substitute the latter as $ty$. At small $t$ the least total degree dominates, and within that degree the smallest exponent of $y$ dominates. Hence no such polynomial vanishes on the curve near zero. Every point on a graph defined by finitely many polynomial tests must make some nonzero test polynomial zero, or else the graph contains an open disk. This proves non-semialgebraicity.

### Why the improved estimate stops short

In the target profile,

$$
I(C;D\mid A)=I(C;D\mid B)=x-z .
$$

Both quantities must be small to approximate the original line. In the unequal-slope construction each is of order $t$, even though the four errors of §3.1 are much smaller. The two curves are separated in the space of entropy vectors. A better bound for the projection onto $J,G$ need not give a better bound on a specified line.

There is a useful exact test for the strength of the induced-matching method. For a graph with $m$ colors and both sides of size at most $m$, §4.1 gives a bound on the first line proportional to

$$
t\,\frac{1+\log(m^2/|E|)}{\log m}.
$$

A constant numerator along a sequence would require positive density. This is impossible by the triangle removal lemma [4]. Make one extra vertex for every color and join it to the endpoints of that matching. Every original edge belongs to exactly one triangle by inducedness, and all these triangles are edge-disjoint. Positive edge density would require deleting a positive fraction of all possible edges to remove $O(m^2)$ triangles on $3m$ vertices, contradicting removal.

This excludes a constant numerator in this particular sufficient bound. The optimum over all entropy profiles may behave differently. In particular no improved universal lower bound on the original excess follows from this obstruction.

<!-- page -->

## 7. A lower bound on the number of readers

On at most five readers the limiting price is the maximum, over all total orders, of the sum of edge capacities pointing forward. This gives only finitely many linear pieces. Together with §2, the least number of readers permitting a non-semialgebraic line of elementary tasks lies between **six and thirty**.

### Proof

At a fixed message the backward edges determine everything by following a topological order. Thus the total forward capacity lower bounds the price. For the other direction pack directed cycles fractionally subject to edge capacities. On each cycle one bit is saved by broadcasting successive differences along the list of its bits. Rounding scaled cycle amounts down proves asymptotic saving at least the maximum packing value.

Its linear programming dual minimizes $\sum c_{ij}y_{ij}$ over nonnegative arc weights with at least unit sum around every directed cycle. Include all arcs, even those of zero capacity. Truncate at one and choose a coordinatewise minimal optimizer. Necessarily

$$
y_{ij}+y_{ji}=1 .
$$

Otherwise both weights are positive, each in a tight cycle of length at least three. Removing the specified arc from each leaves two opposite paths whose combined weight is less than one, contradicting the cycle inequalities on their closed walk.

Hence the dual is the familiar fractional relaxation of the linear ordering problem. The triangle bounds imply all longer cycle bounds by adding triangles in a fan and using the opposite-arc equations. On five vertices the relaxation is integral. We supply the small exact verification on the next page. An integral solution is an order since there is no cyclic triangle. The optimum is then the minimum backward capacity, proving the claim. Pad smaller graphs with zero capacities.

*Notes.* This argument uses the elementary edge tasks of §1. It does not restrict the price functions of general parity matrices or arbitrary hidden relays to the same class.

<!-- page -->

## 7.1. Finite certificate and sources

Eliminate the reverse arcs. Starting from $[0,1]^{10}$, for each $i<j<k$ in lexicographic order impose the two bounds

$$
0\le y_{ij}+y_{jk}-y_{ik}\le1.
$$

The exact vertex counts after each successive pair are

| Triple number | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Vertices | 768 | 576 | 432 | 336 | 264 | 216 | 180 | 160 | 144 | 120 |

Each clip retains feasible old vertices and inserts intersections with crossing edges. A new vertex must lie on an old edge, since in the relative interior of a higher-dimensional face the clipping plane would leave a line. Two old vertices are adjacent exactly when no third vertex satisfies all their common tight inequalities. Indeed those inequalities specify their smallest common face. Each edge has at least nine common tight inequalities, allowing an early rejection. All final vertices are binary. The program uses rational arithmetic.

### Sources and scope

[1] Dougherty, Freiling and Zeger, Non-Shannon Information Inequalities in Four Random Variables, Theorem 10.

[2] Csirmaz, From Ruzsa–Szemerédi graphs to non-semialgebraicity of the entropy region, Theorem 2 and §5. We use the indexing of the exponential inequalities from this paper.

[3] Julius Chandler, The almost-entropic cone of four random variables is not semialgebraic, §§2–3. This preprint discloses AI assistance. We give the needed finite constructions explicitly.

[4] Conlon and Fox, Graph removal lemmas.

[5] Chan and Grant, Dualities Between Entropy Functions and Network Codes. The test construction follows this approach and the earlier 102-reader note.

*Notes.* The 30-reader construction is an upper bound on the necessary size. No claim of minimality or priority is intended.
