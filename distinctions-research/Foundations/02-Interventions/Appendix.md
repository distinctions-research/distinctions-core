# Technical appendix to What survives change?

## A. How much freedom is left in a vocabulary?

A representation is a separating family of nonconstant binary cuts. Exchange sides freely. When comparing vocabularies, remove duplicate cuts. All claims are finite. Write $I(x,z)$ for the points in the coordinate box of $x,z$, intersected with the admissible set.

**A sufficient condition for uniqueness beyond the pairwise case.** Suppose there is a representation in which any two points are joined by a path that flips each differing bit exactly once. Then the interval system identifies the vocabulary uniquely. The edges having only endpoints in their interval are precisely the occupied one-bit edges. Every admissible nonconstant cut crosses such an edge $uv$ by connectivity. For any point $w$, precisely one of $u\in I(v,w)$ and $v\in I(u,w)$ holds because the endpoints differ on one bit. Convexity of both sides forces the position of $w$ relative to that cut. Thus there is only one possible cut separating $u,v$, and every admissible cut is mandatory. The three-cube with 000 and 111 removed is a six-cycle example. It admits ambiguous settings even though its vocabulary is determined. Compare partial cubes.

**Cost of insisting on full symmetry.** When no third point is between two others, all permutations preserve the menus. A permutation-invariant vocabulary must contain complete orbits of cuts. On $N\ge5$ points the smallest orbit has $N$ cuts, attained by singletons. Indeed, the orbit at smaller-side size $j<N/2$ has size $\binom Nj$ and for $j=N/2$ half that size. But random fair binary questions miss a specified designated middle among three points with probability $3/4$ per question. A union bound gives a representation with $k$ questions whenever $N\binom{N-1}2(3/4)^k<1$. A successful family also separates points. Counting profiles gives $\lceil\log_2 N\rceil$ as a lower bound. Hence requiring symmetry can cost a factor of order $N/\log N$. This constraint protects the vocabulary as a set. An individual cut need not be fixed by every permutation.

**A stronger lift for the stable cuts.** Denote any subset of stable cuts by $L$. A feasible partial assignment $p$ on $L$ has a unique least edit from each start. Supposing the old answers plus $p$ inconsistent, take minimal conflicts among old answers outside the specified coordinates. A minimal prohibition witnessing such a conflict must contain a requested answer, since the old answers alone were legal. It is binary because the requested cut is stable. Thus every additional forced change is implied by an individual requested answer. Overwrite those forced values and the target itself. This is consistent, since any conflict among unaffected answers and $p$ would again have a forced change. If one $L$-target changes a strict subset of what another changes from the same start, each of its extra changes is forced by a changed requested literal, hence also by the other target. Incomparability on $L$ implies incomparability of detailed changes. Thus lifting any nonempty goal on $L$ gives exactly one minimal realization per surviving macro outcome. This proves both deterministic update under the primitive commands and all-goal exactness for the resulting projection. The former is a stronger demand than simply predicting a menu under a lifted goal.

## B. General reversible capacity

Use $T$ from B4, $W(h)=\sum_r(T^h\mathbf{1})_r$, $\rho=\lim W(h)^{1/h}$. The definition of $T$ permits a different maximizing command at each destination when computing a lower bound. A single physical step still applies the named command, and its distinct permutation was constructed on page 6. The separate row choices relate this calculation to independent row uncertainty and entropy games.

**Growth test.** Draw $q\to f_a(q)$ for every command. If some one command merges distinct states $q,q'$ into $r$ with all three in one strongly connected component, the capacity grows exponentially. Indeed, carry the current count at $r$ along paths to both sources, waiting in the inequality by monotonicity if needed. The next merge doubles the count in at most $|Q|$ steps. The trivial upper bound is exponential too.

Otherwise each preimage sum contains at most one in-component term. In topological order define a nonnegative integer $d(C)$ for every component. Start with the candidate 0. For every sum at a destination in $C$ with a source in another component $B$, add the candidate $d(B)+\epsilon$, where $\epsilon=1$ iff the same sum has an in-component source. Take the maximum. For every $r\in C$,

$$n(h,r)=\Theta((1+h)^{d(C)}).$$

For the upper bound let $D=d(C)$. A sum with no internal contribution is $O((1+h)^D)$. Any extending sum adds at most $O((1+h)^{D-1})$ to the old component maximum, or zero when $D=0$. Over a horizon the latest fresh maximum plus all additions still has order at most $D$. For the lower bound, a maximizing fresh sum propagates through the component. If the maximizing candidate has $\epsilon=1$, recirculate its internal contribution along a return path, collecting an additional term of order $h^{d(B)}$ each bounded-length lap. The number of internal state bits required for a fixed finite machine is therefore bounded, logarithmic, or linear in the horizon.

**Independent products.** If the observer issues independent commands to both factors in parallel, including idle, the recurrence separates on product vectors and the two growth factors multiply. With only one factor edited per step the growth factor is the larger of the two. Projection gives the lower bound. For any $\lambda$ above both rates form $w_i=\sum_{t\ge0}T_i^t\mathbf1/\lambda^t$ on factor $i$. Each $T_iw_i\le\lambda w_i$. The product vector dominates the initial ones and is expanded by at most $\lambda$ under the one-factor-at-a-time operator. Take roots, then let $\lambda$ decrease to the larger rate.

**Preparation.** In B7 the most favorable worst-class fraction is a supremum over all finite capacities with the horizon held fixed. It is not a probability of a naturally sampled world. With only a zero write, the optimum state count for one prepared state per visible value is $h+2$. Allowing many good starts and a much larger hidden fiber over zero lets the worst fraction approach one. Equality is impossible for positive horizons. This distinguishes minimizing total states from maximizing the fraction of permissible starts.

## C. Representing a quotient

**Atomic category with three or more labels.** Write $X=\bigcup_i B_i\times C_i$, where the $B_i$ partition the occurring interiors and $C_i$ are distinct nonempty exterior rows. Keep the exterior bits and use one categorical coordinate for the label. In addition to the disjointness proved on page 10, the necessary and sufficient condition is

$$
\forall i\ne j,\quad e\in C_i,\ d\in C_j,\ s\in B_i,\ t\in B_j:
\quad C_k\cap[e,d]\ne\varnothing \ \Longrightarrow\ B_k\cap[s,t]\ne\varnothing
$$

for every third label $k$. Brackets are binary boxes. Under disjointness any such exterior intermediate differs from $d$ and gives a strict improvement at the macro level. It must lift inside every detailed box by T6 of the review manuscript. Conversely all required improvements lift by the condition or by using the source or destination interior. Choose a minimal destination interior in $B_j$. A detailed strict improvement projecting to a non-improvement would have to use exactly exterior $d$, since otherwise its support is strictly smaller. Only $B_j$ is then possible and minimality prevents the improvement. For unchanged labels simply retain the starting interior. This proves T6 coverage and attainment.

**Binary code search.** Given fixed $s,e,d$ and destination label $j$, take each $t\in B_j$. List labels $k$ with both $B_k\cap[s,t]$ and $C_k\cap[e,d]$ nonempty. A least such list must be attained independently of the starting representative. For each $k$ with an available exterior in the box, membership or nonmembership in the least list forces an inside or outside triple on the label code. Remove all cuts inconsistent with inside triples. Require witnesses for outside triples and for point separation. This is page 9 specialized to rectangle fibers. The implementation cross-checks with the strict lower-set criterion and independently evaluates all goals on three concrete examples.

**Three different outcomes.** In the examples the last bit is the exterior.

- On 000, 011, 101, 110, 111, the three row classes have interior sets {00}, {01,10}, {11}. Codes 00, 01, 11 work.
- On 000, 100, 011, 110, 111, the common macro start for 000 and 100 gives different effects for setting the outside bit. No encoding of just the label can repair that loss.
- On the six interior triples other than 000 and 111, group antipodes into pairs {001,110}, {010,101}, {100,011} with exteriors {0}, {1}, {0,1}. From every start a one-flip neighbor exists in each other label, so no third label must intervene. A three-bit one-hot code works. Any three vertices of a two-cube put one between the others. The example exposes every triple and therefore rules out two bits.

**Seven-point obstruction.** For the example on page 12 the smaller witness has four labels. Use these profiles in order.

| Label | Code |
|---|---|
| U | 000000000000 |
| U | 000000111111 |
| V | 001111000011 |
| V | 110011001111 |
| B | 000101000001 |
| B | 010001011111 |
| C | 000010000111 |

Only four endpoint pairs contain third points, exactly the two-by-two array from U to V. The intermediate labels are B,C in the first row and C,B in the second. Hence all starts with a common label give identical possible results for every lifted goal. For any two-option goal either the original label survives alone or every offered choice survives. A vocabulary of singleton labels fits all these tests. It fails for the goal containing B,C,V from U. This is an obstruction to deriving the menu from any fixed strict dominance relation, not just a particular code.

For clarity about minimality, an expansion violation needs a destination with at least two incomparable minimal interval images from the source. From the macro choice function one can recover these images by taking complements of maximal sets of allowed competitor labels still permitting the destination, with the destination endpoint restored. Equivalently the minimal sets of labels to exclude are the minimal images minus the destination. This proves independence of that family from the source representative. Taking the minimum across the source representatives then gives the same family for reversed endpoints by interval symmetry. The six-point argument in the PDF follows. The cycle was used there for readability.

**Greedy reductions.** An example with a sharp threshold is an observer bit equal to the predicate “exactly one of these n free bits is true.” Any proper internal block of at least two bits produces three distinct live rows, according as its weight is zero, one, or larger. A residual that always gives a false output is still live. No single variable is removable, so the first merge requires all n inputs. For parity, two suffice at every stage. For a total nonconstant Boolean observable, reduction down to one bit with block bound K is equivalent to existence of a read-once formula with gates of fan-in at most K, ignoring irrelevant inputs. Each merge supplies a gate. Conversely a gate in such a tree exports at most one bit and its identical outputs have identical exterior rows. Replace gates bottom-up, dropping irrelevant ones. Compare disjoint-support decomposition. The more general arguments in the note use live rows of a partial relation.

## Limits and candidate next test

The model assumes exact support and access to specified counterfactuals. In a learned system, an unobserved combination need not be forbidden. The first practical stress test should fit a dictionary of cuts to paired interventions, then require it to predict held-out unions of goals. Include the cycle as a mandatory negative control. If the proposed representation fits every pair but misses the union, it may be erasing alternative internal routes. Compare against a model that retains the minimal family of competitor sets for each destination. This directly tests which extra distinctions earn their cost.
