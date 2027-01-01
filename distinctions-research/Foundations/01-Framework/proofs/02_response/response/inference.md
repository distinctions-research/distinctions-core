# Constraint width, witnesses and the cost of refutation

## The interface

A visible binary relation R is described by a conjunction of constraints. Each constraint is a forbidden pattern on at most k distinct bits, equivalently one clause in a CNF formula. Extra bits are existentially quantified. A visible assignment is valid iff it admits some completion. The width w(R) without hidden variables equals the largest, over false visible rows, of the minimum number of bits one must pin to rule out every valid row. Indeed these forbidden patterns give a CNF, and every false row must violate at least one clause.

For dynamics on 2^n states we use the graph (x,F(x)) and permit arbitrary n-bit bijective recodings applied at both times. Each minimum over such recodings is invariant under state relabeling. All hidden bits below are local certificates for one transition. The allowed clause count is unbounded unless stated.

## A cycle obstruction

For a nonidentity permutation F set α(F)=sum over cycles C of floor(|C|/2). This is the maximum cardinality of a set U containing no state together with its successor. Fixed points are excluded. At any moved a the diagonal row (a,a) is false. Pinning w visible coordinates that exclude every true transition leaves a subcube U of states that agree with a in the underlying positions pinned at either time. Its size is at least 2^(n−w). If x,F(x) both belonged to U then their true row would pass the forbidden pattern. Thus

    w ≥ n − log₂ α(F).

This holds in any labels. If the approximant G is nonidentity and disagrees with F on ε of all states, take a false diagonal for G and remove from U the states where G differs from F. This gives 2^(−w(G)) ≤ α(F)/2^n + ε. The restriction on G matters since identity has no false diagonal.

A single swap has α=1. For n≥3 label its two exchanged points by all-zero controls and target bits 00,11. Copy the n−2 controls. If any control is true require targets to copy, using ternary clauses. If all controls vanish, send (u,v) to (¬v,¬u), expressed by four binary clauses each guarded by the OR of the controls. Maximum width n, matching the lower bound. For 2^r disjoint swaps and no other motion, label them as a swap on n−r bits times identity on the remaining r bits. Minimum width is max(2,n−r). For a quotient of size two or four use inversion or a coordinate permutation.

## A common capacity bound

Assume an encoding of width k uses h auxiliary bits. Fix any complete false visible row a. After substituting a, take an inclusion-minimal unsatisfiable set of remaining clauses. Each clause has an assignment to the hidden bits violating that clause alone within the set. The violation indicator functions are therefore linearly independent by evaluating at those private assignments.

A clause with at most j hidden literals has a multilinear indicator of degree at most j. The number of such clauses in this set is at most sum_{r=0}^j binom(h,r). Freeze the visible literals in their original clauses. This already excludes every completion, and a clause with j hidden literals costs at most k−j visible positions. Summing the cumulative degree bounds for j=0,…,k−1 gives

    w(R) ≤ B_k(h) = sum_{j=0}^{k−1} (k−j) binom(h,j).

For ternary tests B_3(h)=3+2h+binom(h,2). The key is the same space of bounded-degree functions that bounds the number of features addressable by short decision trees. In one setting it contains private clause violations. In the other it contains responses to questions. The two width measures are distinct.

## Exact leading auxiliary count for a single swap

For fixed k≥3 set d=k−1. Since w≥n, the lower bound is h≥(d! n)^(1/d)−O_k(1).

To approach the constant, recode the swapped states as integers 0 and 1. Copy the n−1 controls x_1,…,x_(n−1). Introduce b, require y_0=x_0 XOR b and that b implies all controls zero. Only the long OR of b and the n−1 controls remains. All other conditions use width ≤3.

Let H be the least integer with binom(H,d)≥n. Introduce H selector bits q. Assign each literal to a distinct d-subset of the q positions. Require exactly d of the q bits to be true. When all d bits in a designated subset are true require its literal true and, by separate implications, each earlier literal false. Forbid padded subsets. These clauses have width at most d+1. On a valid assignment they select exactly the first true literal.

Here is how to impose exactly d with only O_k(√H) further bits and unique values. Mark d indices in increasing order on a square grid of side ceil(√H). A mark has a one-hot row and a one-hot column. For a one-hot list qmark_1,…,qmark_s introduce tails t_j meaning selected index at least j. Set t_1=true and t_(s+1)=false. Impose t_j ↔ (qmark_j OR t_(j+1)) and forbid qmark_j together with t_(j+1). All tests are ternary or smaller. A selected row and column imply their q bit, or are forbidden on padding. For each adjacent pair of marks, row i of the first implies row tail i of the second. A tie bit is forced by matching rows, and the tie bit together with row i of the first forces row i of the second. A tie and column j on the first imply column tail j+1 on the second. The d indices are then strictly increasing. Forbid every (d+1)-subset of q bits being true. Hence the marks and all tails are uniquely determined. This may use O_k(n²) clauses.

Consequently the minimum number of auxiliary bits is ((k−1)! n)^(1/(k−1))(1+o(1)), with or without requiring a unique extension. This statement counts bits, not circuit wires, table entries or execution steps.

## How much local reasoning is needed?

Fix a complete invalid input/output pair. Allow a binary decision tree on hidden values with at most L leaves. Each leaf must yield a contradiction by unit propagation, repeatedly satisfying a clause whose other literals have been made false. No learning or reuse across branches. We ask for existence of such a tree for each false row. This measures certificate size for local refutations, not time for an arbitrary inference algorithm.

At a contradictory leaf prune unit derivations backwards to retain only reasons needed for the final conflict. If r distinct variables were propagated, retain r reason clauses and one conflicting clause. Each propagated variable occurs at least twice, once in its own reason, once in a later retained clause. At most k(r+1)−2r original visible occurrences are used. Pin the union of these visible coordinates across leaves. Any extension must follow some branch, where the same contradiction still holds. Thus

    w(R) ≤ min{B_k(h), L [k+(k−2)h]}.

For a single swap the exact optimum with L=1 is max(0,ceil((n−k)/(k−2))). To attain it use the two-target representation above. Replace groups of k−1 controls by their OR, recorded by a new hidden bit specified by at most k-ary tests. Each step reduces the guard length by k−2. Stop once at most k−2 guard literals remain. Every gate is forced from the given inputs by unit propagation. The ungated per-control copy implications remain in place. A false visible pair is always refuted, and every true pair has a unique completion.

## Interpolation for all L≥1

For n growing and fixed k≥3, with at most L leaves on every invalid row, the optimal number of hidden bits for a swap is

    Θ_k( n/L + n^(1/(k−1)) ).

The previous inequalities give the lower bound. For the upper bound use the swap of 0 and 1 with b and the OR of n literals. Form a grid with d=k−1 axes. Set the first d−1 side lengths to s=max(1,floor(min(L^(1/(d−1)), n^(1/d)))). Let the final length be ceil(n/s^(d−1)). Introduce one-hot selectors with tails on each axis as above. The selected tuple must designate a true literal. For each real cell and each coordinate j, if the selector agrees with the cell in every earlier coordinate and selects a strictly larger value at j, force the cell's literal false. These use the corresponding tail for the larger value. Thus exactly the lexicographically first true cell can be selected. Forbid every padding cell explicitly. This needs O_k(n) clauses and O_k(n/L+n^(1/d)) bits.

Once a visible pair is fixed, b is forced by the XOR constraint. Direct contradictions propagate immediately. Otherwise the only invalid case is an entirely false OR. Branch sequentially on all but the final selector bit for each of the first d−1 axes, stopping that axis when a 1 is encountered. The remaining choice is forced if every earlier bit is false. This uses at most s^(d−1) leaves. The selected prefix now forces every final-axis selector false, contradicting its one-hot constraint by unit propagation. The other lexicographic clauses can only shorten the proof.

The empty-search optimum and the interpolation use unique extensions. In the compact grid a separate algorithm can simply scan the OR for its first true entry. An exponential search lower bound for unrestricted machines does not follow. These swaps are easy polynomial-time functions.
