# Two ways of measuring the size of a computation

## 1. How many more answers fit at the next price?

Consider vertices 0 through n in order. Vertex 0 always holds zero. The n stored cells form a tree of pairwise disagreements. For each i from 1 to n there is one command that flips positions i through n, and one request for the answer at position i. A changed cell costs w and a read costs r, both positive. Sum across all n commands and all n requests.

If vertex i has parent p(i) toward 0 and depth h(i), then the exact total cost is

$$\sum_{i=1}^n \left(w|i-p(i)|+r h(i)\right).$$

The first term counts the suffix boundaries separating the edge endpoints. The second counts the cells read along the path to zero. Divide by n for the cost of a uniform update plus a uniform read.

**Theorem.** Create an infinite ternary tree of possible addresses. The empty address costs w+r. An extension by the letters A, B, C adds w, w+r, r respectively. The sum of the n cheapest address costs equals the optimum over all layouts in this class. This abstract address tree indexes a recursive construction. The actual stored graph can have vertices of arbitrary degree.

### Proof

**Eliminate crossing edges.** Each vertex must connect to a nearest strictly shallower vertex in an optimal tree. Otherwise, move its entire subtree to that nearer parent. Its edge length strictly decreases and no depth increases.

Suppose the two edges (a,c) and (b,d) cross, with a < b < c < d. Point b lies inside the first interval, so its depth is at least the greater of the two endpoint depths. Otherwise the deeper endpoint could use b. Likewise c has depth at least the greater of the depths of b and d. Therefore b and c have equal depth, with shallower parents d and a respectively. For c to favor a over d requires c ≤ (a+d)/2, while for b to favor d over a requires b ≥ (a+d)/2. This is impossible. So an optimum has no crossing edges.

**Split at the root's farthest child j.** Every site beyond j is attached through j. Any other route would cross the edge (0,j) or give a farther direct child. Between 0 and j the sites attached on the side of 0 form a prefix and those attached on the side of j form a suffix. Indeed draw the edges as semicircles in the upper half-plane. After removing (0,j), interleaved attachments would give disjoint paths joining alternating points on the boundary, which must cross.

There are three independent subproblems. Let a be the number of prefix sites rooted at 0, b the middle sites rooted at j going left, and c the sites to the right rooted at j. Reflection preserves the interval costs within the middle problem. Then j = a+b+1 and n = a+b+c+1. Every such triple of subtrees also constructs a legal layout.

The new edge costs w(a+b+1). The extra unit of depth for j and the sites attached through it costs r(b+c+1). Thus the optimum F satisfies F(0)=0 and

$$F(n)=w+r+\min_{a+b+c=n-1}
\{F(a)+wa+F(b)+(w+r)b+F(c)+rc\}.$$

This is precisely the recurrence for selecting n addresses closed under taking prefixes. All three increments are positive, so the n cheapest addresses already satisfy this constraint, including any choice among ties. This proves the formula. The code builds one optimum and checks its actual cost.

### The growth law

At w=r=1, let L(k) be the number of addresses costing k. Then L(2)=1, L(3)=2 and for k≥4,

$$L(k)=2L(k-1)+L(k-2).$$

Two of the three branches cost one additional unit, the other costs two. This gives the Pell numbers 1, 2, 5, 12, 29, 70, … . These are counts of marginal cost increments of the optimum. They need not equal the number of data bits with a given individual path length or write cost.

For 64 bits, the optimum costs

$$2+2(3)+5(4)+12(5)+29(6)+15(7)=367.$$

Since the positive growth factor is 1+√2, the mean paired cost is log base (1+√2) of n plus a bounded correction. For other prices, the corresponding exponential rate α solves

$$e^{-α w}+e^{-α(w+r)}+e^{-α r}=1.$$

To see the rate, assign these three positive numbers as branching probabilities. The frontier of first addresses over a price threshold has total probability one. Each frontier address overshoots the threshold by at most w+r. Hence frontier size grows within constant factors of the exponential. In a full ternary tree frontier size is twice the interior count plus one. This connects growth of a cost ball to the price of computation.

### Independent checks

`growth.py` compares the construction with all 18,248 rooted labeled trees for n=1 through 6 combined, for four pairs of prices. It also compares the equal-price formula with an independent depth-based dynamic program at 28 sizes through 100.

The alternate method in `optimum.py` assigns each vertex a positive integer level and prices connection to its closest strictly lower level, with the anchor at zero. This relaxation is exact. Any tree supplies levels by depth. Conversely, edges to lower levels give a tree of actual depths at most those levels. Optimize by choosing the next layer of sites in order. Between consecutive chosen sites all remaining sites will face a strictly shallower anchor at either end. The tail can have just a left anchor. Every remaining point adds one depth unit at this layer. The optimum over the ordered list of chosen sites uses the cost to the nearest previous-layer anchor and the independent costs of the new gaps. Empty layers with points remaining can be removed.

## 2. What is the value of retaining another version of the same state?

Let n independently readable bits have m distinct nonzero XOR commands. Each command toggles a different fixed mask. A physical codebook C is a finite subset of a binary cube of any width. Each physical word decodes to exactly one logical state. A command must reach some legal physical word with the requested new answer.

**Bound.** Average over uniformly sampled legal words and uniformly sampled commands. Let b = log₂|C| − n. Then

$$\mathbb{E}[\text{changed cells}]\ \ge\ \max\{1,\ 2-(n+b)/m\}.$$

In particular, if every command must always cost a single bit change, at least 2^m physical states must be reachable in a closed codebook. For a canonical code there are exactly 2^n words, even if the words themselves are extremely long.

**Proof.** At a given word, every one-flip command needs a different neighbor inside C. The mean internal degree of any nonempty cube subset is at most log₂|C|. To see this, split at one coordinate into sizes u and v. At most min(u,v) undirected edges cross. Apply induction to each side and use the binary entropy inequality h₂(p) ≥ 2 min(p,1−p), which follows by concavity. Divide the resulting bound on directed edges by |C|. Thus at most (n+b)/m of the trials can cost one. The others cost at least two.

**Sharp example.** Take n≥3 controls for individual bits and n additional controls for the adjacent pairs on a ring. Store n data bits plus b extra bits, one for each of b selected pairs. Decode answer i by XOR of its data bit and all selected pair bits incident on it. A selected pair command toggles just its own extra cell. An unselected pair command toggles two data cells. Single commands always cost one. There are 2^b physical versions of each answer vector. Every word is reachable from zero. Hence mean changes are exactly 1.5−b/(2n), attaining the bound. Mean individual answer probes are 1+2b/n. Each extra cell saves one change in 2n commands while adding two probes in n uniform reads. Counts omit storage rent.

`copies.py` exhaustively verifies this example at n=6 for b=0 through 6. This is a restricted theorem. A history-biased distribution of physical words need not be uniform and the command distribution matters. A redundant edge in the first construction is still a deterministic function of the answers. In the second construction, several distinct internal states have identical answers. These are genuinely different uses of memory.

## 3. A decision rule for the next learner

Keep the semantic task and current reader fixed long enough to evaluate a proposal. Compare the cost of the current layout with alternatives on actual, held-back commands and requests. A candidate can change one retained bit reversibly by XOR with a function g of other bits. If D means that bit changes and E means g changes on the same transition, the mean number of changes saved is exactly 2 Pr(D and E) − Pr(E). The proposal requires no task labels. Transport the reader and transitions and charge their new cost. Only commit after checking the exposed answers and forecasting enough future savings to pay for migration.

For Triad, start with the learned recurrent machine. The existing feedforward learner re-evaluates a feature bank on each row. It would need incremental execution to benefit from fewer changed cells. For neural hidden states, the corresponding experiment must measure sparse computation, routing and readout cost directly. The exact binary bounds do not extend automatically to dense continuous activations.
