# How much does it cost to discover one distinction?

Imagine a machine in which only one particular sequence of 24 button presses can light a lamp. The alternative is a machine in which the first button is disconnected. We want to know whether starting at the entrance can ever be distinguished from starting at a dead end.

In a working machine one well-chosen experiment settles the question. Finding that experiment could take nearly 17 million attempts. If we can also start partway through the machine and use the results to choose later tests, 25 attempts suffice. We can calculate the exact tradeoff between these two extremes.

## 1. The rules of the experiment

Let $d\ge1$ be the length of a hidden word $s=s_1\cdots s_d$ over an alphabet of $q\ge2$ actions. There are states $0,1,\dots,d$ and a dead state $\bot$. From state $j<d$ only action $s_{j+1}$ advances to $j+1$. Every other action sends the machine to $\bot$. From state $d$ every action sends it to $\bot$, which absorbs all actions. The lamp reads one at $d$ and zero elsewhere.

Call this machine **working**. In its **broken** twin, all actions from state zero go directly to $\bot$. Every other state behaves exactly as before. The observer knows this family, the named starting positions and the allowed actions. The observer knows neither $s$ nor whether the first connection is broken.

One probe chooses a starting position, resets to it, applies a word of actions and reads the lamp **only at the end**. We count probes, each at unit cost, regardless of word length. We do not observe intermediate states. In particular, reaching the dead state creates no additional signal. Allowing every starting position to be read in parallel for one word gives the same information in this family. A word of length $k\le d$ can light the lamp only from position $d-k$.

Let the available starting positions correspond to remaining lengths

$$
0=k_0<k_1<\cdots<k_m=d.
$$

Thus we can start at $d-k_i$ for each $i$. The length-zero test at $d$ is constant and harmless. Starting at the entrance is always allowed. The dead state has known constant response. A length $k_i<d$ probe succeeds precisely when its word equals the last $k_i$ actions of $s$. A length $d$ probe succeeds precisely on the full word $s$ in a working machine. Other lengths and mismatched starting positions supply no information.

The question is whether states $0$ and $\bot$ have identical responses to **all** future words. This holds exactly in the broken machine. We require a correct answer in every case. A round is any batch of probes fixed before seeing that batch's answers. Later batches can depend on all previous answers. Let $R\ge1$ be the maximum number of rounds. We minimize the worst-case total probe count.

## 2. Exact discovery cost

**Theorem.** For fixed available checkpoints the optimum is

$$
\boxed{\displaystyle
1+\min_{\substack{0=i_0<i_1<\cdots<i_r=m\\1\le r\le R}}
\sum_{j=1}^{r}\big(q^{\,k_{i_j}-k_{i_{j-1}}}-1\big).
}
$$

The minimizing strategy works backward from the lamp. Choose the indicated checkpoints and learn one longer suffix in each round. When a suffix is already known, extending it by $h$ actions gives $q^h$ possibilities. Ask about all but one of these in parallel and infer the missing possibility if none succeed. This inference is valid at every checkpoint short of the entrance because both machines share the same interior. At the final checkpoint try **all** remaining possibilities. If they all fail, the first connection is broken. This last check costs the extra one in the formula.

The substance of the lower bound is that even a strategy mixing several word lengths in the same batch cannot improve this count.

### If we can choose the checkpoints

When at most $m$ positive lengths including $d$ can be made accessible, let $r=\min(m,R,d)$. Write $d=rh+u$ where $0\le u<r$. The optimum is

$$
1+(r-u)(q^h-1)+u(q^{h+1}-1).
$$

Splitting a block into lengths $a,b\ge1$ saves $(q^a-1)(q^b-1)>0$ probes. Among $r$ blocks, if two lengths differ by at least two, moving one action from the longer to the shorter reduces the sum. Thus the best lengths differ by at most one.

For two buttons and 24 actions, with checkpoints available wherever needed, the savings are substantial.

| Feedback rounds available | Actions learned per round | Worst-case probes |
|---:|---:|---:|
| 1 | 24 | 16,777,216 |
| 2 | 12 | 8,191 |
| 3 | 8 | 766 |
| 4 | 6 | 253 |
| 6 | 4 | 91 |
| 8 | 3 | 57 |
| 12 | 2 | 37 |
| 24 | 1 | 25 |

With only the entrance available, even unlimited rounds still cost $q^d$ probes. With all positions available but only one batch, the very same cost remains. A cheap discovery procedure needs both access to useful intermediates and the opportunity to use their answers.

## 3. Lower bound for arbitrary checkpoints

Read the hidden word backward and compress the gaps between successive allowed lengths into levels of a tree. The branching factors are

$$
B_i=q^{k_i-k_{i-1}},\qquad 1\le i\le m.
$$

Each leaf is one possible full word. In a working machine a probe asks whether the leaf lies below a specified node. Reversing the word converts suffix tests into prefix tests. Two such subtrees are either nested or disjoint. In particular, $n$ probes in one batch can give at most $n+1$ distinct answer patterns. The smallest queried subtree containing the leaf determines all the answers, with one additional pattern if none contains it.

We prove the bound for any level-dependent branching factors $B_i\ge2$. Work only with working machines, and require the search to **hit** its actual leaf by querying that full word. This is necessary for correctness in the original problem. On any working machine whose full word was never tried, its broken twin gives the same answers on every probe, including those chosen adaptively. Hitting the leaf is stronger than merely inferring which word is left by elimination.

Let

$$
H_R(B_1,\ldots,B_m)=1+
\min_{\mathcal P}\sum_{I\in\mathcal P}\left(\prod_{i\in I}B_i-1\right)
$$

where $\mathcal P$ partitions the ordered levels into at most $R$ consecutive, nonempty blocks. A tree with one unqueried leaf and no branching requires one hit, so set $H_R(\varnothing)=1$. We prove the lower bound $H_R$ by induction on $R$. The upper bound already given applies also to hitting.

**Base case.** With one batch, every leaf must be queried. The required count is $N=\prod_i B_i=H_1$.

**Inductive step.** Suppose the first batch uses $n$ probes, leaving at most $c$ further probes on every branch. Take $c$ to be the maximum remaining count, so the total worst-case cost is $n+c$. If $c=0$, the first batch must hit all $N$ leaves. If $c\ge H_{R-1}(B_1,\ldots,B_m)$, the desired bound follows since another available round can only lower the optimum. Otherwise $1\le c<H_{R-1}(B_1,\ldots,B_m)$. Choose a level $j$ where

$$
H_{R-1}(B_{j+1},\ldots,B_m)\le c
<H_{R-1}(B_j,\ldots,B_m).
$$

Such a crossing exists since the final empty suffix costs one. Put $Q=\prod_{i<j}B_i$ with the empty product equal to one. There are $Q$ groups rooted at level $j-1$, each with $B_j$ child subtrees. Define

$$
f(x)=H_{R-1}(x,B_{j+1},\ldots,B_m).
$$

Extend the block formula to real $1\le x\le B_j$. It is a minimum of finitely many increasing affine functions, hence increasing and concave. At $x=1$ the unary level can be merged into the next block at no cost, or leaves just one candidate if the suffix is empty. Thus $f(1)\le c<f(B_j)$. Let $k$ be the largest integer with $f(k)\le c$. Then $1\le k<B_j$.

**Count inside each group.** A child subtree is touched if the first batch probes its root or any descendant. In one group, all untouched children give the same first-batch transcript. If $k+1$ children were untouched, restrict attention to these possibilities. Future probes within them are prefix probes in a tree with branching $(k+1,B_{j+1},\ldots,B_m)$. All other probes are constant on the restriction. None of its leaves have been hit. Induction would require at least $f(k+1)>c$ future probes. Each group must therefore touch at least $B_j-k$ children.

**Count between groups.** Call a group tight if exactly $B_j-k$ children are touched. It has $k$ intact children. Two tight groups cannot give the same transcript on their intact children. To prove this, keep all $k$ intact children from the first and one intact child from the second. Suppose their transcripts agree. In the remaining rounds, any probe within one of these $k+1$ children can be simulated by the corresponding prefix probe of the smaller tree. A probe above the children can select neither group, both groups, the second group alone, or the first group alone. The last two cases are simulated by testing the single extra child and, if needed, complementing the answer. This simulation costs at most one probe per original probe and preserves rounds. Every original full-word hit is still made in the simulation. If the children themselves are leaves the simulation may hit one even earlier, which is allowed. The resulting hit search would cost at most $c$ on the smaller tree, again contradicting $f(k+1)>c$.

If $g$ groups are tight, the remaining groups each need at least one additional internal probe. The $g$ tight groups require at least $g-1$ probes at or above their roots, because deeper probes are all negative on their intact children and the upper probes yield at most one more pattern than their number. For $g=0$ the same inequality holds trivially. We obtain

$$
n\ge Q(B_j-k)+(Q-g)+(g-1)=Q(B_j-k+1)-1.
$$

**Finish the step.** Since $c\ge f(k)$,

$$
n+c\ge Q(B_j-k+1)-1+f(k).
$$

The right side is concave as a function of $k$. Its minimum on $[1,B_j]$ is at one of the endpoints. At $1$ this is the cost of grouping all levels through $j$ into the first round and optimizing the suffix. At $B_j$ it is the cost of grouping all levels before $j$ into the first round and optimizing the rest. An empty initial group simply uses no round, while an empty final suffix accounts for the required last hit. Each endpoint is at least $H_R(B_1,\ldots,B_m)$. This proves the lower bound. ∎

## 4. Precision, recovery and scope

Suppose a successful terminal probe reports $\alpha>0$ and all others report zero. If each returned value has adversarial absolute error at most $\eta<\alpha/2$, threshold at $\alpha/2$ and the exact count is unchanged. The noiseless lower bound still applies. If $\eta\ge\alpha/2$, every answer may equal $\alpha/2$ in both machines forever. No guaranteed decision is possible under this error model. Repeating a probe cannot force adversarial errors to average away.

In a working machine, the full successful word is also a measurement of the fraction of a population starting at the entrance. It returns $\alpha$ there and zero from every other state. In a panel of terminal word responses on the same unknown starting population, omitting this word leaves the pure entrance and dead-state populations indistinguishable. The optimal worst-case error for the entrance fraction is then $1/2$. Including it reduces the error to $\min(1/2,\eta/\alpha)$. Dividing by $\alpha$ or answering one half attains this bound. Two mixtures of the entrance and dead states whose fractions differ by $\min(1,2\eta/\alpha)$ prove the converse. Here the population is evaluated after the working machine has been learned. Discovery itself uses known starting positions.

The example separates the cost of using a distinction, the cost of finding it and the precision required to exploit it. Its exact formula depends on the reset and terminal-read rules, the promised machine family and worst-case correctness. Seeing transition failures as they happen, accessing the hidden word directly, allowing other joint queries or charging each action separately would define different problems.

Related frameworks include combinatorial search in several rounds and search by tree queries. The argument here is self-contained and makes no claim of priority.
