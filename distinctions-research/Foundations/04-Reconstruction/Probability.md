# From matching names to probabilities

## 1. The rule before numbers

A complete experiment is a finite list of mutually exclusive and exhaustive slots. A name can occur in many experiments. A stack is a finite collection of complete experiments with repetition. Write $|P|$ for the number of experiments in stack $P$, and $c(P)$ for its vector of counts by name.

**Matching principle.** If every slot in $Q$ can be matched to a different same-name slot in $P$, then $|P|\ge |Q|$.

This is a substantive conservation rule about composing distinctions. It treats a complete experiment as one comparable unit and repeated names as interchangeable. It contains no numerical probability assignment. Counting, comparison and the choice of complete experiments are already available. The conclusion below provides possible numerical valuations. Actual physical frequencies would require a connection to sampling.

**Example.** Two experiments $abc,def$ contain exactly the same names as three experiments $ad,be,cf$. Admitting all five violates matching. No consistent probability assignment exists. With a single experiment $ab$ the matching principle permits every split. The three experiments $ab,bc,ca$ force precisely half for each name. Indeed the stack $ab,ac$ has exactly the contents of $bc$ and two extra copies of $a$, so two copies of $a$ are worth one complete experiment. This triangle is an abstract test family, not a list of sharp bases in a binary quantum system.

## 2. Existence theorem and exact ranges

**Theorem.** For a finite family of finite tests covering the names, matching is equivalent to existence of $p\ge0$ whose entries sum to one on each test. Include the singleton test $\{s\}$ to impose certainty of $s$.

**Proof.** Let $A$ be the integer matrix of counts, one row per test. If $Ap=\mathbf 1$, the weight of each stack is its length, proving the rule. If no such $p\ge0$ exists, Farkas' lemma gives $A^\top y\ge0$ and $\mathbf1^\top y<0$. Rescale to make the latter $-1$. Linear inequalities with rational coefficients that have a real solution have a rational one, for example by elimination. Clear denominators. Positive and negative parts of the integer vector $y$ are stacks $P,Q$ violating matching. ∎

For every name $x$, let $e_x$ be one slot of that name. The full range over all legal assignments is an interval with endpoints

$$
U_x=\min_{c(P)\ge c(Q)+m e_x}\frac{|P|-|Q|}{m},\qquad
L_x=\max_{c(P)+m e_x\ge c(Q)}\frac{|Q|-|P|}{m}
$$

where $m$ is a positive integer. This is ordinary linear-program duality. For example the maximum of $p_x$ has dual objective $\mathbf1^\top y$ with $A^\top y\ge e_x$. Clear denominators of an optimal rational dual solution, obtaining exactly the first formula. Negating the objective gives the second. Feasibility and boundedness hold from the assumptions. Mixing optimal assignments attains intermediate values.

The proof also works as an existence test for infinite families of finite tests. Any contradiction to the matching condition is finite. Conversely every finite subsystem is feasible, so compactness of the product of unit intervals gives a simultaneous assignment. Name bounds become an infimum and supremum of finite certificates, by applying the same compactness argument to any stricter proposed bound. Finite tests need not attain the limiting ratios.

**Recursive identity.** In the finite case discard globally impossible slots, those of upper bound zero. Two bags of slots $E,F$ are equal to every additive observer precisely when there are equal-length stacks $P,Q$ and an integer $k>0$ with

$$c(P)+kE=c(Q)+kF.$$

To prove the forward implication, average one positive witness per remaining name. This gives a strictly positive assignment. Small perturbations along the kernel of $A$ preserve feasibility in either direction. Thus $E-F$ annihilates that kernel, so is a linear combination of the rows, with rational coefficients by elimination. Evaluation on the positive assignment shows the coefficients sum to zero. Clear denominators and separate signs. The reverse direction follows by evaluation.

If equal names are merged, keep their multiplicities in every experiment. Pullback identifies the state spaces bijectively. Applying the identical observer again cannot give a new strict level. To continue the hierarchy one must change the interactions, combine experiments, or restrict resolution. This is an idempotence result with a fixed observer.

### How large can the necessary regrouping be?

For $d$ levels, create two chains with common anchors $g,u$ and $x_0=g$ on each. Within each chain, use fresh local names at each step and the four triples

$$
(x_{i-1},u,a_i),\quad(x_i,y_i,a_i),\quad(x_i,b_i,c_i),\quad(y_i,b_i,c_i).
$$

All names may have weight $1/3$. The last two triples give equal weights to $x_i,y_i$. The first two then give $2p(x_i)=p(x_{i-1})+p(u)$. Both tips have weight $p(u)+2^{-d}(p(g)-p(u))$ in every state.

Yet the smallest integer $k$ that works in the regrouping formula is **exactly $2^d$**. Subtracting the rows as above gives an integer relation for $2x_i-x_{i-1}-u$ with coefficients summing to zero. Telescope in the two chains and subtract, giving sufficiency. For necessity give every label of the second chain and both anchors charge zero modulo $2^d$. On the first chain assign $x_i,y_i$ charge $2^{d-i}$, $a_i$ charge $-2^{d-i+1}$, $b_i$ charge $-2^{d-i}$ and $c_i$ zero. Every triple sums to zero. The tip charges differ by one, so $2^d$ divides $k$. This measures literal copies in a regrouping. The proof describing those copies can be short. The example uses abstract tests.

## 3. Time and conditional probability

Suppose a first complete test $T$ is followed by a choice of continuation test $S_x$ for each observed name $x$. All branchwise substitutions are available. A named leaf $(x,y)$ is the same slot across the procedures where it appears. Continuations allowed for $x$ must agree wherever that first name occurs. Let $w(x,y)$ be any normalized nonnegative assignment to the complete leaf experiments.

Change only one branch. Subtracting the normalization equations gives

$$\sum_{y\in S_x} w(x,y)=p(x)$$

independently of the continuation chosen at that branch. Summing across $T$ makes $p$ a first-stage state. If $p(x)>0$, the ratios $q_x(y)=w(x,y)/p(x)$ form a state of the continuation. At a zero-weight branch all leaves are zero. Conversely every such family gives a valid joint assignment by

$$w(x,y)=p(x)q_x(y).$$

The analogous result follows for any finite tree by induction. When every branch has the same unique admissible continuation state, independence follows. Several possible states leave room for correlations. Shared marginal probabilities alone cannot distinguish two fair independent bits from perfect copies. If the first measurement changes which subsequent experiment is possible, the branch has to encode that change. This describes adaptive classical records and does not supply a quantum state update law.

## 4. Relation to earlier counts

The 30-triple example in the previous packet had an upper certificate where 14 complete tests cover 11 tests, including four calibrated singletons, plus four extra instances of the target. This is $U\le(14-11)/4=3/4$. The new construction in `geometry.py` can be read as a succession of these same slot comparisons. [Finite geometry](Finite_Geometry.md) explains the geometry guaranteeing those experiments can coexist.

For context see Fritz on ordered commutative monoids, Pitowsky on betting and quantum probability and Barnum et al. on general probabilistic theories. The matching theorem is an application of classical linear duality.
