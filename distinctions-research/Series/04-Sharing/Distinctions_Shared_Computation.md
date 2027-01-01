<!-- part RESEARCH NOTE   /   25 DECEMBER 2026 -->

# Who needs to see which inputs?

**The cost of computing several answers from the same evidence**

Consider a machine with 255 output bits. Each input wire feeds at most one local processor. A central processor sees the entire input and can broadcast the same short message to everyone. How many bits must it send to make every answer correct?

Here are two machines with independent, fair outputs under fair inputs. Choose any pair of outputs. Even their complete two-output truth tables agree after a suitable permutation of the input wires. The permutation can depend on the pair. The machines impose identical costs if the central processor has to pay separately for each recipient.

| Quantity | Machine A | Machine B |
|---|---:|---:|
| Input bits, all active | 2,097,407 | 2,097,407 |
| Output bits | 255 | 255 |
| Private bits required in total | 254 | 254 |
| Minimum common broadcast | 9 | 120 to 169 |
| Probability of perfect recovery with 9 bits | 1 | At most $5.26\times10^{-34}$ |

The last two rows allow arbitrary nonlinear local processing. The lower bound comes from a controlled intervention. Changing at most 32 inputs can leave A unchanged while producing any specified 255-bit change in B.

<!-- figure route -->

*Figure 1.* Three routes from the same restriction. One estimates the cost of discarding information. A second prices the information that must be returned privately. A third asks which work can be shared.

The main results are the matched constructions in §§8–10 and the common rate law in §11. Sections 2–5 provide a practical alternative to testing statistical independence. Section 12 turns the separation into an experiment that can be run with persistent learners.

*Notes.* This is a standalone continuation of Minimal change and independence. The bounds above are finite mathematical guarantees, with the probability taken over uniform inputs. The exact minimum for B is unknown here.

<!-- page -->

<!-- part I   /   THE MODEL -->

## 1. From a minimal edit to an input assignment

Let $X=(X_1,\ldots,X_D)$ be independent bits with both values possible. A deterministic map $F$ produces $Y=(Y_1,\ldots,Y_d)$. Use base-two logarithms. An input is essential for an output if some flip of that input changes the output.

For a surjection of full Boolean cubes, the earlier note proved the equivalence of three requirements. The map preserves all inclusion-minimal edits to every goal at every start. Each input is essential to at most one output. The outputs are independent under every product input distribution.

Here an edit is minimal if no proper subset of its flipped coordinates reaches the goal. The first requirement says that projecting all minimal detailed edits gives exactly the minimal abstract outcomes. The second gives a computational interpretation. Assign each essential input to its sole user. The resulting local computations need no communication.

### Three different ways to relax that requirement

Partition the inputs into sets $S_1,\ldots,S_d$ and give $X_{S_j}$ to reader $j$. Empty sets are allowed. Unused inputs may be assigned arbitrarily. The routing is fixed before seeing the sample. A reader can perform any computation on what it receives.

| Model | Central help | Cost |
|---|---|---|
| Prediction | None | Expected number of wrong bits |
| Private messages | Separate message to each reader | Sum of rates, bits per sample |
| Broadcast | One common message | Bits to recover the whole vector |

Private rates allow long independent blocks with vanishing probability of error. Broadcast uses a single input and fixed-length messages, with exact recovery unless indicated. For the fair-input parity examples the private optimum also holds with exact single-sample messages.

In all three models a central helper, when present, knows every input. We do not charge its internal runtime. A broadcast bit costs one regardless of the number of recipients. Later we allow a raw input to feed up to $a$ readers, its *fan-out*.

> With a fixed broadcast value, changing $k$ inputs can affect at most $ak$ local answers. Most of the lower bounds in this note use only this fact.

*Notes.* The full-cube assumption matters for the connection to minimal edits. The communication models are also meaningful when the map is not onto. The matched examples are onto.

<!-- page -->

<!-- part II   /   PREDICTION -->

## 2. A stable test by paired resampling

Choose a candidate set $S$ of inputs for one output bit $f$. Keep those inputs and resample all others independently. Write $X^{(S)}$ for the resulting input. Define

$$
e_f(S)=\min_g\Pr[g(X_S)\ne f(X)],\qquad
D_f(S)=\Pr[f(X)\ne f(X^{(S)})].
$$

The minimization ranges over all local predictors, including constants. If $p=\Pr(f=1\mid X_S)$, the conditional error is $\min(p,1-p)$ and the disagreement of the two copies is $2p(1-p)$. Consequently

$$
e_f(S)\le D_f(S)\le 2e_f(S).
$$

**Proposition 1.** Minimize the sum of disagreements over disjoint assignments, obtaining $D_*$. Let $E_*$ be the minimum expected number of wrong bits. Then $D_*/2\le E_*\le D_*$. An assignment minimizing disagreement gives at most twice the best prediction error when paired with optimal local predictors.

This is a dimension-independent statement. It concerns a coupling of two inputs. Marginal output distributions do not contain this information. If surjectivity of the local approximation is required, it suffices that every reader's error be below its less frequent label probability. Then each local predictor is nonconstant and disjoint inputs realize every output pattern.

### What to measure on a real computation

For one proposed assignment, draw an independent pair $X,X'$. Evaluate $F(X)$ once. For each reader use $X$ on its own set and $X'$ elsewhere, and compare its output with the original one. Average the fraction of disagreements over independent pairs.

For $M$ assignments fixed before validation, the average disagreement per output is within $\epsilon$ of its expectation simultaneously with probability at least $1-\eta$ using

$$
n\ge\frac{\ln(2M/\eta)}{2\epsilon^2}
$$

pairs, by Hoeffding's bound [15] and a union bound. Dependence among readers within one pair is harmless. This evaluates a finite shortlist. Finding the globally best assignment may be expensive.

*Notes.* For correlated natural inputs, sample the omitted coordinates from their conditional law given the retained ones to measure predictive error. Independent replacement then measures a different intervention and can leave the legal state space.

<!-- page -->

<!-- part II   /   PREDICTION -->

## 3. Fourier analysis turns error into a graph

Take fair inputs and the sign $g_j=(-1)^{Y_j}$. Its Walsh expansion uses the products $\chi_A(X)=(-1)^{\sum_{i\in A}X_i}$, with coefficients $\widehat g_j(A)=\mathbb E[g_j\chi_A]$. Conditioning on $X_S$ deletes exactly the terms with $A\not\subseteq S$. Orthogonality and conditional independence of the resampled copies give

$$
2D_{f_j}(S)
=1-\mathbb E[\mathbb E(g_j\mid X_S)^2]
=\sum_{A\not\subseteq S}\widehat g_j(A)^2. \tag{1}
$$

The same identity holds with the centered, normalized product basis for biased independent inputs. This is the usual spectral view of resampling [1].

### Which interactions can coexist?

Make a vertex $(j,A)$ for each nonzero coefficient with nonempty $A$, weighted by $\widehat g_j(A)^2$. Connect vertices from different outputs if their input sets intersect.

**Proposition 2.** Twice the optimum sum of disagreements is the minimum weight of a vertex cover of this graph. A vertex cover meets every edge.

**Proof.** Terms retained by an assignment have $A\subseteq S_j$. They cannot include both endpoints of an edge. Conversely any independent set can be retained by giving each reader the union of its selected input sets. The unions are disjoint. Removing the other terms costs exactly the weight in (1) at the optimum.

With two outputs the graph is bipartite. Make a flow network with one side connected from a source, the other to a sink, and capacities equal to the term weights. Direct conflict edges across with capacity greater than all weights combined. A minimum cut finds the optimal assignment. Listing the spectrum can still take exponential space.

### A small calculation

Let $Y_1=X_1\land X_2$ and $Y_2=X_2\oplus X_3$. The AND sign puts weight $1/4$ on each of $\varnothing,\{1\},\{2\},\{1,2\}$. The parity puts unit weight on $\{2,3\}$. Cover the two conflicts by dropping the two AND terms containing input 2. The cost in (1) is $1/2$. Both optimal disagreement and optimal expected mistakes are $1/4$.

*Notes.* The graph tracks joint input requirements of individual terms. One input shared by ten Fourier terms can affect their costs together. Counting edges alone loses that information.

<!-- page -->

<!-- part III   /   PRIVATE COMMUNICATION -->

## 4. When information has to be returned privately

For a fixed assignment define the private cost

$$
L(S)=\sum_j H(Y_j\mid X_{S_j}),\qquad L_*=\min_S L(S).
$$

This is the optimal expected sum of binary log losses. It also gives the minimum sum of private message rates. Apply lossless source coding with decoder side information to each reader separately [2]. Conversely each message must resolve its reader's remaining uncertainty up to a vanishing term, by the entropy chain rule and Fano's inequality. Separate charging lets those lower bounds be added.

### Two kinds of information loss

Let $\mathrm{TC}(Y)=\sum_j H(Y_j)-H(Y)$ be total correlation [3]. For each observed $Y$, compare the actual posterior on all inputs with the product of the local posteriors.

**Proposition 3.** For independent inputs and a deterministic map,

$$
L(S)=\mathrm{TC}(Y)+
\mathbb E_Y D_{\mathrm{KL}}\!\left(
P_{X\mid Y}\,\middle\|\,\prod_j P_{X_{S_j}\mid Y_j}\right). \tag{2}
$$

**Proof.** Expand the divergence. It equals $\sum_j H(X_{S_j}\mid Y_j)-H(X\mid Y)$. Use $H(X\mid Y)=H(X)-H(Y)$ and $\sum_j H(X_{S_j})=H(X)$. The remaining terms give (2).

This also gives a forward description. The divergence from the actual joint law to $P_X\prod_j P(Y_j\mid X_{S_j})$ equals $L(S)$. This is the deterministic case of a split conditional model, closely related to stochastic interaction [4]. We optimize which inputs go to prescribed outputs.

### Independent answers can still compete

With fair bits let $Y=(X_1,X_1\oplus X_2)$. The outputs are independent. Any exclusive assignment leaves at least one parity missing a fair input, so $L_*=1$. The entire bit in (2) comes from the posterior term.

For the simultaneous counterexample in §§7.2–7.3 of the previous note, one local reader errs at least $(1-e^{-h})/2$ for every assignment. That proof allows constants. Since binary entropy obeys $h_2(p)\ge2\min(p,1-p)$, its private cost lies between $1-e^{-h}$ and 1. Giving everything to one reader proves the upper bound. The private cost detects what both approximate tests missed.

*Notes.* For correlated inputs subtract the total correlation among the assigned input blocks from the right side of (2). Independence is also used in the optimization that follows.

<!-- page -->

<!-- part III   /   PRIVATE COMMUNICATION -->

## 5. An exact certificate of competition

Write $N=[D]$. For each output define the information lost when a set $T$ of inputs is withheld,

$$
r_j(T)=H(Y_j\mid X_{N\setminus T}).
$$

This is normalized, increasing and submodular. Indeed $H(Y_j,X_S)$ is submodular in $S$ by nonnegativity of conditional mutual information. Subtracting $H(X_S)$, which is modular for independent inputs, preserves submodularity. Taking complements also preserves it.

For two readers, one loses $T$ and the other loses its complement. Thus $L_*$ is the minimum of a submodular function. This yields polynomially many value-oracle operations [5]. It does not promise that the required entropies can be learned cheaply.

### A lower bound that is always tight

Put nonnegative prices $p_i$ on inputs. Require that their sum on each set $T$ fit inside each reader's loss on that set. By Edmonds' polymatroid intersection theorem [6],

$$
L_*=\max_{p\ge0}\left\{\sum_i p_i:
\sum_{i\in T}p_i\le r_j(T)\quad\text{for all }T,\ j=1,2\right\}. \tag{3}
$$

Any feasible prices certify a lower bound by adding the inequalities for the complementary withheld sets. The theorem guarantees prices meeting the best assignment exactly. This is a statement about competition for raw inputs. It is possible for the two answers to have zero mutual information and a positive price.

### Let a raw input go to both readers

Suppose duplication of input $i$ costs $c_i\ge0$ bits. Then the optimal private cost plus duplication charges is exactly (3) with the additional caps $p_i\le c_i$.

To see this, replace $r_1(T)$ by $\min_{A\subseteq T}(r_1(A)+c(T\setminus A))$. It withholds $A$ and duplicates $T\setminus A$. The new function is normalized and increasing. For submodularity take minimizers at two sets and use their union and intersection as candidates. The modular charge sums agree. Its price inequalities are exactly the old ones together with the caps. Apply (3) again.

*Notes.* The two-reader spectral cut of §3 can be viewed as a parallel certificate for quadratic loss. Shannon entropy needs no assumption that its loss decomposes into nonnegative Fourier weights.

<!-- page -->

<!-- part III   /   PRIVATE COMMUNICATION -->

## 6. More readers change the optimization

Give each vertex of a graph a reader, each edge an independent fair bit, and each reader its own independent private bit. Reader $j$ must return the XOR of its bit and its incident edge bits.

A reader knows its answer if it owns every required input. Otherwise its uncertainty is one bit. Readers with missing inputs cover every edge. Conversely, for a vertex cover, give each vertex outside it all incident bits. There is no conflict. Therefore **the private optimum equals the minimum vertex cover size**. These parity maps are onto and have independent fair outputs. The optimization already contains vertex cover even when probabilities are trivial to compute.

### A relaxation with a sharp factor

For $d\ge2$ let $x_{ij}\ge0$ be fractional ownership, with $\sum_j x_{ij}=1$. The following objective agrees with private cost on integral assignments.

$$
\mathcal R(x)=\sum_j\int_0^1 r_j(\{i:x_{ij}<u\})\,du.
$$

This is a sum of Lovász extensions in missing fractions $1-x_{ij}$. It is convex by submodularity. One proof writes each extension as a maximum of linear functions. Order the missing fractions decreasingly and charge each element its marginal increase in $r_j$ along the chain. Diminishing returns makes the price feasible on every subset. Summing along that chain attains the integral, while all feasible prices lower-bound it [6,7].

**Proposition 4.** If $\mathcal R_*$ is the fractional minimum, then

$$
\mathcal R_*\le L_*\le (2-2/d)\mathcal R_*.
$$

Choose one reader uniformly. Give it threshold $u$ uniform on $[0,1/2]$ and all others threshold $1-u$. Give input $i$ to a reader whose fraction exceeds its threshold. No two can qualify. Assign leftovers arbitrarily. For each reader the threshold density on the two half intervals is $2/d$ and $2-2/d$, respectively. Monotonicity of loss and integration prove the bound.

For the complete graph the true price is $d-1$. Splitting every edge equally between its endpoints and keeping private bits local gives fractional cost $d/2$. The factor is therefore attained.

*Notes.* Computing an exact optimum with many readers is difficult even before estimating entropy. The rounding guarantee applies to this relaxation with fixed, labeled output tasks.

<!-- page -->

<!-- part IV   /   PUBLIC COMMUNICATION -->

## 7. What one broadcast can do

Let $b_a(F)$ be the least fixed number of common bits for exact computation on every input when a raw bit can feed at most $a$ readers. Use $a=1$ unless stated. The helper sees all raw inputs. Each reader sees the same message and its assigned raw inputs. The wiring can be chosen for $F$.

Fixing a message $m$ leaves a local map $D_m$. For any two input words,

$$
d_H(D_m(x),D_m(x'))\le a\,d_H(x,x').
$$

For $a=1$ the map is a list of disjoint functions, possibly constant. Each message selects a computation that works on some part of the input space. In the fixed-wiring model all choices use the same assignment. With an assignment fixed, two inputs must have different messages if any reader sees identical raw inputs but needs different answers. Coloring this conflict graph is necessary and sufficient for zero-error communication [8,9].

### A counting bound for arbitrary decoders

Write $V(d,u)=\sum_{j=0}^{\min(d,u)}\binom dj$. Suppose $F$ is binary linear. Let $Z$ be any set of distinct output differences, each attainable by an input mask $w_z$ of weight at most $k$. Use the same mask at every start.

**Theorem 5.** With $b$ broadcast bits and uniform inputs, the probability of at most $e$ wrong outputs satisfies

$$
\Pr\{\text{at most }e\text{ errors}\}
\le \min\left(1,\frac{2^b V(d,ak+e)}{\lvert Z\rvert}\right). \tag{4}
$$

**Proof.** Draw $x$ uniformly and $z$ independently uniformly in $Z$. The perturbed input $x'=x\oplus w_z$ is uniform. Fix $x$. For each message $m$, any successful target $F(x')=F(x)\oplus z$ must lie within $ak+e$ of $D_m(x)$. There are at most $V(d,ak+e)$ such targets per message. Sum over messages and average over $x$.

The proof also permits random coins independent of the inputs, by fixing the coins first. It even permits the wiring to depend on the message, provided each fixed-message decoder obeys the distance inequality.

*Notes.* The same proof works for nonlinear targets whenever the perturbations keep the overall input law uniform and give distinct target words at every fixed starting point. Internal computational power is unrestricted.

<!-- page -->

<!-- part IV   /   PUBLIC COMMUNICATION -->

## 8. A finite separation with exact prices

A binary matrix describes the task $Y=AX$ over $\mathbb F_2$. A column is the output difference caused by flipping one input. A unit column changes just one output.

Let $d\ge3$ and $u=2^{d-2}$. Construct two matrices with $(d+1)u$ columns.

**A.** Use $u$ all-one columns and $u$ copies of each unit column.

**B.** Use every $d$-bit column once and pad with $(d-3)u$ unused columns.

<!-- figure pairs -->

*Figure 2.* The seven-output case. One vertical strip is one input. Ink marks readers whose requested parity includes that bit. The right matrix uses padding only to match the number of inputs. Section 10 removes that convenience.

Every pair of rows in either matrix has exactly $u$ occurrences of each of $11,10,01$. The rest are $00$. The two-output tasks are identical after permuting inputs for that pair. Each matrix contains the identity, so fair inputs give the same uniform joint output law. Each pair of readers needs a shared variable, hence at most one reader can get everything privately. Both private costs are $d-1$.

A needs precisely one public bit, the parity of all common inputs. Zero fails since some raw inputs affect several outputs. For B every output difference is attainable in at most one flip. Equation (4) gives $b\ge d-\lfloor\log_2(d+1)\rfloor$.

### Achieving the bound

Set $s=\lfloor\log_2(d+1)\rfloor$. Choose an $s$-by-$d$ matrix $H$ whose columns include every nonzero $s$-bit vector. For each column $v$ of B choose $e=0$ if $Hv=0$, or a unit vector with $He=Hv$ otherwise. Then $v=e+c$ with $c\in\ker H$.

Route this raw input to the reader named by $e$, if any. The helper broadcasts the $d-s$ coordinates in a basis of $\ker H$ of the sum of all active $c$'s. Each reader adds its local parity. This proves equality against arbitrary decoders.

*Notes.* When $d=7$, the two common budgets are 1 and 4. When $d=15$, they are 1 and 11. The large gap in this first construction requires exponentially many raw inputs.

<!-- page -->

<!-- part IV   /   PUBLIC COMMUNICATION -->

## 9. What a linear broadcast buys

For a binary matrix $A$, restrict the helper to linear broadcasts. Readers may still use arbitrary functions. The exact public cost in this setting is

$$
b_a^{\mathrm{lin}}(A)=
\min_{\substack{B\text{ binary}\\\text{each column has weight }\le a}}
\operatorname{rank}_{\mathbb F_2}(A-B). \tag{5}
$$

**Proof.** Route the nonzeros of $B$ directly and send a basis of the row space of $A-B$ evaluated on the input. Conversely, the linear observations of a reader must determine its requested linear form. If that form were outside the span of its observations, a vector in their common kernel would change its answer. Thus even a nonlinear decoder can be replaced by a linear combination on the attainable observations. Gather the local parts into $B$.

Equivalently, find the least dimension of a linear subspace within Hamming distance $a$ of every column. For a proposed $B$ take the column space of $A-B$. Conversely choose a nearby subspace vector for each column and implement the difference locally. This connects the model to index coding and covering codes [9–11].

### A covering lemma for later use

For binary words of length $q$ there is a linear subspace within distance $a$ of every word with dimension at most

$$
\left\lceil \log_2\left(\frac{2^q}{V(q,a)}(q\ln 2+1)\right)\right\rceil.
$$

Start with the zero subspace and let $U$ be the uncovered words. Adding a generator $g$ leaves $U\cap(U\oplus g)$ uncovered. Its average size over all $g$ is $|U|^2/2^q$. Choose a generator no worse than average. The new uncovered fraction is at most the square of the old one. After $m$ steps the uncovered count is at most

$$
2^q(1-V(q,a)/2^q)^{2^m}\le 2^q\exp(-2^m V(q,a)/2^q).
$$

At the displayed dimension this is below one. The construction is an existence proof. Exhaustively choosing these generators can be expensive.

*Notes.* Formula (5) also describes the transpose of a systematic linear query problem. Our direct restriction limits readers per raw input. A limit on inputs per reader defines another model [10].

<!-- page -->

<!-- part V   /   MATCHING LOCAL VIEWS -->

## 10. Many local agreements, different global costs

Fix $t\ge2$. Two tasks have the same local views through order $t$ if, for every choice of at most $t$ output rows, their restricted matrices agree up to permutation of raw input columns. This preserves the entire selected truth table up to an input renaming, including every test invariant under that renaming.

**Theorem 6.** For fixed $t$ and growing $d$, there are two onto linear tasks of polynomial input size with the same local views through order $t$, fair independent outputs and private cost $d-1$. One uses $O_t(\log d)$ public bits. The other needs $d-o(d)$ even with nonlinear decoders. Every input can be made active.

### A list of balanced masks

Choose $d$ labels $h_j\in\mathbb F_2^r$ such that any $t$ or fewer are linearly independent. Greedily exclude sums of up to $t-1$ earlier labels. It suffices that $2^r>\sum_{i=0}^{t-1}\binom{d-1}{i}$. Take the least such $r$. For $u\in\mathbb F_2^r$ define

$$
c(u)_j=w_j\oplus\langle h_j,u\rangle .
$$

On every selection of up to $t$ rows these masks list all patterns equally often, the defining property of an orthogonal array [12]. Let $q=\lceil\log_2 d\rceil$ and $L=\lceil d/q\rceil$. Choose $w$ so every $c(u)$ has weight greater than $q$. This is possible for large $d$ since the excluded offsets number at most $2^r V(d,q)<2^d$.

### Wiring the two tasks

Split the rows into $L$ groups of at most $q$. Write $P_g z$ for a $q$-bit word inserted in group $g$, dropping unused final positions. Both tasks have one private unit column per output. Add one input for each $(g,z,u)$ with columns

$$
A_{g,z,u}=c(u),\qquad B_{g,z,u}=c(u)\oplus P_g z.
$$

At each fixed $(g,z)$, translating by $P_g z$ permutes the balanced pattern counts on any selected rows. All added columns are nonzero. The input count is $d+L\,2^{q+r}$. The unit columns guarantee surjectivity and the pair profiles guarantee a common input for each pair. Thus both private costs are $d-1$.

*Notes.* The comparison permits a different permutation for each local view. With persistent input IDs, the single-row supports of a linear map already determine the matrix.

<!-- page -->

<!-- part V   /   MATCHING LOCAL VIEWS -->

## 10.1. An intervention that separates the pair

The added columns of A lie in the span of $w$ and the $r$ label coordinates. Broadcast at most $r+1$ bits describing their sum. The private unit inputs are already local.

For B prescribe any desired displacement $z$ on $d$ outputs. Split it into its group words $z_g$. Flip the input $(g,z_g,0)$ for every group. Every selected column contains the same $w$. If $L$ is odd, flip one additional input $(1,0,0)$ to cancel the last copy of $w$. Repeated flips cancel.

> At most $k=L+(L\bmod 2)$ identical raw edits produce zero displacement in A and the prescribed displacement in B. A uniformly chosen edit of this form produces zero bits of output uncertainty in A and $d$ bits in B, conditional on the starting state.

Equation (4) with $|Z|=2^d$ and $a=1$ now gives $b\ge d-\log_2 V(d,k)$. Since $k/d\to0$, the volume term is $o(d)$, proving Theorem 6. The $d$-bit upper bound just sends the output.

### Explicit finite instances for pairs

Set $d=2^r-1$, $r\ge4$, and $q=r$. Take all distinct nonzero labels and $w$ all ones. The nonconstant masks have weight $2^{r-1}-1$. In A the $2^r$ distinct masks and zero have pairwise distance at least three. From the zero input, a fixed message can serve at most one of these targets at distance one in the input, since its local answers can move at most one bit. Thus A needs exactly $r+1$ common bits.

| Outputs | Active inputs | Maximum flips | A exact | B lower | B upper |
|---:|---:|---:|---:|---:|---:|
| 31 | 7,199 | 8 | 6 | 8 | 26 |
| 63 | 45,119 | 12 | 7 | 22 | 51 |
| 127 | 311,423 | 20 | 8 | 51 | 84 |
| 255 | 2,097,407 | 32 | 9 | 120 | 169 |
| 511 | 14,942,719 | 58 | 10 | 255 | 352 |

Apply §8 to each group's $q$-bit contribution and add $r+1$ bits for the common part. Alternatively apply §8 once to the full output. The table takes the smaller of $r+1+L(q-\lfloor\log_2(q+1)\rfloor)$ and $d-r$. The lower bounds round the volume inequality upward.

*Notes.* At 255 outputs, (4) gives $2^{9-255}V(255,32)\simeq5.2530\times10^{-34}$ for exact recovery with nine bits. This probability bound uses uniformly random raw inputs.

<!-- page -->

<!-- part V   /   A RATE LAW -->

## 11. One entropy curve, two resources

Let $h_2(x)=-x\log_2 x-(1-x)\log_2(1-x)$ with the usual continuous endpoints. Define $R(x)=1-h_2(x)$ on $[0,1/2]$, and zero above $1/2$.

**Theorem 7.** For task B of §10 with fixed $t$, the following two limits hold.

| Resource allowed to grow | Recovery requirement | Public bits per output |
|---|---|---:|
| Raw fan-out $a/q\to\rho$ with $a\ge1$ | Exact on every input | $R(\rho)$ |
| Average error fraction at most $\delta$, fan-out one | Uniform inputs | $R(\delta)$ |

<!-- figure rate -->

*Figure 3.* The horizontal coordinate is a fraction of a group allowed to read each input, or a fraction of answers allowed to be wrong. The vertical coordinate is the limiting public cost. The first model requires zero errors.

### Proof for exact computation

For the lower bound apply (4) to the intervention of §10.1. It gives $b\ge d-\log_2 V(d,ak)$ and $ak/d\to\rho$. For $m\le n/2$, the binomial bounds

$$
\frac{2^{n h_2(m/n)}}{n+1}\le V(n,m)\le 2^{n h_2(m/n)}
$$

follow by considering Bernoulli trials of bias $m/n$. The modal weight $m$ has probability at least $1/(n+1)$, and every word of weight at most $m$ has probability at least $2^{-n h_2(m/n)}$. Above half the ball contains at least half the cube.

For the upper bound send the base mask sum in at most $r+1$ bits. For each group use the covering subspace from §9. Decompose every group column into a subspace vector plus at most $a$ local bits. Broadcast the sum of subspace vectors in basis coordinates. Route the residual to its readers. The final short group simply discards the unused positions.

This costs at most $r+1+L(q-\log_2 V(q,a)+O(\log q))$ bits. Divide by $d$ and use $Lq/d\to1$. The two bounds agree, including the case $a/q\to0$.

<!-- page -->

<!-- part V   /   A RATE LAW -->

## 11.1. Why loss and replication have the same curve

A classic rate–distortion calculation gives $1-h_2(\delta)$ for a fair binary source with Hamming loss up to one half [13]. Here every reader additionally has some raw inputs for free. The issue is whether that side information lowers the rate.

### A uniform output hidden in a short intervention

Let $X$ be uniform and choose a uniform $d$-bit displacement $Z$ independently. Put $X'=X\oplus w_Z$ using the edits of §10.1. Write $Y'=F(X')$ for B's answer. Then $X'$ is uniform, and

$$
Y'=F(X)\oplus Z,\qquad H(Y'\mid X)=d.
$$

Let the encoder send $M=M(X')$. Suppose the decoder's answer $D_M(X')$ has expected Hamming error at most $\delta d$. At fixed $M$, changing back to $X$ alters at most $ak$ answers. Thus $D_M(X)$ predicts $Y'$ with expected error at most $\delta d+ak$. Put $\theta=\min(1/2,\delta+ak/d)$.

Given $X,M$, the error vector determines $Y'$. Subadditivity of entropy and concavity of binary entropy bound the conditional entropy of that vector by $d h_2(\theta)$. Consequently

$$
b\ \ge\ I(Y';M\mid X)
\ \ge\ d[1-h_2(\theta)]. \tag{6}
$$

At fan-out one the intervention overhead $k/d$ tends to zero. For the matching upper bound the helper may ignore the local inputs entirely. Cover the $d$-cube at radius $\lfloor\delta d\rfloor$ using §9 and send the index of a nearby codeword. This even guarantees the error tolerance on every input.

### What remains when both resources are available?

For $a/q\to\rho$ and mean error at most $\delta$, (6) gives a lower bound $R(\rho+\delta)$ and either construction gives an upper bound $\min(R(\rho),R(\delta))$. The two proofs settle the axes. They leave the interior open.

> A tiny set of well-chosen input changes can carry an entire independent answer. Giving the decoder the unperturbed input converts a restriction on wiring into a source-coding lower bound.

*Notes.* Randomized protocols obey the same mean bound by fixing their random coins to a realization with no worse average performance.

<!-- page -->

<!-- part VI   /   COMPUTATIONAL EXPERIMENT -->

## 12. A controlled experiment for Triad

The experiment should distinguish a learner that discovers what can be shared from one that notices only correlations among answers. The construction gives a control with matching pair statistics, a known intervention and an information budget.

### Start with a computable baseline

Take $r=6$, so $d=63$. Both tasks have 45,119 raw bits and need 62 private bits. Give each direct bit at most one reader. Supply a central writer with a seven-bit public channel. For A the explicit solution sends the common affine contribution. For B any such system is correct on all 63 bits with probability at most $4.78\times10^{-5}$ under uniform inputs, even with unlimited local compute. At 51 bits the explicit group code solves B.

These are controls for the channel implementation. The benchmark has no learning requirement if the wiring and the algebraic solution are handed to the learner.

### Keep one population through a change

Run A, then B, then A again. Keep the inventor, learned gates and readers alive. Randomize physical input names once per lineage. Allow proposals to assign a raw feature to a reader, move it, or compute a public bit. Charge one bit for any information transmitted to everybody. Count all access paths, including state that can pass sample-specific information between readers.

Use independent fresh raw inputs for scored decisions. Commit wiring and weights before drawing each input. Deliver feedback after all readers answer. Use a separate intervention stream for discovery. If the learner can observe a baseline answer and its edited counterpart on the scored round, the information available to it has changed.

| Measurement | What it distinguishes |
|---|---|
| Bit error and whole-vector recovery | Partial progress versus exact transmission |
| Paired resampling per proposed reader | Cost of dropping a particular input set |
| Entropy of response to the group edits | A common cancellation versus $d$ independent bits |
| Paid bits, raw fan-out, gate count and time | Communication versus computation |
| Reacquisition on return to A | Retention versus relearning |

Run several independent training histories and report results by lineage. Compare the learned system with the direct algebraic implementations and with an untrained allocation. The symbolic generator supplies controlled tasks and interventions. Training a Triad population is a separate empirical step.

*Notes.* The generator's direct sampling of paired outputs is for checking interventions. Use actual raw input vectors, or a consistent random-access implementation of them, when evaluating prediction. Never expose the target mask to a scored decoder.

<!-- page -->

<!-- part VI   /   THE CONNECTIONS -->

## 13. Which links carry a theorem?

The distinctions program began with the behavior of a representation under edits. The same local restriction now has several mathematical descriptions. Each one depends on which resource is being counted.

| Starting point | Resulting object | Scope |
|---|---|---|
| Disjoint essential inputs | Exact minimal updates | Onto, full Boolean cubes |
| Replacing omitted inputs | Two-sided error estimate | Independent or conditional resampling |
| Squared Fourier coefficients | Weighted conflict graph | Product input law |
| Log loss | Private coding rate | Independent samples, vanishing error |
| Entropy of withheld inputs | Submodular loss | Independent coordinates |
| Fixed broadcast message | Hamming distance bound | Each input feeds at most $a$ readers |
| Binary linear broadcast | A nearby low-rank matrix | Fixed direct wiring |
| Matched local views | Orthogonal arrays | Input renaming allowed per view |
| Short interventions | Source-coding converse | Uniform base, controlled displacements |

### A diagnostic hierarchy

**First measure predictability.** If a proposed partition has small resampling disagreement, the associated local computation is close in expected bit error. The previous note's counterexamples mean that small dependence of the answers alone cannot give this certificate.

**Then price what is missing.** If readers need different information, conditional entropies measure the private rate. If they might reuse one message, private cost can greatly overstate the necessary communication. For the linear tasks here, the complete pairwise overlap graph forces maximal private cost in both machines.

**Finally measure coordinated effects.** When raw identities are available, measure the column masks or their nonlinear counterparts across all outputs at once. When only small projections can be compared, test the response to coordinated changes. In §10.1 the same edits either cancel completely or produce a uniformly random answer.

### A further mathematical question

How small can the raw input dimension be for this separation? The polynomial construction has $O_t(d^{t+1}/\log d)$ inputs. For the particular proof using all $2^d$ displacements in $k$ edits, one must have $V(D,k)\ge2^d$, since there must be that many masks. This restricts the method. It does not establish the least size of a separating pair.

*Notes.* The interactive companion follows these links. Selecting a node shows the relevant assumptions or the experiment that would distinguish two cases.

<!-- page -->

<!-- part VII   /   CHECKS AND SCOPE -->

## 14. Checks and relation to earlier work

The programs use standard Python. The small cases use complete enumeration. Larger families are generated from algebraic descriptions and checked by their column identities, selected interventions and exact volume counts.

| Check | Coverage |
|---|---|
| Disagreement, Bayes bounds and submodularity | All 256 Boolean functions on three inputs |
| Posterior identity (2) | 65,536 ordered pairs and 524,288 allocations |
| Parity cost versus vertex cover | All 1,098 labeled graphs on 2–5 vertices |
| Two-output counting bound | 74,496 linear target and local decoder combinations |
| All-column example | Every pair and the public code for $d=3,\ldots,10$ |
| Polynomial pair construction | All row pairs at $d=15,31,63$ |
| Coordinated interventions | All 32,768 displacements at $d=15$ |
| Raw broadcast encoders | 64 starts and edits per size at 15–255 outputs |
| Higher-order balance | Triples at $d=11,15$ and quadruples at $d=10$ |
| Greedy covering lemma | Every radius at lengths 2 through 10 |

### How the pieces fit the literature

Conditional prediction, Fourier resampling, submodular minimization, lossless coding and Hamming covering are established tools. Formula (2) is a relative entropy decomposition. Formula (3) applies a classical intersection theorem. The split conditional model has a close precedent in the literature on stochastic interaction [4]. Learning additive partitions of one function [14] asks a related question with a different approximation target.

Index coding typically supplies the side information in advance [9]. Here the designer also chooses the direct routing. In systematic linear query models [10] the access constraint is commonly stated per query. Transposing the linear matrix exchanges a row restriction with a column restriction. Multi-user distributed computing has independently connected sparse computation, covering codes and communication [11]. Its server architecture differs from one unrestricted central writer with bounded direct fan-out.

The main contribution pursued here is the combination of a matched family, an intervention certificate valid against nonlinear decoders, and sharp asymptotic rates for two resources on that family. These statements follow from the proofs in this note. The literature search establishes context and does not establish priority.

*Notes.* Entropy comparisons use floating-point arithmetic with a tolerance of $10^{-10}$. Bit counts, volumes, ranks and mask identities use integers. The larger numerical bounds are analytic evaluations. No trained-agent results are claimed.

<!-- page -->

<!-- part VII   /   SOURCES -->

## 15. Reading paths

### Dependence and prediction

**[1]** C. Garban and J. E. Steif. Noise Sensitivity of Boolean Functions and Percolation, Chapter IX. The spectral sample makes the resampling interpretation in §3 transparent.

**[2]** D. Slepian and J. K. Wolf (1973). Noiseless coding of correlated information sources. Decoder side information gives the private rate in §4.

**[3]** S. Watanabe (1960). Information Theoretical Analysis of Multivariate Correlation. The gap between joint entropy and the sum of the marginal entropies.

**[4]** N. Ay (2015). Information Geometry on Complexity and Stochastic Interaction. Decomposition of a conditional model into local components.

### Optimization

**[5]** S. Iwata, L. Fleischer and S. Fujishige. A Combinatorial, Strongly Polynomial-Time Algorithm for Minimizing Submodular Functions.

**[6]** J. Edmonds' polymatroid intersection theorem. See A. Toriello, A Brief Lecture on Submodular Functions, Theorem 5, for the min–max formula in (3).

**[7]** C. Chekuri and A. Ene. Submodular Cost Allocation Problem and Applications. Related convex relaxations for partitioning.

### Communication and codes

**[8]** J. Ravi and B. K. Dey. Broadcast Function Computation with Complementary Side Information.

**[9]** N. Lee, A. G. Dimakis and R. W. Heath Jr. Index Coding with Coded Side-Information.

**[10]** S. Natarajan Ramamoorthy and C. Rashtchian. Equivalence of Systematic Linear Data Structures and Matrix Rigidity.

**[11]** A. Khalesi and P. Elia. Multi-User Linearly-Separable Distributed Computing. See also K. K. K. Namboodiri et al., Fundamental Limits of Multi-User Distributed Computing of Linearly Separable Functions.

**[12]** Error Correction Zoo. Orthogonal arrays. Uniform projections and the dual distance of a linear code.

**[13]** Stanford EE376A. Information theory notes, §9.3. Rate–distortion for binary sources.

**[14]** A. Bogdanov and B. Wang. Learning and Testing Variable Partitions.

**[15]** W. Hoeffding (1963). Probability Inequalities for Sums of Bounded Random Variables.
