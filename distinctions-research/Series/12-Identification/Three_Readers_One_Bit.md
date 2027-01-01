<!-- part INDEX CODING    /    PRIVATE MEMORY -->

# What should three readers remember?

Three readers each hold two bits, one for each of the other readers. At time zero the sender sees everything and can post a public message. Each reader keeps a single private bit of its choice. At time one each must recover both bits addressed to it, with access to public history and to that one retained bit.

**Keeping the XOR of the two observations permits a four-bit broadcast. Keeping one fixed raw observation per reader requires at least five bits.** We give the protocol first and then prove an exact finite formula for arbitrary job multiplicities and storage budgets in this model.

### A four-bit solution

Write $x_{ij}$ for the bit wanted by $i$ and initially held by $j$. For each $i$ the sender posts the sum of the two bits wanted by $i$. Also choose one reference bit $r_i$ from each of these three rows of demands and post $r_1+r_2+r_3$. All sums are binary.

Reader $j$ retains the sum of the two bits in its column. Using the public row sums it can convert that memory into $\sum_{i\ne j}r_i$. The last public bit gives $r_j$, and the row sum gives the other requested bit. The reader can compute its memory even before seeing the broadcast.

### Why retaining a raw bit costs more

At a fixed message each demand row must be a function of the one selected bit in another row. Direct each row to its selected source row. A functional graph on three vertices without loops has just one directed cycle. Specifying one selected bit on it determines all rows. Thus each message covers at most two inputs, requiring at least five broadcast bits. A reciprocal pair and four individual transmissions attain five.

*Notes.* Raw selection here is fixed in advance. If selection itself may depend on the observed values, it can implement other Boolean functions. All answers in this note are required at the second tick.

<!-- page -->

## 1. The exact finite formula

Let $c_{ij}$ count the bits wanted by $i$ and held by $j$, with $i\ne j$, and $s_i$ the state budget of reader $i$ in bits. Put $N=\sum c_{ij}$. All counts and budgets are nonnegative integers. Define six nonnegative packing variables.

| Variable | Private job bits consumed | State used | Saving |
|---|---|---|---:|
| $p_{ij}$, one per unordered pair | One each way | One at each end | 1 |
| $a_+$ | One on $12,23,31$ | One each | 1 |
| $a_-$ | One on $21,32,13$ | One each | 1 |
| $b$ | One in every direction | One each | 2 |

The first three types are cycles. A directed cycle saves one bit by broadcasting successive differences and retaining one observed bit per participating reader. The final line uses the page-one protocol.

**Theorem.** The minimum public length for arbitrary nonlinear encoding and memory is exactly $N$ minus the optimum of the following linear program. It always has an integral optimal vertex.

$$
\begin{aligned}
\max\quad &p_{12}+p_{23}+p_{13}+a_++a_-+2b\\
p_{\{i,j\}}+a_{\operatorname{dir}(ij)}+b&\le c_{ij}\qquad(i\ne j),\\
\sum_{j\ne i}p_{\{i,j\}}+a_++a_-+b&\le s_i\qquad(i=1,2,3).
\end{aligned}
$$

Here $\operatorname{dir}(ij)$ chooses the directed triangle containing $ij$. The pair notation is unordered. At unit capacities the state constraints limit fractional cycle packing to $3/2$, attained by taking half of each pair. One use of $b$ gives two. The proof below shows that no coding strategy saves more.

<!-- page -->

## 2. Why six events are enough

Make one early and one late vertex per reader. Each state bit gives an arc from its early event to its late event. Each job gives an arc from its requester's late event to its owner's early event. This is the fixed-time graph in *When deadlines defeat cycle packing*, §2.2.

At a fixed transcript, the early vertex computes its outgoing memory from its incoming private inputs, and the late vertex computes its outgoing answers from its incoming memory. Different successful inputs give different full arc assignments since job bits are included. Thus the six-reader entropy upper bound from *Six readers need groups of nine* applies to every fiber. No fictitious independence of the memory bits is assumed.

Simple cycles alternate jobs and storage. They are precisely the reciprocal pairs and the two triangles in §1 after suppressing the storage steps. There are only nine possible directed arcs. A copy of the nine-edge graph $B$ must use all of them. Conversely these arcs are $B$ itself. In the numbering of that paper set the early-late pairs to $(5,0),(1,3),(2,4)$. Therefore its unrestricted packing gives exactly the objective and constraints of §1. This proves the upper bound on saving.

### The optimum value is an integer

For this support the packing value is the minimum backward capacity over orders. To see this, choose a minimizing order and use its cone decomposition in §3 of the six-reader paper. No exceptional ray with eleven edges can receive positive weight in a nonnegative decomposition supported on at most nine edges. The ordinary rays attain their order bound. The minimum backward sum is integral at integer data.

An integral optimum value alone does not supply an integral packing. The next page gives the extra argument. In particular the theorem is a finite formula with no block repetition.

<!-- page -->

## 3. Ten exceptional submatrices

Let $A$ be the nine by six constraint matrix. At a vertex of the program, take the columns corresponding to positive variables. Tight rows restricted to those columns must span. Select a nonsingular square submatrix of that size giving the solution on the support.

All square minors have absolute value at most two. Here are the full counts, including singular choices. The verification in bridge8.py uses the integer determinant expansion.

| Size | Zero | Unit magnitude | Magnitude two |
|---:|---:|---:|---:|
| 2 | 282 | 258 | 0 |
| 3 | 882 | 794 | 4 |
| 4 | 855 | 1029 | 6 |
| 5 | 351 | 405 | 0 |
| 6 | 84 | 0 | 0 |

For each of the ten exceptional submatrices the nullspace modulo two consists of zero and the all-ones vector. In the size-three cases the selected columns all have objective weight one. In size four the weights are $1,1,1,2$ in some order.

Consequently a nonintegral vertex has all its positive variables equal to odd multiples of $1/2$. Indeed twice the solution is integral by the determinant formula, and reducing it modulo two gives a nonzero kernel vector. Its objective has fractional part $1/2$ since the selected weights sum to an odd number. Such a vertex cannot maximize the program by §2. An optimal vertex exists by boundedness. Using the integral groups from that vertex proves achievability.

### What this reduction transfers

The storage problem works here because the static code can be implemented in event order. All input bits are released together, the sender posts the whole transcript immediately, and the only edges carrying state advance in time. The sharp threshold concerns storage between two fixed ticks. Moving answer time forward or allowing a reader to consult an earlier output changes the model.

*Notes.* The matrix has nonintegral vertices. The conclusion concerns optimal vertices for the displayed objective. The direct protocol is checked on all 64 inputs.
