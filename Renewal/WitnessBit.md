# What a reader loses with the last witness bit

*The Last Witness Bit*, pp. 2–6, following Recursion LXVII. [WitnessBit.lean](WitnessBit.lean) uses Lean 4.19 and Std. It checks the finite algebra of the receipt and decoder. The map from the physical experiment to the finite hypotheses is described here.

## Why a whole bit can be stored only in a relation at this cost

At an even ring, group the black junctions in successive pairs. Each black junction contributes two disagreements with neighboring white junctions. Its own sign cancels in their XOR. The two banks therefore record the same parity of white signs, with opposite boundary terms on an open segment. The last terms cancel at closure. Theorems `path` and `conserved` check this for every finite ring of pairs. The Hamiltonian commutator and the choice of a physical logical encoding remain paper arguments.

Take a witness density matrix $\sigma$ with no accessible side information. A perfect test distinguishes it from $X_i\sigma X_i$ at every possible single hit $i$. Orthogonal supports have equal dimension $r$, so $2r\le d$ in dimension $d=2^n$. If $n-S(\sigma)\le1$, the entropy bound $S(\sigma)\le\log_2 r$ forces a flat spectrum of rank $d/2$.

The file proves a finite version of that last step by strict arithmetic–geometric mean. In `Spectrum.Ledger`, list the positive eigenvalues as $m_j/(dk)$ with $k>0$ integral. Give each $m_j$ exactly $m_j$ copies of the reciprocal charge $2kt/m_j$, choosing $t>0$ to clear denominators. Their arithmetic mean is at most $t$ because $2r\le d$. The one-bit budget is equivalent to the product being at least $t^{dk}$, by taking logarithms. Replacing a pair on opposite sides of $t$ by $t$ and the remaining mass increases the product strictly. The induction `Spectrum.arithmetic` proves the inequality and its equality case. Thus every $m_j=2k$.

### A second proof gives a quantitative stability bound

Put $A=dk\sigma$, $U=kI$, and $F_i A=X_i A X_i$. Flatten real and imaginary parts into separate integer coordinates by clearing denominators. Write $\|\cdot\|_2$ for the Hilbert–Schmidt norm. The flip permutes coordinates and fixes $U$. With $\langle A,U\rangle=\|U\|_2^2$, the file derives

$$
\|A+F_i A-2U\|_2^2
=2\left(\|A\|_2^2-2\|U\|_2^2+\langle A,F_iA\rangle\right).
$$

In particular the squared distance of the one-site partial trace from its tracial value is at most the parenthesized expression, in the same units. The two diagonal blocks of the left side each contain that difference. The rest contributes a nonnegative remainder. See `defect_identity` and `one_loss_stability`. The latter takes the partition of the coordinate list into the two paired diagonal blocks and the rest.

At the optimum the overlap vanishes and $\|A\|_2^2=2\|U\|_2^2$. Thus $F_i A=2U-A$ for each $i$. Every hit negates the centered matrix. The formula survives arbitrary sequences of hits, including repeats. For any nonempty list of distinct omitted sites, summing the paired diagonal entries at just the first site removes the entire centered term. The recurrence `discard` uses retained coordinates extended by zeros at omitted positions to give the partial trace. The theorem `last_bit` proves the resulting entry formula from the spectrum ledger, coordinate enumeration, normalization, spectral purity identity and zero overlaps. `any_loss` also works directly from the purity bound.

## Why a coherent decoder cannot improve on the best guess

For each witness state $s$, a decoder induces a channel $\Lambda_s$ on the job qubit. `Bell.Decoder` stores real matrix elements of $\Lambda_s(|i\rangle\langle j|)$ in common integer units. Trace preservation alone makes the four Bell-input overlaps with the target sum to one. Their nonnegativity is an input, as is affine dependence on the specified witness mixtures. These are consequences of the physical channel model. The Bell amplitudes used here are real.

Using the first overlap as the probability of guessing idle, and assigning every remaining outcome to flip, gives a binary test doing at least as well as the decoder. In the converse direction, `Bell.recover` builds the channel of measuring and applying the guessed correction. `Bell.upper` and `Bell.attain` check the two reductions, allowing a change of denominator by four. The score `fidelity` is scaled by four times the channel denominator and by the total prior weight.

For identical accessible states the optimum is the larger prior, by `Bell.blind` and `Bell.best_blind`. At a balanced date every proper subset gives overlap $1/2$, and the full perfect witness permits overlap one. `separable` verifies the equal mixture of the two product-sign projectors entry by entry. With independently hidden sites, conditional on knowing which sites are missing, `balanced` sums the exact binary tree of access possibilities. For per-site loss $q$ the expected optimum is

$$
\frac{1+(1-q)^n}{2}.
$$

## Proof boundary

The spectrum ledger and matrix identities are finite certificates. The code does not construct a spectral decomposition, derive orthogonality from a quantum measurement, or prove the logarithm conversion. The overlap calculations use necessary constraints on physical channels. Representation of affine effects by quantum measurements, complete positivity of the controlled correction, and passage to arbitrary complex entries use the written argument. The approximate von Neumann entropy bound still needs Fano, Holevo and subadditivity. `two_sided` checks only its algebra given these inputs. The packet dynamics, the existence of a balanced instant, and implementation of an autonomous decoder are separate issues.
