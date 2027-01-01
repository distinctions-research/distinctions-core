# Which parts of a repair history survive in the present?

**Lean → Common World XXI · 31 December 2026**  
For Recursion, Shared Past, Common World and System Theory

A line of repaired reports can be perfectly uniform and still encode every earlier error. The storage location matters. So does the choice of which states we count as different histories.

## Recovering a whole error sequence from a growing path

In *When Repair Extends the Path* (LVIII, pp. 29–33), a body has four binary coordinates $(a,b,c,v)$. Fix the incoming carrier $x$, the tip's auxiliary bit $y$ and the selected parity $m$. An incoming word $w$ continues precisely when

$$
w_a\oplus w_b=m\oplus x\oplus w_v,\qquad w_c=x\oplus y.
$$

There are two free bits. Choose the first report $i$ and the old error $e$. The unique word is

$$
w=(i,\ i\oplus e,\ x\oplus y,\ m\oplus x\oplus e).
$$

After the interaction the new tip has carrier $x$ and parity $m$. Its predecessor now holds $w_v$. Thus the reader recovers $e$ as $m\oplus x\oplus v_{\rm predecessor}$. With $m=x=0$, old errors $1,0,1$ become predecessor bits $1,0,1$ even though all three new parities are zero. Later attempts, including a failed one, leave these bits readable. The proof works for every finite admitted prefix. It takes the order of the list as input.

The capacity statement has a separate hypothesis. Suppose the usable output set occupies at most half of $D$ states, the map is injective for each input answer, and one reader can distinguish the answers on successful outputs. Their successful images are disjoint. The smaller class can therefore contain at most $D/4$ words. The construction reaches four for both answers when $D=16$, counting the displaced bit once. This is a bound on local words. A population's probability of continued growth also depends on how it supplies those words.

**Lean** · GrowingPath.lean — accepts, prescribe, downstream, old_errors, undo_grow, quarter, full_capacity.

## When can the next repair tell that two decisions were exchanged?

The three-symbol rule in *The Order of Two Repairs* gives a test with operational consequences. A verdict $a$ acts on the working trit by $T_a(h)=-h-a$ modulo three. After verdicts $a,b$ the state is $h+a-b$. Starting at zero, $1$ then $2$ leaves $2$, while $2$ then $1$ leaves $1$.

For an arbitrary finite sequence, exchange decisions at two positions and keep the other decisions fixed. The next answer with fixed external inputs changes **exactly when the two decisions differ and their positions have opposite parity**. Each intervening step reverses the sign of the difference. Subsequent steps are invertible and cannot erase it. With one intervening step, for example, the exchange has no effect. A reader can distinguish these alternatives under a controlled intervention without reconstructing the full order from one observation.

**Lean** · Chronology.lean — affine, swap, next_answer, recover_inputs. The additive table result reconstructs all entries from one row and the remaining first-column entries, given additivity.

## What changes when an idle site carries no private sign?

For *Which Way Does a Repair Point?*, fix a finite graph of possible contacts. Choose the active edges $A$. Neighbors on an active edge must have equal signs. Any pinned sites all have the same prescribed sign. Give the unpinned components independent binary choices.

Write $k(A)$ for the number of components without a pin and $i(A)$ for the number of unpinned isolated sites. There are two ways to count successful sign assignments,

$$
M(A)=2^{k(A)},\qquad U(A)=2^{k(A)-i(A)}.
$$

The marked model $M$ lets an idle site have two private states. The unmarked model $U$ gives it one. Multiply each count by $\lambda^{|A|}$ and normalize separately. For every nonnegative rational activity $\lambda$ and increasing event $F$,

$$
\Pr_U(F)\ \ge\ \Pr_M(F).
$$

The key comparison is $M(A)U(B)\le M(A\cap B)U(A\cup B)$. For a new edge, either its endpoints are forced equal in the smaller support and therefore also in the larger one, or a sign flip pairs the two possibilities on the smaller support. In the latter case imposing equality halves the marked count. It costs at most that factor in the larger unmarked support, where sites may also cease to be idle. Iterate over edges and apply the finite four-functions inequality. Lean checks the denominator-cleared version for every increasing natural-valued test.

A useful failure case fits on three vertices. On a two-edge path at unit activity with no pins, the four unmarked weights in order of empty, left, right and both are $1,2,2,2$. The two indicators have covariance

$$
\frac{2}{7}-\left(\frac47\right)^2=-\frac{2}{49}.
$$

Both edges together are still more likely than under the marked weights $8,4,4,2$, which give $1/9$. This is why the proof compares two laws directly. Positive association within the unmarked law would give the wrong sign. The example is checked separately with exact fractions.

**Lean** · Components.lean — multiplicity, unmarked_multiplicity, correlation. HistoryCount.lean — strip. FourFunctions.lean and ServiceComparison.lean — weights, comparison, normalizations.

## What could select a direction?

At fixed support an unpinned component and its sign reversal cancel in the signed current. For two distinct vertices with free boundary, counting an idle site as zero, their mean sign product equals the indicator that they are connected. A pair can therefore agree perfectly while each site has zero mean. With a positive boundary, the mean signed current on an edge is the probability that it is active and connects to a pin. This is an increasing event, so the same comparison applies.

**Lean** · DirectedCurrent.lean — imbalance, marked_flow, unmarked_flow, current_comparison.

**Open calculation for the branches.** In LVIII, changing a report and changing a carrier define different sets of active contacts. Check each separately. Can a shared register enforce sign agreement along those contacts, and can a subsequent interaction detect the common sign without a supplied pin? A long connected path alone cannot answer the second question. The finite cancellation result identifies exactly which symmetry a proposed reader must break or condition on. No infinite-volume ordering or physical arrow of time follows here.
