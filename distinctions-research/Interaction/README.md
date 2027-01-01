# The geometry of possible interactions

A packet sent at the crossing travels at about 0.735 in the [lab’s opening example](experiments/README.md). Change only its momentum and a packet can travel at 1.093. A speed estimate based on that crossing misses the faster route by a wide margin.

The paper asks when one speed really does set the limit. The most precise answer is Theorem 8 in §49. It applies to the **three-path** medium of §41. The opening example uses two paths.

[Read the 53-page paper](Geometry.pdf) · [Reproduce nine calculations](experiments/README.md) · [Compare measurement models](../research/inverse-measurements.md)

## The earliest arrival

Fix two open regions on a smooth torus, one for launch and one for reception. Let $D>0$ be their distance in the optical geometry and $T$ the deadline. On a lattice of mesh $h$, project onto the launch region with $P_E$ and onto the receiver with $P_F$. For the one-particle Hamiltonian $H_h$, the paper obtains

$$
\lim_{h\downarrow0}\ \sup_{0\le t\le T}
\left\|P_F e^{-itH_h/h} P_E\right\|=
\begin{cases}
0 & T<D,\\
1 & T>D.
\end{cases}
$$

Before the optical travel time, even the best launch has vanishing transfer in the limit. The upper bound survives the allowed on-site controls, whose schedule carries no information between sites. After the travel time, a suitably prepared packet can approach perfect transfer in free flight. Preparing that packet may depend on the mesh and its cost is outside the estimate.

The two cases leave equality $T=D$ undecided. The estimate also allows small early signals at finite mesh. Several mobile particles would require a new argument.

## Read by question

| Measurement | Paper sections | Assumption to check first |
|---|---|---|
| A dimension from packing | 5–14 | The test takes the worst case over small constant Hermitian perturbations. |
| Local geometry from capture rates | 19–26, 35–39 | The detector keeps destination labels, has matched capture rates and starts with a blank record. |
| A clock rate from travel times | 27–34, 48 | The proposed clock prediction adds vacuum dynamics. |
| A bound on every packet | 40–50 | Hopping is finite range and the one-particle model has a smooth spatial limit. |

### Would a private machine change the front?

Suppose each address also holds stationary memory, storage channels and a controller. One mobile token moves between addresses. Hopping on live slots acts as the identity on the local apparatus and is the only intersite interaction. Private operations preserve the token and commute with the spatial weight in the speed estimate.

A possible proof cuts the hopping near each end and expands the change in the reading once at each cut. This leaves two endpoint coupling norms and a transition between the boundary regions. An exponential estimate for that transition below the travel time would survive the quadratic time factor from the two expansions. **Open step.** Prove the estimate uniformly for both cut evolutions over the allowed private operations.

## Two subsequent arguments to test

The following calculations came after the paper. From the repository root, run `python3 -B Interaction/coefficients.py` for [exact rational checks](coefficients.py) of nine interference examples and the curvature coefficients. Both arguments require physical and geometric inputs beyond those checks.

### Can static readings recover a complex generator?

Intensities lose phase. A known change at one address can make that phase appear as an interference term.

Attach an identical private half-line to each address. In hopping units set $B=H/g$ with $\lVert B\rVert<1$ and $R(z)=(I-zB)^{-1}$. Record destination and spectral channel at a fixed nonreal point $z$. A real shift $b$ at pivot $p$ changes $R_{ji}$ by $t_bR_{jp}R_{pi}$, where $t_b=bz/(1-bzR_{pp})$.

1. Assume the original intensities and the complex diagonal are known. Subtract the baseline and squared increment from the shifted intensity. What remains is $2\operatorname{Re}(t_bR_{jp}R_{pi}\overline{R_{ji}})$.
2. Use two shifts whose $t_b$ values are independent over the reals. Their two readings give the real and imaginary parts of the same triple product.
3. In each connected component choose a pivot with no zero off-diagonal entry in its row or column. Set the site phases so that $R_{ip}$ is positive for $i\ne p$. Taking $j=i$ fixes the reverse entries. The other triple products recover the remaining entries, including zeros. Inversion gives $B$ up to site phases.

This suggests **three settings per source**, the original and two shifts. For $n$ addresses the proposed filter uses $n+1$ channels. With $U_c$ the Chebyshev polynomial of the second kind, take

$$
f_c(e)=\frac{1+U_c(e/2)/(c+1)}{2n}
\quad(1\le c\le n),\qquad f_0=1-\sum_{c=1}^n f_c.
$$

The unresolved steps include recovering an intensity at the chosen point from finite moments, finding a common pivot and controlling noise. The absolute hopping scale remains unmeasured.

### Which part of curvature survives a repair cost?

Choose three independent uniform events in a small causal interval of duration $\ell$. Charge one if a designated pair is incomparable. Add one for each event strictly before both others or strictly after both. Let $P$ be the comparability probability of the pair and $Q$ the probability that one specified event precedes both others.

There are three choices of event and two time directions. When past and future terms agree to the order considered, the expected charge is $1-P+6Q$. Using the four-dimensional small-interval coefficients for scalar curvature $R$ and directional curvature $U=\mathrm{Ric}(u,u)$ gives

$$
P=\tfrac1{10}\left[1+\ell^2(2R/315-2U/105)\right]+o(\ell^2),\qquad
Q=\tfrac1{105}\left[1+\ell^2(R/105-U/30)\right]+o(\ell^2).
$$

The coefficients of $\ell^2 U$ in $-P$ and $6Q$ are $1/525$ and $-1/525$. They cancel, leaving $67/70-\ell^2 R/11025+o(\ell^2)$. To test whether this cancellation is special to four dimensions, use the proposed ratios of directional slopes, $r_3=99/64$, $r_4=1$, $r_5=663/1024$ and

$$
\frac{r_{n+2}}{r_n}=\frac{3(3n+4)(3n+8)}{16(2n+3)(2n+5)}.
$$

The denominator exceeds the numerator by $37n^2+148n+144$. Thus both parity subsequences decrease and only dimension four cancels the term for integers $n\ge3$, conditional on these inputs. The calculation builds on small causal diamond methods of Roy, Sinha and Surya. Unequal charges or counting only immediate receipts change the model. A physical law converting service costs into an action remains open.

[Problem ledger](../maps/PROBLEMS.md) · [Collection guide](../Guide/README.md)
