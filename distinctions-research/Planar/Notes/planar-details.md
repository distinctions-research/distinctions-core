# The first transition for an odd number of planar lines

*A reader’s companion to the Lean development*

When an odd number of lines must share two orthogonal directions, one direction gets an extra line. At what exponent does it become cheaper to move some lines away from those directions? A competitor with two repeated directions and one isolated line bounds that threshold. The proof works without a classification of the minimizers.

## Statement and normalization

Fix an integer $q\ge1$, let $m=2q+1$, and choose $m$ real unit vectors $v_i\in\mathbb R^2$, allowing repetition. For $p>0$ write

$$
 F_p=\sum_{i,j}|\langle v_i,v_j\rangle|^p,\qquad
 J_p=\sum_{i<j}|\langle v_i,v_j\rangle|^p,\qquad F_p=m+2J_p.
$$

The code uses $F_p$. Equation (1) of the cited preprint sums ordered off-diagonal terms, so its objective is $F_p-m$. The difference is constant on all admissible frames. Repeating one orthogonal direction $q$ times and the other $q+1$ times costs $B_q=q^2+(q+1)^2=(m^2+1)/2$ in $F_p$, or $q^2$ in $J_p$. Define

$$
 p_q=\sup\{r\in\mathbb R:\ F_p\ge B_q\text{ for every frame and every }0<p<r\}.
$$

Every summand is nonincreasing in $p$, and the repeated frame has the same cost throughout. Thus $p_q$ describes its first loss of optimality. Positive exponents give continuity even at zero overlaps. In particular, if a fixed frame strictly improves on $B_q$ at $p>0$, it still does so at some slightly smaller positive exponent, and $p_q<p$. The bounds below ensure $0<p_q<2$. At $p_q$ the repeated frame is optimal.

**Theorem.** For every $q\ge1$,

$$
 p_q<p_{q+1},\qquad
 \lim_{q\to\infty}p_q=2,\qquad
 \lim_{q\to\infty}(2q+1)(2-p_q)=\frac{1}{\ln 2}.
$$

The first two claims address Ben-Av, Chen, Goldberger, Kang and Okoudjou, Conjecture 3.3 in the preprint. The last specifies the leading coefficient. The theorem concerns real lines in dimension two and the first transition only.

**Idea of the strict inequality.** Suppose adding two lines failed to raise the threshold. At the larger size there would be a nontrivial tie with the repeated frame, at an exponent where the smaller repeated frame is still optimal. An entropy estimate forces this tie to split into one exceptional line and two equal groups. Deleting one line from each group saves, on average, strictly more than the drop in the benchmark. At least one smaller frame would therefore beat its benchmark.

Throughout, $\ell=\ln 2$. Finite decimals in inequalities denote exact rationals.

## 1. Double the angles and measure the deficit

For $v_i=(x_i,y_i)$, put $w_i=(x_i^2-y_i^2,2x_i y_i)$. A sign change of $v_i$ leaves $w_i$ unchanged. A common rotation of the $w_i$ gives coordinates $w_i=(a_i,b_i)$ along the principal axes of their second moment. Thus

$$
 a_i^2+b_i^2=1,\quad \sum_i a_i b_i=0,\quad
 t=\sum_i b_i^2\le m/2,\quad
 u_{ij}=w_i\cdot w_j=2\langle v_i,v_j\rangle^2-1.
$$

This rotation can be computed from a real symmetric $2\times2$ matrix. The code constructs it directly, including the case of equal eigenvalues. Write

$$
 S=\sum_i w_i=(S_1,S_2),\qquad
 \delta=1-\|S\|^2,\qquad
 z_{ij}=(1+u_{ij})/2,\qquad
 H=-\sum_{i,j}z_{ij}\ln z_{ij}.
$$

Take $0\ln0=0$. The identity $2F_2=m^2+\|S\|^2$ shows that $\delta$ measures twice the saving at exponent two. The exponential tangent gives $z^{p/2}\ge z+(2-p)(-z\ln z)/2$ for $z\ge0$, $p>0$. Hence

$$
 2(F_p-B_q)\ge (2-p)H-\delta. \tag{1}
$$

**Parity gives $\delta\le t$.** Consider $(\sum_i a_i)^2+\sum_i(1-a_i^2)$ on the cube $[-1,1]^m$. It is affine in each coordinate with the others fixed. Round successively to the endpoint that does not increase the value. The result is the square of an odd integer, at least one. Substituting $1-a_i^2=b_i^2$ proves the bound.

## 2. How entropy constrains the frame

For $-1\le u\le1$ and $z=(1+u)/2$, the supporting inequality is

$$
 -z\ln z\ \ge\
 (1-u^2)\left[\frac{\ell}{2}-\frac{1-\ell}{2}u+
                  \left(\frac34-\ell\right)u^2\right]. \tag{2}
$$

At $-1$ both sides vanish. Else the difference divided by $z$ is

$$
 f(u)=u-(5/2-3\ell)u^2+(3/2-2\ell)u^3-\ln(1+u).
$$

It vanishes at $0,1$, with derivative

$$
 f'(u)=\frac{u(1-u)}{1+u}\left[6\ell-4-(9/2-6\ell)u\right].
$$

The bracket decreases and is positive at zero. On $(-1,0)$ the function decreases to zero. On $[0,1]$ the derivative can only change from positive to negative in the interior. Both endpoint values are zero, proving (2).

Let $A,B,W$ be the ordered sums of $1-u^2,\ u(1-u^2),\ u^2(1-u^2)$, respectively. The following estimates explain why a near-winning frame has little freedom.

1. **Second moment.** Expanding gives $\sum u^2=(m-t)^2+t^2$, so $A=2t(m-t)$. The code calls $A$ the spread. Its definition from the original pairwise overlaps makes continuity immediate, even if the principal axes change discontinuously.

2. **Third moment.** Assume $\|S\|\le1$. Write $P=\sum a_i^3,\ Q=\sum a_i^2b_i,\ R=\sum a_i b_i^2,\ T=\sum b_i^3$. Then $S=(P+R,Q+T)$ and $\sum u^3=P^2+3Q^2+3R^2+T^2$. Subtracting $3\|S\|^2/4$ from this last sum gives $((P-3R)^2+(T-3Q)^2)/4$. Thus $B\le1/4$. Also $B\le2S\cdot(R,T)\le2t$, since $(R,T)=\sum b_i^2w_i$. Together $B\le2\min(t,1/8)$.

3. **Fourth moment.** Put $C=\sum a_i^2b_i^2$, $d=\sum a_i b_i^3$ and $z_*=\min_i a_i^2$. Then $\sum a_i^3b_i=-d$ and $d^2\le C(t-C)$ by Cauchy–Schwarz. Expansion gives
   $$
   \sum u^4=(m-t-C)^2+8d^2+6C^2+(t-C)^2.
   $$
   Therefore $W\ge2(m-4t)C$. When $4t\le m$, this gives $W\ge2(m-4t)z_*t$.

Combining these bounds with (2) gives, whenever $\|S\|\le1$,

$$
 H\ge \ell t(m-t)-(1-\ell)\min(t,1/8)+(3/4-\ell)W.
 \tag{3}
$$

Since $W\ge0$, a useful weaker form is $H\ge t[\ell(m-t)-(1-\ell)]$.

## 3. Two finite bounds give the precise rate

The following estimates hold for every $m=2q+1\ge3$, with $s=m-1=2q$.

$$
 \boxed{\quad
 \frac{1}{2\ln s+(s-1)\ell+1}<2-p_q
 \ \le\ \frac{1}{m\ell-1}.
 \quad} \tag{4}
$$

**Entropy side.** For $0<p\le 2-1/(m\ell-1)$, (1) already suffices when $\delta\le0$. Otherwise (3) applies. For $t\le1$, its weaker form gives $H\ge t(m\ell-1)\ge\delta(m\ell-1)$. For $1\le t\le m/2$, the difference between that weaker lower bound and $m\ell-1$ is $(t-1)[\ell(m-t)-1]\ge0$ since $m\ge3$. Use $\delta\le1$ and (1) to finish.

**Comparison side.** For a parameter $0<x<1$, take a singleton $(1,0)$ and $q$ copies each of $(b,\pm\sqrt{1-b^2})$, where $b=\sqrt{(1-x)/2}$. Direct counting gives

$$
 F_p=2q^2+1+2q^2 x^p+4q b^p.
 \tag{5}
$$

Choose $x=1/s$, $K=2\ln s+(s-1)\ell+1$, $p=2-1/K$. For $x\le v\le1$ the exponential tangent applied to $v^{1/K}$ gives

$$
 v^p\le v^2\left(1+\frac{-\ln v}{K-\ln s}\right).
$$

Here $x\le b$, because $s\ge2$. The inequality $\ln(s/(s-1))<1/(s-1)$ yields $-2(s-1)\ln b<(s-1)\ell+1$. Consequently

$$
 s^2x^p+4s b^p
 \le 1+2(s-1)+\frac{\ln s-2(s-1)\ln b}{K-\ln s}<2s.
$$

By (5) this is a strict improvement, so $p_q<p$. This proves (4). Multiplying by $m$ and taking limits gives the leading coefficient $1/\ell$, since $(\ln s)/s\to0$. In particular $p_q\to2$. A shorter independent route to this last limit, using the weaker lower bound $2-4/m$, is also included in `Limit.lean`.

## 4. A comparison tailored to the preceding size

For the first step the equiangular triple has $J_p=3\cdot 2^{-p}$, which is less than one at $p=159/100$ by $3^{100}<2^{159}$. From (4) at size five,

$$
 p_1<159/100\le p_2.
$$

Now fix $q\ge3$ and again let $m=2q+1$. Use the following two choices of $k$.

$$
 k=\begin{cases}
 23/5 & m=7,\\
 .797(m-1) & m\ge9 .
 \end{cases}
 \qquad P_*=2-1/k.
 \tag{6}
$$

**Claim.** $p_{q-1}<P_*$. Apply (5) with $q-1$ copies in each group and $x=1/(m-1)$. Since $2(q-1)x=1-2x$, the required strict improvement reduces to

$$
 (1-2x)x(1/x)^{1/k}
 +2(1-x)\left(\frac2{1-x}\right)^{1/(2k)}<2.
 \tag{7}
$$

When $m=7$, the two powers are less than $3/2$ and $11/10$, respectively. Raise to powers 23 and 46 to verify $(3/2)^{23}>6^5$ and $(11/10)^{46}>(12/5)^5$. Substituting the strict upper bounds into the left side of (7) gives exactly two.

For $m\ge9$, put $g=.797$, so $1/k=x/g$ and $0<x\le1/8$. Let

$$
 a=1/12+1.485x,\qquad b=.6932+.3068x-x^2/2,\qquad
 P=2g-a,\quad Q=4g(1-x)-xb.
$$

These letters are local to the comparison. The logarithm tangent at 12 gives $x\ln(1/x)\le a$. Also $-(1-x)\ln(1-x)\le x-x^2/2$, which gives $(1-x)\ln(2/(1-x))\le b$. The logarithm bounds $\ln12\le2.485,\ \ln2\le.6932$ follow from the exponential series through degrees 10 and 7. The two exponent bounds $a/g$ and $xb/[2g(1-x)]$ lie in $[0,1]$. Thus $P,Q>0$ and $e^v\le1+2v/(2-v)$ bounds the powers in (7) by $1+2a/P$ and $1+2xb/Q$.

After substitution, multiply the difference from two by $(1-2x)PQ/x>0$. It suffices that

$$
 U=(-1+4x^2)PQ+2(1-2x)^2aQ+4(1-2x)(1-x)bP<0.
$$

For an exact check, its coefficients in increasing degree are

$$
 \left(-\frac{44951}{468750},\frac{615873}{250000},-\frac{153375331}{7500000},
 \frac{376084433}{7500000},-\frac{143142193}{3750000},
 \frac{574603}{375000},\frac{297}{100}\right).
$$

The last three terms sum to a nonpositive quantity for $0\le x\le1/8$. The first four are bounded coefficientwise by $V=-.095+2.47x-20.4x^2+50.2x^3$. This cubic is concave on the interval. At $x=.09$ its value is $-.0013442$ and its slope is $.01786$. Its tangent there reaches at most $-.0007191$ on the interval. This proves (7).

## 5. Keep strict improvements away from zero spread

Consider any frame at size $m\ge7$ and $0<p<P_*$ with $F_p\le B_q$. Assume either a strict improvement or positive spread $A$. By (1), $(2-p)H\le\delta$ and $\|S\|\le1$. We have $t>0$, since a strict improvement implies $\delta>0$, and positive spread implies $2t(m-t)>0$. Now (3) gives $H>0$. Hence

$$
 H<k\delta,\qquad \delta\le\min(1,t).
 \tag{8}
$$

Choose an index $i_*$ minimizing $|a_i|$, let $c=|a_{i_*}|$ and $z_*=c^2\ge1-t$. Using $.693<\ell<.6932$, (3) gives

$$
\begin{aligned}
 H&\ge .693t(m-t)-.307/8,\\
 H&\ge .693t(m-t)-.307\min(t,1/8)+.113t(m-4t)z_*
 &&\text{if }t<6/5.
\end{aligned}\tag{9}
$$

**Excluding small spread.** If $0<t\le1/100$, then $z_*\ge.99$. Dividing the second bound in (9) by $t$ gives at least

$$
 .693(m-.01)-.307+.113(m-.04)\cdot.99\ \ge\ k.
$$

The last inequality follows by inserting the two cases in (6). This contradicts (8), so $t>1/100$. In particular $A=2t(m-t)\ge1/100$.

**The compactness step.** Suppose $p_q\le p_{q-1}$. By (7), $p_q<P_*$. The supremum definition and endpoint optimality give strict improvements at exponents arbitrarily close to $p_q$ from the right, still below $P_*$. All have $A\ge1/100$. Compactness of the frame space and continuity of energy and spread give a limiting frame at $p_q$ with $F_{p_q}\le B_q$ and $A\ge1/100$. The energy must equal $B_q$. This proves the existence of the needed nontrivial tie under the contradiction hypothesis. Lean uses the equivalent fact that the exponent projection of a compact set is closed.

## 6. Concentration of the tie

Fix this tying frame and put $p=p_q$. First $t<6/5$. Otherwise the first bound in (9), increasing up to $m/2$, already exceeds $k$ at $6/5$. Its margin there is $.184905$ for $m=7$, and $.072105+.0346(m-9)$ for $m\ge9$, contradicting (8).

Set $e=.16-.073z_*$. We claim

$$
 \delta>t[1-e\min(t,1)]. \tag{10}
$$

To prove this compare the second bound in (9), divided by $t$, with $k[1-e\min(t,1)]$.

* If $1\le t<6/5$, use $t\le6/5$ in the two decreasing linear terms and $\min(t,1/8)/t\le1/8$. The difference is bounded below by an affine function of $z_*$. Its endpoint values at $0,1$ are $.117025,.029825$ for $m=7$. For $m\ge9$ they are $.011185+.02352(m-9)$ and $.020337+.078339(m-9)$.
* If $0<t\le1$, use $\min(t,1/8)\le t(9/8-t)$. For $t\ge1/8$ this reduces to $(t-1/8)(1-t)\ge0$. The coefficient of $z_*$ in the difference is at least $.113(m-4)-.073k>0$. Insert $z_*\ge1-t$. The resulting lower bound is $\alpha t^2+\beta t+\gamma$, where
  $$
  \alpha=.452+.073k,\quad
  \beta=.087k-.113m-.838,\quad
  \gamma=.806m-k-.345375.
  $$
  We have $\alpha>0$. For $m=7$, $4\alpha\gamma-\beta^2=.68525526$. For $m\ge9$ and $y=m-9$, the same expression exceeds $.263+.043y+.00018y^2$.

In either case $H>kt[1-e\min(t,1)]$. Equation (8) gives (10).

## 7. The exceptional point and the two groups

Set aside $X=w_{i_*}$, with transverse coordinate $u=b_{i_*}$ and $c^2+u^2=1$. Write $L=1+c$, $D=\sum_{i\ne i_*}(1-|a_i|)$, and $d=12/5$. Two basic bounds are

$$
 LD\le t-u^2,\qquad c-D\le|S_1|.
$$

The first follows from $(1+|a_i|)(1-|a_i|)=b_i^2$. For the second, round all axial entries to their signs, assigning $+1$ to zero. The sum changes by at most $1-c+D$, and ends at an odd integer. We will show

$$
 |S_1|+c+D<2,\qquad dD<(S_2-u)^2. \tag{11}
$$

The first inequality forces the rounded sum *off* $X$ to vanish. It is an even integer of absolute value at most $|S_1|+c+D$, so there are $q$ signs of each kind.

From (10), $\|S\|^2<1-.84t$, whence $|S_1|<1-.42t$. We also need the scalar bound

$$
 e(1+L^2+dL)<1.
$$

Its left side is the concave polynomial $.704+.704c-.1612c^2-.3212c^3-.073c^4$ on $[0,1]$. The tangent at $.65$ has value $.99225249375$ there and slope $.0071285$, giving an upper bound of $.99474746875$.

**Case $t<L$.** We have $L|S_1|\ge L-t>0$. Squaring and subtracting from (10) gives

$$
 U+tR<t e L^2\min(t,1),\qquad
 U=L^2S_2^2,\quad R=t-u^2.
$$

The factor $t$ in front of $R$ matters. For $t\le1$ divide by $t$ and use $U/t\ge U$. For $t\ge1$ use $tR\ge R$. In either case $U+R<t eL^2$. Hence $D<t eL\le.32t$, which proves the first inequality in (11).

If $(S_2-u)^2\le dD$, then $L(S_2-u)^2\le dR$. Weighted Cauchy–Schwarz gives $L^2u^2\le(1+dL)(U+R)$. Add $L^2R$ to get

$$
 L^2t\le(1+dL+L^2)(U+R)<(1+dL+L^2)t eL^2<tL^2,
$$

a contradiction.

**Case $t\ge L$.** Now $c<.2$, $u^2>.96$ and $D\le t-u^2<.24$, proving the first part of (11). For the second, $(u-2S_2)^2\ge0$ gives

$$
 (S_2-u)^2\ge u^2/2-S_2^2>u^2/2+.84t-1.
$$

The difference $L(u^2/2+.84t-1)-d(t-u^2)$ decreases with $t$. At $t=6/5$ it is $.028+.508c-2.9c^2-.5c^3$, a concave polynomial positive at both endpoints of $[0,.2]$. This completes (11).

## 8. Delete two lines

Here each unordered edge is counted once. Call the two group sums of doubled vectors $A_+,A_-$ and set $R=A_++A_-=S-X$. By (11), $\|R\|^2>dD$. Let $M$ be the total loss from unit overlap cost within the two groups, and $C_0$ the total cross-group cost. The three kinds of edges have costs

| Edges | Total cost | Fraction removed on average |
|---|---:|---:|
| Within either group | $q(q-1)-M$ | $2/q$ |
| Between groups | $C_0$ | $2/q-1/q^2$ |
| Incident to $X$ | $q+M-C_0$ | $1/q$ |

The last total uses the tie $J_p=q^2$. Because $p\le2$, every edge costs at least its squared overlap. Summing this bound over all edges away from $X$, then just within the groups, gives

$$
 C_0-M\ge\|R\|^2/4,\qquad
 M\le\frac{2q^2-\|A_+\|^2-\|A_-\|^2}{4}
 \le qD/2-\|R\|^2/8.
$$

For the last inequality write $A_\pm=\pm q(1,0)+r_\pm$. Then $(r_-)_1-(r_+)_1=D$, and $\|r_+\|^2+\|r_-\|^2\ge\|R\|^2/2$. Therefore

$$
 (q-1)(C_0-M)-M
 \ge\frac{2q-1}{8}\|R\|^2-\frac q2D>0
$$

because $d=12/5\ge4q/(2q-1)$ for $q\ge3$.

Keep $X$ and delete one uniformly chosen member of each group independently. Counting over all $q^2$ choices gives the removal fractions in the table. The average saving is

$$
 2q-1+\frac{(q-1)(C_0-M)-M}{q^2}>2q-1.
$$

Some deletion therefore leaves $J_p<q^2-(2q-1)=(q-1)^2$. This contradicts optimality at size $m-2$ because $p=p_q\le p_{q-1}$, including equality at the endpoint. Together with the three-to-five comparison, this proves strict increase at every odd size.

## Lean map

Names below are in the `Distinctions` namespace. Start with `Basic.lean` to check the energy convention and `Conjecture.lean` to see the final statements.

| Part of the argument | Files and principal declarations |
|---|---|
| Definitions, comparison and continuity | `Basic.lean` · `E`, `Optimal`, `critical`. `Upper.lean` · `repeated_attains`, `critical_lt_of_better` |
| Coordinates and parity | `Axes.lean` · `principal_axes`. `Parity.lean` · `odd_projection` |
| Entropy | `Entropy.lean` · `rpow_tangent`, `entropy_scalar`. `EntropyFrame.lean` · `entropy_upper`, `entropy_lower` |
| Moment sums | `Moments.lean` · `second_moment`, `third_moment`, `fourth_moment`. `Estimates.lean` · `entropy_linear`, `entropy_estimates` |
| Finite bounds and limits | `Five.lean` · `critical_entropy_lower`, `critical_two_ge`. `QuantUpper.lean` · `symmetric_configuration`. `SharpUpper.lean` · `critical_log_bound`. `Rate.lean` · `critical_first_order`. `Limit.lean` · `critical_tendsto_two` |
| Previous-size competitor | `Comparison.lean` · `comparison_seven_powers`, `comparison_combined`. `Previous.lean` · `critical_previous_bound`, `critical_one_lt` |
| Compactness and concentration | `Small.lean` · `small_excluded`. `CompactTie.lean` · `optimal_critical`, `compact_tie`. `Concentration.lean` · `Regime`, `tie_concentration` |
| Geometry of the split | `Transverse.lean` · `corrected_spread`, `transverse_gap`. `SplitSigns.lean` · `abs_ge_deficit`, `split_equiv` |
| Deletion | `Deletion.lean` · `deletion_gain`, `deletion_from_edges`. `DeletePair.lean` · `deletion_suboptimal`. `DeleteConcentrated.lean` · `delete_concentrated` |
| Assembly | `Winners.lean` · `winner_bounds`, `critical_step`. `Conjecture.lean` · `critical_strictMono`, `ben_av_conjecture_3_3` |

The Lean statements concern ordered energy, arbitrary real coordinates satisfying the unit equations, and $q\ge1$. Classification of the tying minimizer, later transitions and extensions to higher dimensions are separate questions.
