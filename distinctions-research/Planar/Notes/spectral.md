# Abrupt and gradual loss of a binary optimum

*Analytic research note, 16 December 2026. This argument is separate from the machine-checked planar theorem. The new claims here are proposed for independent review. No priority claim is intended.*

The power on a pairwise loss controls when it pays to distinguish objects using more than one bit. The geometry of a fixed set of requests has a further consequence. In one regime a winning configuration must depart a finite distance from every optimal binary solution. In another regime the first gain is exponentially small, with a rate determined by two graph Laplacians. This gives a testable distinction between a new optimum and a detectable training signal.

## 1. One ratio at an optimal assignment

Consider a connected simple graph with positive edge weights and at least one inconsistent cycle. Discard zero-weight edges and treat connected components separately if necessary. Edge $e=ij$ requests agreement if $\sigma_e=1$ and opposition if $\sigma_e=-1$. Let $B$ be the smallest weight of unsatisfied requests under binary signs $s_i$, and choose an optimal assignment. In dimension $n\ge2$ define

$$
G(p)= B-\min_{\|x_i\|=1}\sum_{e=ij} w_e\left\|\frac{x_i-\sigma_e x_j}{2}\right\|^p,
\qquad p_* = \sup\{p>0:G(p)=0\}.
$$

The gain $G$ is nonnegative, continuous and nondecreasing. Rotate the signs out of the chosen assignment by setting $y_i=s_i x_i$. Write $C$ for the edges satisfied by the assignment, $U$ for those it violates, and $d_e=\|y_i-y_j\|/2$. The gain at a particular configuration is exactly

$$
g_p(y)=\sum_{e\in U}w_e[1-(1-d_e^2)^{p/2}]
           -\sum_{e\in C}w_e d_e^p. \tag{1}
$$

The graph on $C$ is connected. Otherwise flipping one of its components fixes every edge crossing the component boundary, strictly improving the binary cost. For a scalar vertex function $f$ put $Q_A(f)=\sum_{ij\in A}w_{ij}(f_i-f_j)^2$. Define

$$
\lambda=\max_{f\text{ nonconstant}}\frac{Q_U(f)}{Q_C(f)}.
$$

This positive finite number is the largest generalized eigenvalue on the space orthogonal to constants. The inequality $Q_U\le\lambda Q_C$ holds for vector-valued functions too, by summing coordinates. With $S=\sum_C w_e d_e^2$ and $T=\sum_U w_e d_e^2$, this says $T\le\lambda S$.

The condition $\lambda\le1$ is the usual positive-semidefinite signed Laplacian test for a binary optimum at exponent two. Compare Hong, Lee and Wei, *Optimal Solutions and Ranks in the Max-Cut SDP*. Below we derive what happens on either side of two directly from (1).

## 2. A finite jump or a threshold at two

**Claim.** If $\lambda>1$, then $1<p_*<2$. At $p_*$ a nonbinary minimizer ties the binary optimum. Relative to **each** optimal assignment, every such minimizer has

$$
\max_{e\in C} d_e\ \ge\ \lambda^{-1/(2-p_*)}, \tag{2}
$$

using that assignment's own $C,\lambda$. If $\lambda\le1$, then $p_*=2$. The comparison with one therefore has the same answer for every optimal assignment.

**Proof.** At two, $g_2=T-S$. For $\lambda>1$ take a maximizing scalar $f$ and set $y_i=(\cos(tf_i),\sin(tf_i),0,\ldots)$. Then $g_2=t^2(Q_U(f)-Q_C(f))/4+O(t^4)>0$ for small positive $t$. For $\lambda\le1$ the inequality $T\le S$ makes every gain nonpositive at two. At every fixed $p>2$ the same perturbation with $Q_U(f)>0$ has positive gain of order $t^2$ and a cost on $C$ of order $t^p$. This proves the threshold claim except for strictness at one.

For $0<p<2$, the saving on $U$ is at most $T$, and with $D=\max_C d_e>0$ the cost on $C$ is at least $D^{p-2}S$. Thus $g_p\ge0$ implies $D^{p-2}\le\lambda$ whenever $S>0$. This proves (2) at a nonbinary tie and bounds all strict winners in a neighborhood of any subquadratic transition.

At one, hyperplane rounding gives an expected binary loss no larger than the vector loss. The inequality is strict for any edge with an intermediate angle, since $\theta/\pi<\sin(\theta/2)$ for $0<\theta<\pi$. See Goemans and Williamson, Lemma 3.4 for the rounding probability. Hence all optimizers at one are collinear by connectivity. They correspond to optimal binary assignments. If strict winners approached exponent one, pass to a converging subsequence by compactness. The limit would be such an assignment, contradicting (2) applied along the sequence relative to it. Likewise, when $p_*<2$, a limit of strict winners as $p\downarrow p_*$ must be an optimizer and cannot be collinear. This proves the claim.

There is also a local consequence. At every fixed $p<2$ an optimal binary assignment remains a strict local minimum modulo common rotations, even **after** a vector arrangement has become globally better. Equation (2) gives an explicit exclusion region. The statement concerns the loss itself, without assumptions about a training algorithm.

## 3. An exponential onset and its coefficient

Now suppose $0<\lambda<1$. At two the unique optimizer, modulo rotations, is the chosen binary solution, since $T-S\le-(1-\lambda)S$ and $C$ is connected. We can resolve the first gain just above two. Put $p=2+2\epsilon$, $\epsilon\downarrow0$.

For a vertex field $v_i\in\mathbb R^{n-1}$ normalized by $\sum_i v_i=0$ and $Q_C(v)=1$, put $a_e=\|v_i-v_j\|^2$. On fields with $Q_U(v)=\lambda$ define

$$
M_n=\max_v\exp\left(-\sum_{e\in C}w_e a_e\ln a_e\right),
\qquad 0\ln0=0 .
$$

The maximum exists by connectivity, compactness and the scalar maximizing field embedded in one coordinate. With $b_e=w_e a_e$ and $W=\sum_C w_e$, its logarithm is the largest value of $\ln W-\sum_C b_e\ln(b_e/(w_e/W))$ on those fields. This is an entropy relative to the edge weights. In particular $0<M_n\le W$.

**Proposed asymptotic.** For every fixed graph as above and fixed $n\ge2$,

$$
\boxed{G(2+2\epsilon)\sim \epsilon\,\lambda^{1+1/\epsilon} M_n.} \tag{3}
$$

Thus $\lim_{p\downarrow2}G(p)^{(p-2)/2}=\lambda$. The exponent is dimension independent. The coefficient permits higher-dimensional fields only inside the top generalized eigenspace.

**Upper bound.** At a maximizing configuration $S>0$ put $u_e=d_e^2/S$ on all edges, $R=T/S$ and $A_\epsilon=\sum_C w_e u_e^{1+\epsilon}$. Bernoulli's inequality and then maximizing over a free scalar $s\ge0$ give

$$
G\le(1+\epsilon)RS-A_\epsilon S^{1+\epsilon}
\le\max_{s\ge0}\{(1+\epsilon)Rs-A_\epsilon s^{1+\epsilon}\}
=\epsilon R^{1+1/\epsilon}A_\epsilon^{-1/\epsilon}.
$$

The last factor equals $\exp(-\sum_C w_e u_e\ln u_e+O(\epsilon))$ uniformly. Indeed $0\le u_e\le1/w_e$ on $C$, and $x^{1+\xi}(\ln x)^2$ is bounded on those compact intervals for $0\le\xi\le1$ with the continuous convention at zero.

Take any sequence tending to the upper limit of the normalized gain. By compactness and uniqueness at two the $y_i$ approach a common unit vector along a subsequence, so $S\to0$. With $\bar y$ their arithmetic mean set $v_i=(y_i-\bar y)/(2\sqrt S)$. Then $Q_C(v)=1$, and $v$ remains bounded. Its limit lies in the hyperplane perpendicular to the common vector. Indeed $2\bar y\cdot(y_i-\bar y)=1-\|\bar y\|^2-\|y_i-\bar y\|^2=O(S)$, since the squared deviations and their mean are $O(S)$. Now $u_e=\|v_i-v_j\|^2$. If the limiting $R$ is less than $\lambda$, the bound divided by $\epsilon\lambda^{1+1/\epsilon}$ tends to zero. If it equals $\lambda$, the limiting field is eligible for $M_n$ and $(R/\lambda)^{1+1/\epsilon}\le1$. This proves the upper bound.

**Lower bound.** Fix a maximizing field for $M_n$. Put $A=\sum_C w_e a_e^{1+\epsilon}$ and $s=(\lambda/A)^{1/\epsilon}$. This is exponentially small because $A=1+O(\epsilon)$ and $\lambda<1$. Lift to the unit sphere by

$$
 y_i=(\sqrt{1-4s\|v_i\|^2},\ 2\sqrt{s}\,v_i).
$$

Then $d_e^2=s a_e+O(s^2)$ uniformly over this finite graph. The functions $x^{1+\epsilon}$ on $[0,1]$ have uniformly bounded derivatives for $0<\epsilon\le1$, and $1-(1-x)^{1+\epsilon}=(1+\epsilon)x+O(x^2)$ uniformly near zero. Equation (1) gives

$$
g_{2+2\epsilon}=(1+\epsilon)\lambda s-As^{1+\epsilon}+O(s^2)
=\epsilon\lambda s+O(s^2).
$$

Since $s/\epsilon\to0$ and $A^{-1/\epsilon}\to M_n$, this proves (3).

## 4. A triangle distinguishes three regimes

Give all edges an opposition request. Take the two edges of a path to have weight 1 and the closing edge weight $0<\tau\le1$. The optimal binary signs alternate along the path, with $B=\tau$. The endpoint difference is the sum of two path differences, so $\lambda=2\tau$. At $\tau=1$ we recover the abrupt first transition of three equally weighted edges. For $\tau<1/2$, $M_n=2$ because the maximizing field makes the two path differences equal.

There is an independent exact solution above two. In sign-adjusted coordinates let the angle between endpoints be $2\theta$, $0\le\theta\le\pi/2$, and put $s=1-\cos\theta$. For fixed endpoints, the sum of squared half-distances on the path is minimized by the unit bisector and has minimum $s$. Convexity of $x^{1+\epsilon}$ makes that equal split optimal for the powered sum. At antipodal endpoints take a perpendicular unit vector. The closing edge costs $\tau(1-s)^{2+2\epsilon}$. Thus

$$
 G(2+2\epsilon)=\max_{0\le s\le1}
 \{\tau[1-(1-s)^{2+2\epsilon}]-2^{-\epsilon}s^{1+\epsilon}\}.
$$

For $\epsilon>0$ the unique maximizing $s$ satisfies
$2\tau(1-s)^{1+2\epsilon}=(s/2)^\epsilon$.
Substitution gives $G=\tau[1-(1+s)(1-s)^{1+2\epsilon}]$.

* When $2\tau<1$, one has $s\sim2(2\tau)^{1/\epsilon}$. Substitution gives $G\sim 2\epsilon(2\tau)^{1+1/\epsilon}$, agreeing with (3).
* When $2\tau=1$, the logarithm of the stationary equation gives $s\sim\epsilon\ln(1/\epsilon)$. Indeed the root tends to zero and $(1+2\epsilon)(-\ln(1-s))=\epsilon\ln(2/s)$. Testing $s=c\epsilon\ln(1/\epsilon)$ on either side of $c=1$ brackets it. Now $G\sim\tfrac12\epsilon^2\ln^2(1/\epsilon)$.
* When $2\tau>1$ there is already a gap at two, and (2) forces a finite departure at the earlier transition.

## 5. What to try next

At the boundary $\lambda=1$, compactness gives a further diagnostic. Write $z_e=\|(x_i-\sigma_e x_j)/2\|^2$. Then

$$
\lim_{\epsilon\downarrow0}\frac{G(2+2\epsilon)}{\epsilon}
=\max_{x\text{ optimal at }2}\sum_e -w_e z_e\ln z_e .
$$

This follows by expanding the objective uniformly as in the upper bound of (3), taking a maximizing subsequence and testing any optimizer at two. A nonbinary optimizer at two therefore gives linear onset. The critical triangle instead has a unique binary optimizer at two and a smaller leading term. The companion note `boundary.md` derives the leading term when that derivative vanishes and the top eigenvalue is simple, as well as under a more general curvature condition. The remaining degenerate case is open in this package.

For an ML experiment, take a fixed set of pairwise supervision requests and vary only one family of edge weights. Compute the binary optimum and $\lambda$ on a small instance. Train a unit-vector embedding from both a perturbed binary initialization and random starts. Compare the best attained loss, the maximal displacement on satisfied edges, and the smallest perturbation that changes the trained solution. Equation (2) predicts a range where the binary solution remains locally stable. Equation (3) predicts when the best attainable improvement may be invisible at ordinary floating-point precision. Whether these effects persist with a shared neural encoder requires measurement.
