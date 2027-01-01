# When different measurements see different geometries

[Research index](README.md) · [Signed transport and two-time identification](independence/README.md)

**Status.** Sections 29–33 of *What Two Observers Owe* give the signed-work argument. The capture and curved dispersion models below are subsequent analytic proposals with additional assumptions. This note makes their distinctions explicit. It carries no claim of formal verification.

## 1. A signed intervention recovers the direction of travel

A stationary account can agree for $H$ and $-H$. To measure the orientation, apply one of two phase choices $V_\pm=\exp(\pm i\theta P)$ to a binary projector after a positive wait. Let $w_\pm(t)$ be the resulting mean changes of the complete energy. Expanding the projectors leaves the commutator $2i\sin\theta[H,P]$. For $\sin\theta\ne0$ this gives the actual change in population,

$$
p(t)-p(0)=\int_0^t\frac{w_+(s)-w_-(s)}{2\sin\theta}\,ds .
$$

A simple return loop with $m$ flights has a distinguished Fourier coefficient. At each intermediate step give the desired site phase $+\theta$, the launch site phase $-\theta$ and all other sites zero. Only the chosen route compared with staying at the launch site attains the extreme degree $2(m-1)$. Sampling $4m-3$ equally spaced phases isolates it exactly.

At a generic time $t$, the magnitudes, two-flight diagonal comparisons and loop coefficients recover $U=e^{-itH}$ up to gauge. Fix the gauge along a spanning forest and insert one edge at time $s$ against a return along the original tree. This recovers the second propagator in the same basis. Irrational $s/t$ makes the corresponding conjugation actions available on a dense set of times by offline matrix operations. Differentiating the continuous extension determines the generator modulo an additive scalar on each component.

Exact identifiability does not imply stable estimation. Integer shifts of an eigenvalue by $2\pi/t$ can leave the first propagator unchanged and the second arbitrarily close to its old value. Block sites can reveal loop traces while leaving internal spectators invisible.

## 2. Counting destinations can recover a restricted metric

Take a bipartite model with hopping lengths one and three along a transverse direction. Let their phases be $\theta,\phi$ and their relative magnitude be $\delta=1/8$, with $\sin\theta=-\delta\sin\phi$ on the principal branch. The direct link magnitudes are fixed. At a two-site offset, interfering histories give the intensity

$$
c=\frac{1}{16}+\frac{\delta^2}{4}
   -\frac{\delta}{4}\cos(3\theta-\phi).
$$

Consequently a family can share direct link costs and still have different low-frequency slopes $v=\cos\theta+3\delta\cos\phi$. A spatially varying reciprocal slope $f=1/v$ gives scalar curvature $-2f''/f$ in the one-warp optical metric.

In a different experiment every address captures irreversibly at one common, unknown exponential rate $\gamma$. After capture the particle stops. On even periodic lattices of side at least fourteen, a detector records only the destination. Write $q$ for the probability of an odd-parity arrival, $p_2$ for a specified two-site displacement and $r=\gamma^{-2}$. In the two-axis family with $\mu=3/2+\delta^2$,

$$
q=2\mu r+O(r^2),\qquad
p_2=6cr^2+O(r^3),\qquad
\frac{2\mu^2p_2}{3q^2}=c+O(q).
$$

The proposed finite-rate inversion eliminates $r$ using $q$, then corrects the remaining intensity errors by iteration. A contraction follows if the residual has uniformly bounded derivative of order $q$ in the maximum norm on a fixed interior parameter box. The construction assumes the link family, equal rates, blank records and no motion after capture. Unknown unequal capture rates and stability under finite sampling are open.

## 3. A low-frequency slope need not be the fastest signal

The one-and-three model can have faster carriers away from its nodes. A separate example adds fifth-neighbor hopping. Define

$$
L(k)=\sin(k+\theta)+\frac{\sin(3k+\phi)}{16}
                  +\frac{\sin(5k+\chi)}{32}.
$$

Choose principal phases with $\sin\theta=2s$, $\sin\phi=-48s$ and $\sin\chi=32s$, where $0\le s\le3/160$. The phase-dependent even term simplifies to $16s\cos k\sin^4 k$. Its derivative has magnitude at most $24s\sin^2 k$. The first cosine alone loses at least $\tfrac12\cos\theta\sin^2 k$ from its maximum magnitude, enough to absorb that derivative. Thus $\max_k|L'(k)|=L'(0)$. The two-hop paths to offset six compare $1+5$ with $3+3$ and reveal $\cos(\theta+\chi-2\phi)$.

This frozen-coefficient calculation repairs the speed mismatch. Passing to a variable medium additionally requires a smooth stencil, control and localization estimates, and actual wave packets reaching the travel-time bound. Endpoint preparation and capture costs remain separate.

## 4. A correction to the global flatness argument

For the conformally rescaled metric

$$
g=u^{-2}[-dt^2+dx^2+b(x)^2dy^2+f(x)^2dz^2],
$$

the radial null identity contains two negative squares. Under the radial completeness and convergence argument, their vanishing fixes $b/f$ and allows $u=b(x)c(y,z)$. **Radial information alone leaves the transverse factor undetermined.** The stronger flatness argument requires completeness and null convergence in all directions on the full chart, with optical factors bounded above and away from zero. It uses transverse convexity and the affine length of a transverse ray to remove $c$.

A local counterpoint is the vacuum patch $b=f=x^{3/4}$, $u=x^{1/4}$ near $x=1$. Testing this geometric response presupposes the field equation. None of these measurements by themselves derive it.
