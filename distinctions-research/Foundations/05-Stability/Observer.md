# Can the next observer tell the difference?

*An exact finite test for recursive abstraction*

Suppose a teacher sees individual examples. A second system receives only a summary of a population, the average answer to each available test. Can the second system recover the teacher's mean answer to another question? The question could be expected loss, success after an intervention, or the fraction of examples that activate a circuit. This separates the information present in the summary from the ability of a particular learner to find it.

## 1. One small pair of optimization problems

Let $V$ be a known $n\times m$ real response table and $u$ a known column of target responses on the same $n$ cases. An unknown probability distribution $\mu$ over these cases yields the visible vector $V^\top\mu$ and the desired scalar $u^\top\mu$. Assume the visible vector can suffer arbitrary coordinate errors of magnitude at most $\eta$. The table itself is fixed. Define $d_V(\mu,\nu)=\|V^\top(\mu-\nu)\|_\infty$.

**Recovery identity.** The smallest possible absolute worst-case error of *any* estimator from a single such vector is

$$
\begin{aligned}
R(\eta)
&=\min_{a,b}\left(\|u-Va-b\mathbf1\|_\infty+\eta\|a\|_1\right)\\
&=\tfrac12\max_{\mu,\nu\in\Delta_n,\ d_V(\mu,\nu)\le 2\eta}
|u^\top(\mu-\nu)|.
\end{aligned}
$$

Here $\Delta_n$ denotes probability vectors on $n$ cases. The first expression supplies a decoder, the affine rule $y\mapsto a^\top y+b$. The second supplies two populations that defeat any hoped-for smaller error. Both are linear programs after introducing absolute-value bounds and choosing the sign by exchanging the two populations.

*Proof.* The affine estimate incurs at most the first expression by the triangle inequality. For the lower bound give the estimator the midpoint of the two visible vectors. Both populations could have produced it within the error budget. Its single prediction misses at least one answer by half their gap.

For equality, dualize the first program. Write $\|u-Va-b\mathbf1\|_\infty$ as the supremum of $z^\top(u-Va-b\mathbf1)$ over $\|z\|_1\le1$. Minimizing over the free intercept imposes $\mathbf1^\top z=0$, and minimizing over the coefficients with the norm penalty imposes $\|V^\top z\|_\infty\le\eta$. Strong LP duality applies since the finite primal is feasible with finite optimum. The positive and negative parts of $2z$ have the same mass at most one. Complete both by the same residual distribution to obtain $\mu,\nu$ with $2z=\mu-\nu$. The reverse substitution is immediate. ∎

This is a finite application of classical optimal recovery and LP duality. It involves fixed bounded errors and the simplex of all mixtures. It does not imply that linear decoders match neural networks on individual examples, under a learned prior, with multiple samples, or for nonlinear targets of the population.

## 2. A four-case witness

Use the four inputs $00,01,10,11$. The first observer reports the mean of each bit. The second asks how often the bits differ. A learner seeing each pair can answer this perfectly. The first observer has discarded the association between the bits.

| Population | Mean of bit 1 | Mean of bit 2 | Fraction different |
|---|---:|---:|---:|
| Half 00 and half 11 | 0.5 | 0.5 | 0 |
| Half 01 and half 10 | 0.5 | 0.5 | 1 |

The optimal worst-case error is exactly $1/2$, even with perfect observations. Now add one weak test with response $\alpha$ on a mismatch and zero otherwise. For $\alpha>0$,

$$
R(\eta)=\min(1/2,\eta/\alpha).
$$

Use either the constant half or divide the weak signal by $\alpha$. For the reverse inequality, mix the two displayed populations to make their target gap $\min(1,2\eta/\alpha)$ while keeping the bit means fixed. With $\alpha=0.01$ and absolute noise $0.001$, the best worst-case error is 0.1. At noise $0.005$ the guarantee has fallen all the way back to the constant answer. At zero noise, even an arbitrarily weak positive channel is enough.

## 3. A quantitative replacement for exact identity

For a second response table $U$ on the same cases, define

$$
\omega_{V\to U}(t)=\max_{d_V(\mu,\nu)\le t} d_U(\mu,\nu).
$$

This asks how different two objects can become when the next observer is allowed to look. It is the maximum over the columns of $U$ of $2R_j(t/2)$. Exact preservation of identity says $\omega(0)=0$. Approximate preservation at scale $t$ has a numerical answer **and a pair of witnesses**. A gain budget $B$ gives the affine upper bound $\omega(t)\le 2r+Bt$ if every column is reconstructed with sup residual at most $r$ and coefficient mass at most $B$.

A change of observer composes. For any three tables on the same cases,

$$
\omega_{V\to W}(t)\le\omega_{U\to W}(\omega_{V\to U}(t)).
$$

This follows by applying the two definitions to the same pair of distributions. The bound can be loose if the two worst pairs differ. Directly solving for $V\to W$ tells us how much is lost in the composition bound. One can allow a fixed stochastic transition between case sets by pulling the subsequent test columns back through its transition matrix first.

**Experiment.** Make rows held-out contexts, visible columns cheap summary tests, target columns actual post-intervention responses. Solve for a worst pair of context mixtures. Re-run the weighted populations on fresh samples or matched unseen contexts. Compare the constructed separation against uncertainty in the response estimates. If the target is estimated with sup error $\xi$ and the visible table with entrywise error $\nu$, the decoded guarantee receives an extra $\xi+\nu\|a\|_1$. The witness target gap can shrink by $2\xi$ and the visible distance can grow by $2\nu$. Enforce realistic mixture constraints when arbitrary reweightings are implausible. The result is about the specified experiment and populations. It cannot certify unrestricted model equivalence.

The [reference implementation](observer.py) solves both LPs independently and checks their equality numerically. It includes the four-case example. The exact argument above is independent of the numerical solver.
