# Centering the shift correction on the recent edits

This is an optional improvement of (D1) in Dense.md for the same physical model and the same states. The proof uses no new operation. Instead of correcting by the whole work Hamiltonian, correct only by the variation of that Hamiltonian over the last $m$ table increments.

Use the notation $S,D,W,H,\mathcal Q$ and the normalized Schatten norms of Dense.md. Let $T=Ng$, $g\to\infty$, $g=o(N)$, $p=2\lceil\log L\rceil$ and $1\le m<N-1$. The conclusions of Theorem D hold if

$$
 \lambda m^{3/2}\sqrt p
 + T\lambda\sqrt{p/m}
 + T\lambda^2 m^2 p\ \longrightarrow\ 0.
 \tag{W1}
$$

In particular, taking $\lambda=T^{-\beta}$ for $5/6<\beta<1$, one may use any $m=\lceil T^\gamma\rceil$ with

$$
 2-2\beta<\gamma<\beta-1/2.
$$

The latter inequality gives $m=o(N)$ because $T=o(N^2)$, and $\gamma<2\beta/3$ since $\beta<1$. For the specific values $g=N^{1/25},\lambda=N^{-9/10},m=\lceil N^{8/25}\rceil$, the powers of $N$ in (W1), before logarithms, are $-0.42,-0.02,-0.12$. This improvement still takes the rate ratio to zero.

## Subtract a moving average

Set
$$
 \overline W_k=m^{-1}\sum_{a=0}^{m-1} W_{k+a},\qquad C_k=W_k-\overline W_k,
 \qquad B_c=\sum_{j=0}^{m-1}(1-j/m)\mathcal Q^j(C).
$$

Indices are taken around the cycle. For $0\le j\le m$, $W_{k+j}-W_k$ is a sum of $j$ successive edit differences supported on distinct black labels. Each has norm at most $2\lambda$ and anticommutes with its own black occupation parity, commuting with the others. The same pairing count as in (D3), now without a shift in each term, gives for every positive even $r$

$$
 \|W_{k+j}-W_k\|_{r,\mathrm{mat}}\le 2\lambda\sqrt{jr}.
$$

Here the norm is relative to normalized matter trace, uniformly at each $k$ and in each charge sector. The same estimate holds for differences in reverse order. Consequently
$$
 \|C_k\|_{r,\mathrm{mat}}\le 2\lambda\sqrt{mr},
 \quad
 \|B_c\|_p\le 2\lambda m^{3/2}\sqrt p,
 \quad
 \|[\overline W,S]\|_p\le 2\lambda\sqrt{p/m}.
$$
The last bound uses $\overline W_{k+1}-\overline W_k=(W_{k+m}-W_k)/m$.

Telescoping as in (D2) gives the exact identity
$$
 [H,S+B_c]=[\overline W,S]+
 \frac1m\sum_{j=1}^m\mathcal Q^j([W,S])-
 \frac1m\sum_{j=1}^m\mathcal Q^j([\overline W,S])
 +[W,B_c].
$$

The first three terms together have $p$-norm at most $6\lambda\sqrt{p/m}$ by (D3) and isometry.

## The new commutator

The $j$-th unweighted term in $[W,B_c]$ takes table $k$ to $k-2j$ with coefficient
$$
 \begin{aligned}
 W_{k-2j}C_{k-j}-C_{k-j}W_k
 ={}&(W_{k-2j}-W_{k-j})C_{k-j}\\
 &+[W_{k-j},C_{k-j}]\\
 &+C_{k-j}(W_{k-j}-W_k).
 \end{aligned}
$$
In the first and third terms, Schatten Hölder with exponents $2p,2p$ and the preceding estimates bound the block $p$-norm by $8\lambda^2 p\sqrt{jm}$ each. The middle term requires care since $W_{k-j}$ can be extensive. At a fixed table the commutator of $W$ with one edited edge is a sum over only the edges touching that edge. Terms on disjoint endpoint sets commute. Each endpoint has degree at most three, each edge term has norm at most $\lambda$, and the edit is the difference of two edges. Thus one edit costs at most $24\lambda^2$ in operator norm, even if the edited edge comes from a different table. Expand $C_{k-j}$ as an average over sums of at most $m$ such edits. This bounds the middle commutator by $24m\lambda^2$.

A table shift times a block diagonal has the same Schatten norm as that block diagonal. Summation in $j$ gives
$$
 \|[W,B_c]\|_p\le C'\lambda^2 m^2 p .
$$

Integration, removing the two end corrections $B_c$, now yields (D5) with the right-hand side controlled by (W1). The remaining characteristic-function, rounding and chart arguments of Dense.md apply unchanged. All averaging in this note is a choice of auxiliary operator for the proof. The physical generator, the input, and the final assessment are unchanged.

