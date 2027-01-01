# A fully explicit comparison on every odd cardinality

Put $m=2q+1$ with $q\ge 1$. Let $p_q$ denote the first transition exponent in the planar conjecture. The full ordered energy with its diagonal included differs from the unordered off-diagonal energy by a factor of two and the constant $m$. The following estimates use the ordered convention.

The Lean development proves

$$
\frac{1}{4q}\ \le\ 2-p_q\ \le\ \frac{4}{2q+1}.
$$

The two sides are respectively `critical_le_two_sub` in `Lean/QuantUpper.lean` and `critical_lower` in `Lean/Limit.lean`. In particular the gap has order $1/q$. These bounds alone leave the leading constant undetermined.

## An explicit configuration

Repeating the two coordinate directions $q$ and $q+1$ times gives energy $2q^2+2q+1$ at every positive exponent. For an alternative, take one copy of $(1,0)$ and $q$ copies of each of $(b,\pm\sqrt{1-b^2})$, where $0<a<1$ and $b^2=(1-a)/2$. The cross-cluster absolute inner product is $a$. Hence the ordered energy is

$$
2q^2+1+2q^2a^p+4qb^p.
$$

Set $t=2q$, $a=1/t$ and $p=2-d$ with $d=1/(2t)$. The alternative strictly wins if

$$
t^2a^{2-d}+4tb^{2-d}<2t.
$$

To bound a term $z^{2-d}$ for $z>0$, it suffices to find $K>0$ with $K(1+d\log z)>1$. The exponential tangent gives $Kz^d>1$, hence $z^{2-d}<Kz^2$.

* For $z=a$, use $K=4/3$. Indeed $\log t=\log(t/2)+\log2<t/2$, so $d\log t<1/4$. The first term costs less than $4/3$.
* For $z=b$, use $K=1+1/[3(t-1)]$. Since $\log(t/(t-1))\le 1/(t-1)$ and $\log2<1$, we have $d\log b>-1/[4(t-1)]$. Thus $K(1+d\log b)>1$ by $t\ge2$. The second term costs less than $2(t-1)+2/3$.

The sum is strictly less than $2t$, proving the claim. The construction also supplies a frame with exactly the tight-frame cost $m^2/2$ at exponent two.

## Keeping the leading constant

The theorem `critical_log_bound` in `Lean/SharpUpper.lean` proves a stronger finite estimate

$$
2-p_q>\frac{1}{(2q-1)\log2+2\log(2q)+1}.
$$

In particular, $\liminf_{q\to\infty}(2q+1)(2-p_q)\ge1/\log2$. The complementary direction uses the entropy lower bound for arbitrary frames.

For the same pair of overlaps $a,b$, put $L=\log t$, $D=(t-1)\log 2+2L+1$ and take $d=1/D$. Both overlaps lie in $[1/t,1]$ since $b\ge1/2$. For either overlap $z$, write $w=-\log z$. Then $0\le w\le L<D$. The tangent inequality applied to $\exp(-w/D)$ gives

$$
\frac{z^{2-d}}{z^2}=e^{w/D}
\le\frac{1}{1-w/D}
=1+\frac{w}{D-w}
\le1+\frac{w}{D-L}.
$$

The two terms of the comparison sum are thus bounded by

$$
t^2a^{2-d}+4tb^{2-d}\ \le\
2t-1+\frac{L-2(t-1)\log b}{D-L}.
$$

Now $-2(t-1)\log b=(t-1)\log2+(t-1)\log(t/(t-1))<(t-1)\log2+1$. The fraction is strictly smaller than one, which proves the claimed bound by continuity.

## A finite bound matching the second-order term

This section gives an analytic calculation beyond the checked bounds. It has not been formalized. It uses the same tight frame at every size and requires no optimizer classification. Write $\ell=\log2$, $L=\log t$, $n=t-1$ and set

$$
D=n\ell+L+1+\frac{\ell}{4}+\frac{2(L^2+1)}{n}.
$$

Then $2-p_q>1/D$ for every $q\ge1$. To see this, put $B=-\log b=(\ell+\log(1+1/n))/2$. Thus $B\le\ell\le L$ and $D-L>n\ell$. The frame beats the benchmark at $p=2-1/D$ exactly when

$$
D(e^{L/D}-1)+2nD(e^{B/D}-1)<D.
$$

For the first term use the tangent estimate as before, yielding at most $L+L^2/(D-L)<L+2L^2/n$. For $0\le x<1$ the series terms of degree at least three in $e^x$ sum to at most $x^3/[6(1-x)]$. Hence

$$
2nD(e^{B/D}-1)\le
2nB+\frac{n B^2}{D}+\frac{nB^3}{3D(D-B)}
\le n\ell+1+\frac{B^2}{\ell}+\frac{\ell}{3n}.
$$

Finally, $\log(1+1/n)\le 1/n$ gives

$$
\frac{B^2}{\ell}\le\frac{\ell}{4}+
\frac{1}{2n}+\frac{1}{4\ell n^2}
<\frac{\ell}{4}+\frac1n.
$$

Adding proves the strict comparison. The reciprocal of this explicit denominator expands as

$$
\frac1D=\frac{1}{t\ell}
+\frac{1}{t^2}\left(\frac{3}{4\ell}-\frac{\log t+1}{\ell^2}\right)
+O\left(\frac{\log^2 t}{t^3}\right).
$$

Thus evaluating a single tight frame already gives the entire second-order expression on the lower side of the gap. The matching upper side still requires information about arbitrary challengers.

## How it applies to strict increase

For the preceding size, `Lean/Previous.lean` chooses a different angle. Its theorem `critical_previous_bound` applies at $m=2q+1\ge7$, with $k=23/5$ at seven and $k=.797(m-1)$ above seven. It proves $p_{q-1}<2-1/k$. The angle parameter is $x=1/(2q)$ with $n=q-1$ copies in each cluster. Writing $d=1/k$ and $2nx=1-2x$, the required strict comparison reduces to

$$
(1-2x)x(1/x)^d + 2(1-x)\left(\frac{2}{1-x}\right)^{d/2}<2.
$$

The explicit estimates are in `Lean/Comparison.lean`. Continuity makes the upper bound on the critical exponent strict. Separately, an equiangular triple and $2^{159}>3^{100}$ give $p_1<1.59$. These are upper estimates at the smaller size. The strict increase argument also needs the lower estimates and deletion reasoning at the larger size.
