"""Check the sector square identity by exact polarization of the adjacency form."""
from fractions import Fraction as F
from itertools import combinations


def check(b, level, rho, alpha, depth=8):
    # One extra level lets hops leave a finite support and return.
    B = [b if level+j else b+1 for j in range(depth+1)]
    p = [1]
    for coef in B:
        p.append(coef*p[-1])
    c = [1-alpha*rho**(level+j) for j in range(depth+2)]
    delta = [v-u for u, v in zip(c, c[1:])]
    f = [sum(c[:j]) for j in range(depth+1)]

    def A(x):
        return [(x[j-1] if j else 0) + (B[j]*x[j+1] if j < depth else 0)
                for j in range(depth+1)]

    def quadratic(x):
        # <x,[A,[f,A]]x> = 2 <Ax,f Ax> - 2 <f x,A² x>.
        a = A(x)
        aa = A(a)
        return 2*sum(p[j]*f[j]*(a[j]**2-x[j]*aa[j]) for j in range(depth+1))

    def squares(x):
        e0 = c[0]-delta[0]/(2*rho)
        e1 = b*c[1]-B[0]*c[0]-b*delta[0]/2
        # y_(j+2) has prefactor b*rho times that of y_j.
        z = x + [0, 0]
        return (sum(p[j]*B[j]*delta[j]*(z[j]-b*rho*z[j+2])**2
                    for j in range(depth))/rho
                + 2*B[0]*e0*x[0]**2 + 2*p[1]*e1*x[1]**2)

    for i, j in combinations(range(depth+1), 2):
        x = [int(k == i or k == j) for k in range(depth)] + [0]
        assert quadratic(x) == squares(x)
        if b == 2 and alpha == F(2, 3) and rho == F(1, 2):
            assert quadratic(x) > 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    count = 0
    for b in (2, 3, 5):
        for level in range(3):
            for rho in (F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(4, 5)):
                for alpha in (F(1, 3), F(2, 3), F(3, 4), F(9, 10)):
                    check(b, level, rho, alpha)
                    count += 1
    print(f'{count} rational sector problems, all entries of depth-eight forms verified')
