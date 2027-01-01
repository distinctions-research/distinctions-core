"""Exact arithmetic for the finite-cutoff addendum.

Python 3, standard library. Each test checks a scalar margin. The accompanying
proof explains the geometric implications of these inequalities.
"""

from fractions import Fraction as F
from math import factorial


def exp_bounds(t, n=40):
    """Lower and upper bounds from a partial sum and a geometric tail."""
    if not 0 < t < n + 2:
        raise ValueError(t)
    lo = sum(t**i / factorial(i) for i in range(n+1))
    hi = lo + t**(n+1) / factorial(n+1) / (1 - t/(n+2))
    return lo, hi


def check(*bounds):
    if not all(bounds):
        raise ArithmeticError(bounds)


# Logs, exponents and the comparison at m >= 1000.
L, U, A = F('.693'), F('.6932'), F('6.91')
check(exp_bounds(L)[1] < 2 < exp_bounds(U)[0],
      2*(F('.75')-U) > F('.113'),
      exp_bounds(A)[0] > 1000,
      A**2/(1000*L) < F('.069'),
      (U+F(1,998))/2 < F('.348'),
      1+F('.069')+F('.348')-2*L < F('.05'))
Km = U+(A+F('.05'))/1000
check(F('.999')/(2*Km) > F('.71'),
      F('.5')/(L-F('.001')) < F('.723'),
      1/(1000*L-1) < F('.002'))
print("Comparison and exponent interval passed.")

# Concentration and splitting.
beta, sig, pole = F('.071'), F('.267'), F('.073')
check(Km < 3*(L/2-(1-L)/1000),
      (A+F('.05')+1+2*U)/(1000*L) < F('.014'),
      1/(1-F('.014')) < F('1.015'),
      F('.015')*U < F('.011'),
      L > F('1.02')*F('.113'),
      (A+F('.05')+F('1.011'))/(F('.113')*(1000-F('4.1'))) < beta,
      beta < sig**2, F('.96')**2 < 1-beta,
      2*beta/(1+F('.96')) < pole < 2*F('.037'),
      sig*2+F('.037') < 2)
print("Concentration and splitting margins passed.")

# Normalization, squared energy and curvature for both groups.
d, e = F('.501'), F('.002')
check(1-pole/500 > F('.999')**2,
      1/(1+F('.999')) < d,
      sig*d/2+d*d*pole/4 < F('.072'),
      1-2*pole/4 > F('.96'),
      2*pole/4 < F('.192')**2,
      exp_bounds(F('1.65'))[1]*F('.192') < 1,
      ((2-e)*(1-e)*F('1.65')-3)/4 > F('.07'))
# The tiny-r gradient bound is increasing as a function of r here.
# The global bound uses max r^.998 log(1/r) = 1/(.998 exp(1)).
r0 = F('.0014')
check((1+sig+d*pole)/1000 < r0,
      exp_bounds(F(1))[1]*r0 < 1 < exp_bounds(F(7))[0]*r0,
      r0*exp_bounds(7*e)[1]*F('7.5') < F('.02'),
      1/((1-e)*exp_bounds(F(1))[0])+F('.5') < 1,
      F('1.21')**2 < 2*(1-sig),
      pole < F('.271')**2,
      (F('1.21')-F('.271'))/2 > F('.46'),
      F('.46')*exp_bounds(F(1))[0] > 1,
      exp_bounds(e)[1]*(3+2)/4 < 2,
      F('.155')*F('.71') > F('.110'),
      F('.072')+F('.02')*d*F('.723')+2*e < F('.084'))
print("Group collapse and normalization margins passed.")

# Singleton angular curvature and root monotonicity.
c = F('.002')
check((1+sig)/1000 < c,
      (1-c-sig)/2 > F('.36'),
      F('.36')*exp_bounds(F('1.1'))[0] > 1,
      exp_bounds(e*F('1.1')/2)[1] < F('1.002'),
      F('1.002')**2/2+c/2 < F('.504'),
      (1-sig)/2-F('.504')*F('.723') > 0,
      c/(1-c/2) < F('.003'), 1/(1-c) < F('1.003'),
      F('.003')/L < F('.005'), L > F('.003')*F('1.003'),
      1-F('.005')-c/(2-c) > 0)
print("Singleton curvature and root margins passed.")
