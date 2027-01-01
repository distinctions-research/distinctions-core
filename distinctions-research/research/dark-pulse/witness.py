"""Exact identities for signed arrays, weak fronts, and the regular constraint."""
import sympy as s
from itertools import combinations,combinations_with_replacement,product
from math import comb
M=s.Matrix
w,x,y,z =s.symbols('w x y z',real=True)
k=M([x,y,z])
eta=s.diag(1,-1,-1,-1)
b=s.eye(3)
ex,ey,ez=[b.col(i) for i in range(3)]
E,p=s.Rational(5,4),s.Rational(3,4)
def cubic(a,b,E=E,p=p):
    P=[M([E,*list(p*d)]) for d in (a,-a,b,-b)]
    t=[q.dot(M([w,-x,-y,-z])) for q in P]
    C=sum((sig*q*q.T*s.prod(t[:j]+t[j+1:]) for j,(q,sig) in enumerate(zip(P,[-1,-1,1,1]))),s.zeros(4)).applyfunc(s.expand)
    assert (M([[w,-x,-y,-z]])*C).applyfunc(s.expand)==s.zeros(1,4)
    assert s.expand(E**2*(eta*C).trace()-(E**2-p**2)*C[0,0])==0
    return C
Cs=[cubic(ex,ey),cubic((ex+ey)/s.sqrt(2),(ey-ex)/s.sqrt(2)),cubic(ex,ez)]
u=k.cross(ex);v=k.cross(u)
def analyze(C):
    h=C[1:,1:]
    return [s.expand(k.dot(k)*u.dot(h*u)-v.dot(h*v)),s.expand(u.dot(h*v))]
A,B=M([analyze(C) for C in Cs]).T.tolist()
weights=M(A).cross(M(B))
assert s.expand(weights.dot(M(A)))==s.expand(weights.dot(M(B)))==0
assert all(s.expand(r.subs({x:0,y:0})/weights[2].subs({x:0,y:0})-t).simplify()==0 for r,t in zip(weights,[-(1-9*z*z/(25*w*w))/2,0,1]))
U=1-9*z*z/(25*w*w)
Z=1-z*z/(w*w)
D=((Cs[2]-U/2*Cs[0]).subs({x:0,y:0})/(2*p*p*(E*w)**3)).applyfunc(s.factor)
assert (D-M([[z*z/w**2,0,0,z/w],[0,-U/2,0,0],[0,0,-U/2,0],[z/w,0,0,1]])).applyfunc(s.cancel)==s.zeros(4)
tr=(eta*D).trace()
assert s.cancel(tr-U+Z)==0
assert s.cancel((D*eta*D*eta).trace()-tr**2/3-(U+2*Z)**2/6)==0
assert s.cancel(((D*eta*D*eta).trace()-tr**2/2).subs(z,w))==0
assert s.diff(1/z,z,5)==-120/z**6
print('Signed square, two full shear polynomials, exact axis tensor, massive/scalar weights and fifth derivative pass.')
def sym(A):
    return [A[i,j] for i,j in combinations_with_replacement(range(4),2)]
def curve(a,b):
    W=a*b.T-b*a.T
    c=M([W[i,j] for i,j in combinations(range(4),2)])
    return [*sym6(c*c.T)], W
def sym6(A):
    return [A[i,j] for i,j in combinations_with_replacement(range(6),2)]
unit=[s.eye(4).col(i) for i in range(4)]
V=unit+[a+b for a,b in combinations(unit,2)]
planes=[curve(a,b) for a,b in combinations(V,2)]
assert M([v for v,W in planes]).rank()==20
ranks=[]
for i in range(1,5):
    Z=s.diag(*([1]*i+[0]*(4-i)))
    ranks.append(M([sym(W*Z*W.T) for v,W in planes]).rank())
assert ranks==[6,8,10,10]
P=[a for a in product(range(6),repeat=3) if sum(a)<=5]
assert len(P)==56 and all(sum(i*i for i in a)<36 for a in P)
mat=M([[s.prod(comb(i,j) for i,j in zip(a,b)) for b in P]for a in P])
assert mat.is_lower and mat.det()==1
T=[]
for i in range(3):
    a,b=[s.eye(3).col(j%3) for j in (i,i+1)]
    T.extend([sym(s.diag(0,a*a.T-b*b.T)),sym(s.diag(0,a*b.T+b*a.T))])
assert M(T).rank()==5
print('Double dual ranks',ranks,'and 56-node determinant, five radiation contrasts verified.')
