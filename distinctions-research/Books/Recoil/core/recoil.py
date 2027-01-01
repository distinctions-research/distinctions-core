"""Symbolic and exhaustive checks for the recoil, information and scalar-tensor proofs."""
import itertools as it
from math import log
import sympy as S
import numpy as np
def check(*terms):
    for t in terms:
        for x in (list(t) if isinstance(t,S.MatrixBase) else [t]):
            assert S.simplify(x)==0, x

# Exact one-coordinate unwrite and reset, physical dilation.
T,P,a,p,b,r,s,c,M=S.symbols("T P a p b r s c M",real=True)
z=S.Matrix([T,P,a,p,b,r])
n=S.exp(P)
C=P**2/2+c
Om=S.diag(*([S.Matrix([[0,1],[-1,0]])]*3))
write=S.Matrix([T+p*n,P,a+n,p,b,r])
run=S.Matrix([T+s*a*P,P,a,p-s*C,b,r])
drain=S.Matrix([T,P,a+b,r,a,p-r])
undo=2*z-write
for H in [write,run,drain,undo]:
    D=H.jacobian(z)
    check(D.T*Om*D-Om)
def apply(seq):
    x=z.subs({a:0,p:0,b:0,r:0})
    for h in seq: x=h.xreplace(dict(zip(z,x)))
    return x
early=apply([write,run,drain,undo])
late=apply([write,run,undo,drain])
check(early[0]-T-s*n*P,late[0]-early[0]-s*n*C,early[5]+s*C,late[5]+s*C,
      (late[0]-early[0])**2/(2*M*n**2)-early[5]**2/(2*M))
print("4 symplectic gates, 2 orders, energy-price identity passed")

# Conditional information telescoping on a nonstationary chain.
rng=np.random.default_rng(718)
def normalize(x): return x/x.sum(axis=-1,keepdims=True)
def info(probability,F):
    return np.sum(probability[:,None]*F*np.log(F/(probability@F)))
for trial in range(50):
    m=9
    kernels=[normalize(rng.uniform(.01,1,(7,7))) for _ in range(m)]
    probs=[normalize(rng.random(7))]
    for K in kernels: probs.append(probs[-1]@K)
    F=normalize(rng.random((7,4)))
    initial=info(probs[-1],F)
    paid=0
    for j in range(m-1,-1,-1):
        K=kernels[j]
        d=np.sum(abs(F[0]-F[1]))/2
        charges=np.array([info(row,F) for row in K])
        lo=2*K[:,0]*K[:,1]/(K[:,0]+K[:,1])*d**2
        assert np.all(charges>=lo-1e-14)
        paid+=probs[j]@charges
        F=K@F
    assert abs(initial-paid-info(probs[0],F))<2e-14
print("50 inhomogeneous processes, 3150 precursor bounds and 50 exact sums passed")

# Four settings, two log-gradient and displacement inversions.
y=S.Matrix(S.symbols("y:3"))
eta=S.prod(1+t**2 for t in y)
R=S.Matrix([[2,3,1],[-1,2,0],[1,0,-1]])
for v in [S.zeros(3,1)]+list(S.eye(3).columnspace()):
    check(S.Matrix([S.diff(eta,t)/eta for t in y]).subs(dict(zip(y,v)))-v)
    check(R*(R.inv()*v)-v)
# Clock-gain area test: arbitrary unknown derivative of C can be dense.
for m in range(1,19):
    D=rng.normal(size=(m,m))
    C0=np.linspace(1,2,m)
    k1=np.linspace(1,3,m)
    k2=k1+1
    G1=D+np.diag(C0/k1)
    G2=D+np.diag(C0/k2)
    assert np.linalg.matrix_rank(G1-G2)==m
    for G in (G1,G2):
        F=rng.normal(size=(m,m))
        B=np.block([[F-F.T,G],[-G.T,np.zeros((m,m))]])
        assert np.linalg.matrix_rank(B)>=2*np.linalg.matrix_rank(G)
print("Clock offset inversions and 18 area rank tests passed")

# General G(X,phi) and a symbolic primitive J. Work with the PDE J_vv=-v J_tv.
v,t,h=S.symbols("v t phi")
J=S.Function("J")(v,t,h)
G=J.diff(v)
D=G+v*J.diff(t)
a=-v*J.diff(t)
b=-D.diff(t)
c=J-v*G
d=-J.diff(t)
K=v*J.diff(h)-2*t*D.diff(h)
H1=v*a+c
k1=v*b+d
pq=G.diff(v)+v*G.diff(t)
check(a-v*d,b-v*d.diff(t)-d.diff(v),
      c.diff(v)+v*v*d.diff(v)+v*pq,c.diff(t)+d-v*d.diff(v),
      b.diff(v)-d.diff(t)+pq.diff(t),
      H1.diff(t)+k1-2*v*b,k1-v*a.diff(t)-a.diff(v),
      k1.diff(t)-v*b.diff(t)-b.diff(v)-pq.diff(t),
      v*K.diff(t)+K.diff(v)-(H1+2*t*k1).diff(h)+2*t*pq.diff(h))
print("Symbolic Hessian, gradient, and residual scalar-current identities passed")
# Full component check of current residual including curvature, metric and scalar kinetic mixing.
def outer(x,y):return x*y.T
I=S.eye(3)
q=S.Matrix(S.symbols('q:3'))
B=S.Matrix(3,3,lambda i,j:S.Symbol('b%d%d'%(min(i,j),max(i,j))))
Z=S.Matrix(3,3,lambda i,j:S.Symbol('z%d%d'%(min(i,j),max(i,j))))
tr=lambda X:S.trace(X)
inner=lambda X,Y:tr(X.T*Y)
X=S.Matrix(3,3,lambda i,j:S.Symbol('x%d%d'%(min(i,j),max(i,j))))
h0=v*v/2-q.dot(q)/2
f=h**2+1
G0=h*h0**2
t0=q.dot(q)/2
J0=h*(v**5/20-v**3*t/3+v*t**2)
D0=J0.diff(v)+v*J0.diff(t)
w0=((J0-v*J0.diff(v))*I-J0.diff(t)*outer(q,q)).subs(t,t0)
A0=(-v*J0.diff(t)*I-D0.diff(t)*outer(q,q)).subs(t,t0)
U0=(v*J0.diff(h)-2*t*D0.diff(h)).subs(t,t0)
L0=(f*(-2*tr(X)+inner(Z,Z)-tr(Z)**2)-2*f.diff(h)*(v*tr(Z)+tr(B))
   -2*f.diff(h,2)*q.dot(q)+inner(w0,Z)+inner(A0,B)+U0+h*h0**2)
def matD(L,R):
    return S.Matrix(3,3,lambda i,j:L.diff(R[i,j])/(1 if i==j else 2))
LX,LZ,A=matD(L0,X),matD(L0,Z),matD(L0,B)
Lq=S.Matrix([L0.diff(x) for x in q]); Lv=L0.diff(v)
# For LX=-2f I, Div(LX#Z) - 2 B_Z^*LX = -2 grad f.(trZ I-Z) + 2f Div(trZ I-Z).
# The Z derivatives cancel. Removing -2f(trZ I-Z) from LZ adds another -2 grad f contraction.
N=v*A+(LZ+2*f*(tr(Z)*I-Z))
dv=S.Matrix(S.symbols('u:3'))
Div=S.Matrix([sum(N[i,j].diff(h)*q[j]+N[i,j].diff(v)*dv[j]+
                 sum(N[i,j].diff(q[l])*B[j,l] for l in range(3)) for j in range(3)) for i in range(3)])
res=-4*f.diff(h)*(tr(Z)*I-Z)*q+Div-2*A*(dv-Z*q)-inner(A,Z)*q-v*Lq-Lv*q
check(LX+2*f*I, res.applyfunc(S.expand))
print("Full 3D component residual passed for f=1+phi², G=phi X², W=phi X²")

