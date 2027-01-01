"""Coordinate curvature check independent of the reduced clock equations."""
import sympy as s
t,x,y,z=s.symbols('t x y z',positive=True)
coords=(t,x,y,z); n=range(4)
def geometry(metric):
    d=lambda a,i:s.diff(a,coords[i])
    G=[[[s.factor((int(k==l)*d(metric[l],j)+int(k==j)*d(metric[j],l)-int(j==l)*d(metric[j],k))/(2*metric[k])) for l in n] for j in n] for k in n]
    def ri(i,j,k,l):
        return d(G[i][l][j],k)-d(G[i][k][j],l)+sum(G[i][k][a]*G[a][l][j]-G[i][l][a]*G[a][k][j] for a in n)
    R=s.Matrix(4,4,lambda j,l:s.factor(sum(ri(i,j,i,l) for i in n)))
    return R,ri
b=s.Function('b')(x);f=s.Function('f')(x);u=s.Function('u')(t,x,y,z)
def diag(u,b,f):return [-u**(-2),u**(-2),b**2/u**2,f**2/u**2]
g=diag(u,b,f)
R,_=geometry(g)
D=lambda a:s.diff(a,t)+s.diff(a,x)
null=R[0,0]+2*R[0,1]+R[1,1]
theta=u**2*D(s.log(b*f/u**2))
assert s.simplify(u**2*D(theta)+u**4*null+u**4*sum(D(s.log(a/u))**2 for a in (b,f)))==0
assert s.simplify(R[0,1]-2*s.diff(u,t,x)/u)==0
assert s.simplify(R[1,2]-2*(s.diff(u,x,y)-s.diff(b,x)/b*s.diff(u,y))/u)==0
print("Mixed rows and focusing identity for arbitrary positive u(t,x,y,z), b(x), f(x) passed.")
u0=s.Function('w')(x)
aa=s.diff(f,x)/f;vv=s.diff(u0,x)/u0
R,_=geometry(diag(u0,f,f))
assert s.simplify((R[0,0]+R[1,1])/2-(s.diff(vv,x)+vv**2-s.diff(aa,x)-aa**2))==0
assert s.simplify(R[0,0]+R[2,2]/f**2-(2*vv*aa-s.diff(aa,x)-2*aa**2))==0
assert s.simplify(-R[0,0]-(s.diff(vv,x)+vv**2+2*aa*vv-3*vv**2))==0
patch=x**s.Rational(3,4);rate=x**s.Rational(1,4)
for v in (rate, s.Integer(1)):
    g=diag(v,patch,patch)
    R,ri=geometry(g)
    scalar=s.simplify(sum(R[i,i]/g[i] for i in n))
    if v==rate:
        assert R==s.zeros(4)
        K=s.simplify(sum(ri(i,j,k,l)**2*g[i]/(g[j]*g[k]*g[l]) for i in n for j in n for k in n for l in n))
        assert K==3/(4*x**3)
        print("Taub patch Ricci = 0, curvature square =",K)
    else:
        assert scalar==-3/(8*x**2)
        print("Same propagation data with unit lapse, scalar curvature =",scalar)
for a in (.8,1.,1.2):
    print(a,a**.75,a**(-.25),.75*a**(-3))
c=s.Function('c')(y,z)
R,_=geometry(diag(f*c,f,f))
assert s.simplify(f**2*R[0,0]+R[2,2]+f**2*s.diff(s.log(f),x,2)-2*s.diff(c,y,2)/c)==0
print("Transverse test on radially normalized product passed.")
