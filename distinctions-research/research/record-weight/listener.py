"""An equal-length receiver. Exact finite flight for a directed one-slot sender.
There is no prescribed mismatch profile in the evolved matrix.
The symmetric-power compression is on whole (signal, reference) slots.
The two unused levels of each Bell pair decouple for this directed example.
"""
import math
import numpy as np
from scipy.integrate import quad
from scipy.sparse import coo_matrix,bmat,identity
from scipy.sparse.linalg import expm_multiply
from rotation import word
from scipy.special import gammaln
d=.50
T=.45
def q(t,s):return .5*np.sin(d-s*t)**2
def price(s):return quad(lambda t:q(t,s)/(1+q(t,s)),0,T,epsabs=1e-13)[0]
c2=math.pi/(price(-1)-price(1))
c=math.sqrt(c2)
assert abs(np.exp(1j*c2*(price(-1)-price(1)))+1)<1e-12
print('fixed phase-choice c^2',c2)
def pairstate(n):
    wt=np.array(list(word(n)));index={a:i for i,a in enumerate(word(n))}
    # Single-slot comparison is |01 minus 10><01 minus 10| / 2.
    rows=[];cols=[];entries=[]
    for j,u in enumerate(wt):
        rows.append(j);cols.append(j);entries.append((u[1]+u[2])/2)
        for a,b in [(1,2),(2,1)]:
            if u[b]==0:continue
            y=u.copy();y[b]-=1;y[a]+=1
            rows.append(index[tuple(y)]);cols.append(j)
            entries.append(-.5*np.sqrt((1+u[a])*u[b]))
    D=len(wt)
    C=coo_matrix((entries,(rows,cols)),shape=(D,D)).tocsr()
    g=wt@np.array([1,1,-1,-1])
    amp=np.exp(.5*(gammaln(n+1)-gammaln(wt+1).sum(axis=1))-n*np.log(2))-0j
    psi=amp*np.exp(-1j*d*(wt@np.array([1,-1,1,-1])))
    assert abs(np.vdot(psi,psi)-1)<1e-10
    assert abs(np.vdot(psi,C@psi)/n-q(0,1))<1e-10
    return C,g,psi
def finite(n,c):
    from scipy.sparse import diags
    C,g,psi=pairstate(n)
    D=len(psi);I=identity(D,format="csr")
    coh=[]; errs=[];pop=[]
    for s in [1,-1]:
        H=diags(s*g,dtype=float)
        # Exact active block on ready W and excited vacuum. Bypass free.
        Htot=bmat([[H+c*c*I,c*np.sqrt(n)*I],[c*np.sqrt(n)*I,H+n*I+C]],format="csr")
        initial=np.r_[psi,0*psi]
        v=expm_multiply(-1j*T*Htot,initial)
        free=np.exp(-1j*T*s*g)*psi
        ideal=np.exp(-1j*c*c*price(s))
        err=np.linalg.norm(v-np.r_[ideal*free,0*psi])
        assert abs(np.vdot(v,v)-1)<3e-9
        assert err<=(2*c+T*(c**3+2*c+c*c/2))/np.sqrt(n)+1e-9
        errs.append(err);pop.append(np.linalg.norm(v[D:])**2)
        coh.append(np.vdot(free,v[:D]))
    # Lower bound on trace distance from the off-diagonal controller signal.
    return [max(errs),max(pop),abs(coh[0]-coh[1])/2]
for coupling in [1.,c]:
    for n in [4,8,16,24,32,48]:
        print("N",n,"c",round(coupling,4),"active vector error, active excitation, distance witness",
              *np.round(finite(n,coupling),7),flush=True)
# On m symmetric excitations, J_- is a single Dicke ladder matrix element.
# Check the exact one-slot lift and the reduced block in the full number basis.
for n in range(1,8):
    J=sum(np.kron(np.eye(2**i),np.kron([[0,1],[0,0]],np.eye(2**(n-i-1)))) for i in range(n))
    h=np.array([x.bit_count() for x in range(2**n)])
    M=np.diag(h)
    K=np.block([[c2*M,c*J.T],[c*J,n*np.eye(2**n)]])
    assert np.linalg.eigvalsh(K)[0]>-1e-8
    for j in range(1,n+1):
        x=(h==j)/np.sqrt(math.comb(n,j))
        y=(h==j-1)/np.sqrt(math.comb(n,j-1))
        assert np.linalg.norm(J@x-np.sqrt(j*(n-j+1))*y)<1e-10
# Product-state version. Coherence here includes c² M in the bypass block.
for s in [1,-1]:
    z=np.exp(1j*c2*(T-price(s)))
    assert abs((1+(z-1)/100000)**100000-np.exp(z-1))<3e-5
print('One-slot positivity, Dicke ladder and dilute product limit passed.')


# Cross-check without any symmetric-power or one-excitation reduction.
# Fix the direction s, which is conserved by the directed sender.
def direct(n):
    from scipy.linalg import expm
    def lifted(a):
        return sum(np.kron(np.eye(len(a)**i), np.kron(a,np.eye(len(a)**(n-i-1)))) for i in range(n))
    number=lifted(np.diag([0.,1.]))
    jm=lifted(np.array([[0.,1.],[0.,0.]]))
    # A logical even-parity qubit from each Bell pair spans the full orbit.
    w=np.array([1,1])/np.sqrt(2)
    v=w*np.exp(-1j*np.array([d,-d]))
    single=np.kron(w,v)
    minus=np.array([0,1,-1,0])/np.sqrt(2)
    Q=lifted(np.outer(minus,minus))
    Z=lifted(np.diag([1,1,-1,-1]))
    psi=single
    for _ in range(n-1):psi=np.kron(psi,single)
    exc=np.array([k.bit_count()==1 for k in range(2**n)])/np.sqrt(n)
    x=np.kron(exc,psi)
    y=np.r_[x,0*x]
    coh=[];errs=[];pop=[]
    for s in [1,-1]:
        A=np.kron(np.eye(2**n),s*Z)
        H=np.block([[A+c2*np.kron(number,np.eye(4**n)),c*np.kron(jm.T,np.eye(4**n))],
                    [c*np.kron(jm,np.eye(4**n)),A+np.kron(np.eye(2**n),Q+n*np.eye(4**n))]])
        active=expm(-1j*T*H)@y
        free=expm(-1j*T*A)@x
        coh.append(np.vdot(free,active[:len(x)]))
        errs.append(np.linalg.norm(active-np.exp(-1j*c2*price(s))*np.r_[free,0*free]))
        pop.append(np.linalg.norm(active[len(x):])**2)
    return [max(errs),max(pop),abs(coh[0]-coh[1])/2]
for n in [1,2]:
    assert np.allclose(direct(n),finite(n,c),atol=1e-10,rtol=0)
print('Uncompressed tensor-space cross-check passed.')
