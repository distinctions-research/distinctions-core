"""Replays for the changing two-carrier code and the small signal limit."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import numpy as np

def gate(h, a, b):
    opposite = int(h == 0)
    if a ^ b == opposite:
        return a, 3*h
    return int(h < 0), 3*h+2*a-1

def sharp_gate(h,u,v):
    if h is None:
        if u!=v:return u,None
        return u,(u,0)
    b,i=h
    return (u,(b,3*i+1)) if u==v else (1-b,(b,3*i+2*u))

def sharp():
    levels={None}
    for t in range(1,11):
        cols=set()
        for h in levels:
            for u,v in product(range(2),repeat=2):
                y,k=sharp_gate(h,u,v)
                assert (y,k) not in cols
                cols.add((y,k))
                if u^v==int(h is None):
                    assert y==u and k==sharp_gate(h,1-u,1-v)[1]
                elif h is None:assert (y,k)==(u,(u,0))
                else: assert y==1-h[0] and k[0]==h[0]
        levels={k for _,k in cols}
        assert len(levels)==1+2*3**(t-1)
    print('Sharp joint support, opposite outputs and orthogonal columns through 10 visits OK')

def reset_table():
    for mode,b in product(range(2),repeat=2):
        out=[]
        for x,site in product(range(2),repeat=2):
            pair=[x,x^mode]; pair[site]=b
            if pair[0]^pair[1]!=mode:out.append((tuple(pair),x))
        assert len(out)==2
        if mode:
            assert set(out)=={((b,b),0),((b,b),1)}
        else:
            assert set(out)=={((0,1),1-b),((1,0),1-b)}
    print("Four reset tables including both possible original letters verified")

def stationary():
    for N in range(1,11):
        radius=(3**(N-1)-1)//2
        col=set()
        for h in range(-radius,radius+1):
            for a,b in product(range(2),repeat=2):
                y,k=gate(h,a,b)
                assert (y,k) not in col
                col.add((y,k))
                if a^b==int(h==0): assert (y,k)==(a,3*h)
                elif h: assert y==int(h<0)
                else: assert (k>0)==bool(a)
        assert len({k for _,k in col})==3**N
    print('Stationary isometry and reachable dimensions through 10 visits OK')

def bellman():
    # Posterior q = P(b=1), departure clock. Fixed hidden b.
    V={q:Q(0) for q in [Q(0),Q(1,2),Q(1)]}
    for m in range(1,101):
        nextV={}
        for q in V:
            P=Q(1,2)+(1-q)*V[0]+q*V[1]
            E=min(q,1-q)+V[q]
            assert (q==Q(1,2) and (m==1 or P<E)) or (q!=Q(1,2) and E<P)
            nextV[q]=min(P,E)
        V=nextV
        assert V[Q(1,2)]==Q(1,2)
    print("All optimal actions through 100 departures verified")

def length(t,j):
    # Page 6 rounds the square root DOWN, then enforces a floor of four.
    return 1 << max(2, isqrt(t // (1+j)).bit_length() - 1)

def bounds():
    assert length(4096, 0) == 64 and length(4095, 0) == 32
    assert length(4096, 3) == 32 and length(4095, 3) == 16
    # The location of the probe is random. Enumerate each block's possibilities.
    for L in [4,8,16]:
        for path in product(range(2),repeat=L):
            count=sum(path)
            err=0
            for i,new in enumerate(path):
                err+=sum(path[:i])+sum(x!=new for x in path[i+1:])
            assert err<=2*L*count
    for t in range(4,20001):
        for j in [0,1,t//2,t-1]:
            L=length(t,j)
            assert L >= 4 and L & (L - 1) == 0
            assert L == 4 or L*L*(1+j) <= t
            assert t < 4*L*L*(1+j)
            assert 2*L>=length(t+L,j)
            assert L-1 >= (2*L).bit_length()-1
    for H in range(1,501):
        for probes in range(H+1):
            lower=Q(probes,4)+Q((H-probes)**2,4*H*(probes+1))
            assert lower*lower>=Q(H,1024)
    print("Uniform probe bound on every binary block of length 4, 8, 16 and gap bounds OK")

def sample():
    # The Hilbert space is the three pairs, dimension 64, including their singlets.
    # Positive Gauss quadrature integrates the degree-6 spherical polynomials.
    eye=np.eye(2); I=np.eye(4)
    Z=np.diag([1,-1]); X=np.array([[0,1],[1,0]])
    Y=np.array([[0,-1j],[1j,0]])
    kron=np.kron
    def R(n,d):
        P=(eye+n[0]*X+n[1]*Y+n[2]*Z)/2
        return (kron(P,P)+d*kron(eye-P,eye-P)+(1-d)*(kron(P,eye-P)+kron(eye-P,P))/2)/2
    z,w=np.polynomial.legendre.leggauss(5)
    dirs=[(np.array([(1-t*t)**.5*np.cos(phi),(1-t*t)**.5*np.sin(phi),t]),wt/32)
          for t,wt in zip(z,w) for phi in np.arange(16)*np.pi/8]
    def endpoints(d):
        avg=sum(wt*R(n,d) for n,wt in dirs)
        A=B=0
        for n,wt in dirs:
            P,Q=R(n,d),R(-n,d)
            O=wt*kron(P,Q); A=A+kron(O,(P+Q)/2); B=B+kron(O,avg)
        return A,B
    A,B=endpoints(0)
    mineig=np.linalg.eigvalsh(A)[0]
    assert np.allclose(A,B,atol=1e-13) and mineig>1e-6
    print("At zero, minimum full block eigenvalue",round(mineig,10))
    for d in [0.08,0.04,0.02,0.01]:
        A,B=endpoints(d)
        tau=(1-6*d*d)*A+6*d*d*B
        def trace_dist(U,V):return np.abs(np.linalg.eigvalsh(U-V)).sum()/2
        assert abs(trace_dist(A,tau)/(6*d*d*trace_dist(A,B))-1)<1e-8
        assert np.linalg.eigvalsh(tau)[0]>0
        print(f"d={d:.3f}   trace distance divided by d, d^3: {trace_dist(A,B)/d:.8f}, {trace_dist(A,tau)/d**3:.8f}")

def entropy():
    from math import log2
    def H(seq):
        return -sum(x*log2(x) for x in seq if x>0)
    for p in (.01,.1,.5,.9,1.):
        a=p/2
        pi=(1-a,a/2,a/2)
        states={None:1.}
        for N in range(1,10):
            arr={}
            for s,v in states.items():
                if s is None:
                    children=(None,(0,0),(1,0))
                else:
                    b,i=s
                    children=((b,3*i+1),(b,3*i),(b,3*i+2))
                for child,prob in zip(children,pi):arr[child]=arr.get(child,0.)+prob*v
            states=arr
            assert len(states)==1+2*3**(N-1)
            lo=(N-(1-(1-a)**N)/a)*H(pi)
            assert lo-1e-10<=H(states.values())<=lo+2+H([a,1-a])/a+1e-10
    print('Entropy sandwich for 45 finite active-helper ensembles OK')

if __name__=="__main__":
    reset_table(); sharp(); stationary(); bellman(); bounds(); entropy(); sample()

