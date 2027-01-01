"""Exact exchange plus unbounded order terms, and the Schur spin probabilities."""
from math import comb,log
import numpy as np
from scipy.linalg import eigh
from scipy.special import gammaln,logsumexp
from figures import rate

def spin(n):
    m=np.arange(n,-n-1,-2)
    up=np.diag(np.sqrt((n-m[1:])*(n+m[1:]+2))/2,1)
    return [up+up.T,-1j*(up-up.T),np.diag(m)]
pauli=spin(1)
def weights(L):
    return {1<<l: .1/(1<<l)**1.5 for l in range(2,L.bit_length())}
def fdiag(L,m):
    # Krawtchouk recurrence from (1+x)^((L+m)/2)(1-x)^((L-m)/2)
    k0,k1=1,m
    weights_r={2:.65,**weights(L)}
    s=0.
    for r in range(2,L+1):
        k0,k1=k1,(m*k1-(L-r+2)*k0)//r
        if r in weights_r:s+=weights_r[r]*(k1/comb(L,r))
    assert k1==(-1)**((L-m)//2)
    return s
def chi(L):
    return 3+L*((.75**2+2*.1**2)/comb(L,2)+sum(c**2/comb(L,r) for r,c in weights(L).items()))
def run(L,times):
    # Trace out untouched halves by the Bell identity, then split off the first
    # site and decompose the remaining L-1 into total spin sectors.
    N=L-1; out=np.zeros(len(times)); total=0; e0=np.inf; var=0.
    f={m:fdiag(L,m) for m in range(-L,L+1,2)}
    for l in range(N//2+1):
        m=N-2*l
        wt=(comb(N,l)-(comb(N,l-1) if l else 0))/(2**(L+1))
        P=[np.kron(a,np.eye(m+1)) for a in pauli]
        S=[a+np.kron(np.eye(2),b) for a,b in zip(P,spin(m))]
        A=sum(a@a for a in S)
        D=-sum(np.kron(a,b) for a,b in zip(pauli,S))
        corr=.1*(A-3*L*np.eye(len(A)))/(L-1)+L*np.diag([f[round(v)] for v in S[2].diagonal()])
        G=D+np.kron(np.eye(2),corr)
        e,U=eigh(G,driver='evd')
        e0=min(e0,1+e[0]/L)
        total+=wt*len(e)
        var+=wt*(e@e)/L
        matrix=sum(abs(U.conj().T@np.kron(np.eye(2),a)@U)**2 for a in P)
        for k,t in enumerate(times):
            z=np.exp(1j*e*t)
            out[k]+=wt*np.vdot(z,matrix@z).real
    assert abs(total-1)<1e-12
    assert abs(var-chi(L))<1e-9
    y=(1+out)/4
    assert abs(y[0]-1)<1e-10 and (y>=-1e-9).all() and (y<1+1e-9).all()
    return e0,var,y
def spinrate(L,R):
    j=np.arange(L//2+1);p=(1+R)/2
    logmult=gammaln(L+1)-gammaln(L//2-j+1)-gammaln(L//2+j+1)+np.log((2*j+1)/(L//2+j+1))
    adj=np.log(2*j+1) if R==0 else np.log(-np.expm1((2*j+1)*np.log((1-p)/p))) - np.log(1-(1-p)/p)
    logprob=logmult+(L//2+j)*log(p)+(L//2-j)*log(1-p)+adj
    assert abs(logsumexp(logprob))<1e-8
    ratio=logprob+L*rate(2*j/L,R)
    assert ratio.min()>-2*np.log(L+1)-1e-7 and ratio.max()<np.log(L+1)+1e-7
    return -logsumexp(logprob[2*j/L>=.625])/L
if __name__=="__main__":
    ts=np.array([0.,.35,.70,1.05])
    print("t",ts,"limit",np.cos(ts)**2)
    print("L minimum_H chi match(t)")
    errors=[]
    for L in [8,16,32,64,128]:
        e,v,y=run(L,ts)
        print(L,round(e,7),round(v,7),y)
        if L>=16:assert e>0
        errors.append(np.max(abs(y-np.cos(ts)**2)))
    assert errors[-1]<errors[0]
    for R in (0.,.4):
        print('r = 5/8, R',R,'limiting exponent',rate(.625,R))
        for L in [128,1024,8192,65536]:
            a=spinrate(L,R); print('L',L,'observed tail exponent',a)
        assert abs(a-rate(.625,R))<.0004
