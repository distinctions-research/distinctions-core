"""Deterministic checks for the repeated encounter law. NumPy and SciPy."""
from math import ceil, isfinite
from random import Random
from functools import reduce
from operator import xor
import numpy as np
from scipy.integrate import solve_ivp

def coordinates(gaps):
    return np.cumsum([0.,*gaps])

def guards(R,L,C,i,j,k):
    # Direct incoming observation on a circle, ignoring all sheet labels.
    # Distances to the right, excluding the arriving pair itself.
    rest=[((x-R[i])%C,'R') for h,x in enumerate(R) if h!=i]
    rest+=[((x-L[j])%C,'L') for h,x in enumerate(L) if h!=j]
    rest.sort()
    left=''.join(t for _,t in rest[-k:])
    right=''.join(t for _,t in rest[:k])
    return (left=='R'*k and right=='L'*k, left=='L'*k and right=='R'*k)

def schedule(R,L,C,k):
    n,m=len(R),len(L)
    first=[];last=[]
    for i in range(n):
        for j in range(m):
            a,b=guards(R,L,C,i,j,k)
            if a:first.append((i,j))
            if b:last.append((i,j))
    return first,last

def tight():
    print("Sharp sweep duration. One enlarged right gap. tau=1.")
    rng=Random(34029)
    for k in range(2,7):
        n=m=k+3
        def tiny():return 1+rng.random()*1e-6
        R=coordinates([k+1e-4]+[tiny() for i in range(n-2)])
        L=coordinates([tiny() for j in range(m-1)])
        C=R[-1]+L[-1]+.1
        first,last=schedule(R,L,C,k)
        assert (1,m-1) in last
        assert (0,m-1) in last
        print(f"k={k}, slack={R[-1]+L[-1]-(n+m-2):.7f}, false closes={len(last)-1}")

def cycle(R,L,C,k,show=True):
    n,m=len(R),len(L)
    first,last=schedule(R,L,C,k)
    assert first==[(n-1,0)] and last==[(0,m-1)]
    # Relative speed 1. Generate events from trajectories for the audit only.
    start=-.123456
    initial=[((x+start/2)%C,i) for i,x in enumerate(R)]
    initial += [((y-start/2)%C,n+j) for j,y in enumerate(L)]
    rows=[i for _,i in sorted(initial)]
    orig_rows=rows[:]
    rng=Random(841)
    S=[rng.randrange(2) for _ in rows]  # display immediately after row id
    def contrasts():
        return {a:S[a]^S[rows[z-1]] for z,a in enumerate(rows)}
    D=contrasts()
    if reduce(xor,[D[i] for i in range(n)])==0:S[n-1]^=1
    D=contrasts()
    if reduce(xor,[D[i] for i in range(n)])==0:
        # Flip a display at a boundary of the two kinds to test both settings.
        a=next(a for z,a in enumerate(rows) if (a<n)!=(rows[(z+1)%len(rows)]<n))
        S[a]^=1;D=contrasts()
    assert reduce(xor,[D[i] for i in range(n)])==1
    orig=S[:];cargo=list(range(n+m))
    events=[]
    for i,x in enumerate(R):
        for j,y in enumerate(L):
            gap=y-x
            s0=ceil((start-gap)/C)
            for s in range(s0,s0+4):events.append((gap+s*C,i,j,s))
    events.sort()
    assert min(q[0]-p[0] for p,q in zip(events,events[1:]))>1e-10
    O={};Z={}
    for t,i,j,s in events:
        a=i;b=n+j;u=rows.index(a);v=(u+1)%len(rows)
        assert rows[v]==b
        left=[rows[(u-z)%len(rows)]<n for z in range(1,k+1)]
        right=[rows[(v+z)%len(rows)]<n for z in range(1,k+1)]
        op=all(left) and not any(right)
        cl=not any(left) and all(right)
        assert (op,cl)==guards(R,L,C,i,j,k)
        old=S[a]
        S[a],S[b]=S[b],S[rows[u-1]]^S[a]^S[b]
        rows[u],rows[v]=rows[v],rows[u]
        if op:O[s]=old
        if cl:Z[s]=S[b]
        if (op and old)^(cl and S[b]):cargo[a],cargo[b]=cargo[b],cargo[a]
        assert contrasts()==D
    assert all(O[s]==Z[s] for s in O.keys()&Z.keys())
    assert all(O[s]!=O[s+1] for s in O if s+1 in O)
    assert len(O)==len(Z)==4 and S==orig and cargo==list(range(n+m))
    assert all(rows[(rows.index(orig_rows[0])+i)%len(rows)]==a for i,a in enumerate(orig_rows))
    if show:
        print(f"Overlapping turns n={n} m={m} k={k} period={C:.6f}, duration={R[-1]+L[-1]:.6f}")
        print("  Relative-speed units. Openings",O,"closings",Z)
        print(f"  {len(events)} events, every contrast checked, all displays and cargo restored.")

def late_gap_report(e60, e120, e240):
    # CPU kernels differ in the last digits of the converged solution.
    # Check each absolute error before rounding for the transcript.
    limit = 1e-11
    for t, error in ((60, e60), (120, e120), (240, e240)):
        if not isfinite(error) or not 0 <= error <= limit:
            raise ArithmeticError(f"Max gap error at t={t} outside [0, {limit:g}]: {error!r}")
    return f"  max gap errors at t=60,120,240 each <= {limit:g}"


def formation(N,C,alpha,vstar,seed):
    rng=np.random.default_rng(seed)
    # Same-direction gap indexing follows the direction of travel.
    v=vstar+rng.uniform(.04,.18,N)
    slow=rng.integers(N)
    v[slow]=vstar
    h=vstar/alpha
    target=np.full(N,h);target[slow]+=C-N*h
    g0=rng.uniform(.7,1.3,N);g0*=C/sum(g0)
    def f(t,g):
        w=np.minimum(v,alpha*g)
        return np.roll(w,-1)-w
    sol=solve_ivp(f,(0,240),g0,rtol=1e-11,atol=1e-12,max_step=.15,dense_output=True)
    assert sol.success
    G=sol.y.T
    assert abs(G.sum(axis=1)-C).max()<1e-9
    assert G.min()>0
    def integral(g):
        u=v/alpha
        return (.5*alpha*np.minimum(g,u)**2+v*np.maximum(g-u,0)-vstar*g).sum(axis=-1)
    energy=integral(G)-integral(target)
    assert np.max(np.diff(energy))<1e-10
    assert np.max(np.abs(G[-1]-target))<1e-9
    print(f"  N={N}, unique slowest row {slow}, h={h:.6f}, guard={target[slow]:.6f}")
    def gap_error(t):
        return np.max(abs(sol.sol(t)-target))
    print("  max gap errors t=0,10,30:", *(f"{gap_error(t):.3g}" for t in (0,10,30)))
    print(late_gap_report(gap_error(60), gap_error(120), gap_error(240)))
    # Change origin for auditing the asymptotic state, no change to dynamics.
    return np.roll(target,-slow-1)[:-1],lambda t: np.roll(sol.sol(t),-slow-1)[:-1]

def main():
    tight()
    rng=Random(40)
    for k in [2,3,4]:
        n,m=k+7,k+5
        C=max(n,m)+k-1+.04
        R=coordinates([1+rng.random()*1e-4 for _ in range(n-1)])
        L=coordinates([1+rng.random()*1e-4 for _ in range(m-1)])
        cycle(R,L,C,k)
    print("Feedback formation from positive disordered initial spacings.")
    C=15.2
    r,active_r=formation(14,C,1.,1.,75)
    l,active_l=formation(12,C,1.,1.0013,80)
    # Every possible contact alignment for independently sampled earlier
    # shapes. The exact limiting schedule is checked separately below.
    times=(42,44,46,48,50,55,60)
    for tr in times:
        for tl in times:
            a,b=schedule(coordinates(active_r(tr)),coordinates(active_l(tl)[::-1]),C,2)
            assert a==[(13,0)] and b==[(0,11)]
    print("  Independent prelimit shape pairs checked over all contact alignments:",len(times)**2)
    cycle(coordinates(r),coordinates(l[::-1]),C,2)
    print("Multiple equally slow carriers can keep multiple gaps indefinitely.")
    RR=coordinates([1.]*4+[2.5]+[1.]*4)
    f,z=schedule(RR,RR,13.,2)
    assert len(f)==len(z)==4
    print("  Two long gaps per train. Local openings",f,"local closes",z)

if __name__=="__main__":main()
