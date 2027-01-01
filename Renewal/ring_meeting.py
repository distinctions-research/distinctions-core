"""Local operations. No trace labels, lookup of earlier events or elapsed time."""
from ring_legacy import xbit,move

def mix(S,p,h):
    e=1-2*S
    return (h+e*p)%3,(h-e*p)%3

def step(state,j):
    r,s,y,t,b=state
    n=len(y);i=(j+1)%n
    L,S,R=(xbit(s,k) for k in ((j-1)%n,j,i))
    if L==R:return state
    P,H=(j,i) if L!=S else (i,j)
    h1,q=mix(S,t[P],t[H])
    t1=list(t);t1[H],t1[P]=t[P],h1
    k=j if L else i
    if q:b=b^(1<<(k if q==1 else i+j-k))
    return (*move(r,s,y,j),tuple(t1),b)

def verdict(state,j):
    # For inspection only. Exactly the expression in step.
    _,s,y,t,_=state
    i=j+1;L,S,R=(xbit(s,k) for k in ((j-1)%len(y),j,i))
    if L==R:return None
    P,H=(j,i) if L!=S else (i,j)
    return mix(S,t[P],t[H])[1]

