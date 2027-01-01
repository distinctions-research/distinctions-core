"""Excess run lengths for a single isolated active interval.
Level 1,..,d in physical lengths has nonnegative excess. The neutral run
has at least one packet in finite rings. Time unit per allowed variant."""
from itertools import product
from math import comb
import numpy as np
from scipy.sparse import coo_matrix,diags
def levels(k,d):
    if d==1:
        yield (k,)
    else:
        for i in range(k+1):
            for rest in levels(k-i,d-1):yield (i,)+rest
def graph(M,d=3,a=1.,b=1.):
    states=[x for m in range(M+1) for x in levels(m,d)]
    ix={x:i for i,x in enumerate(states)}
    assert len(ix)==comb(M+d,d)
    def edges():
        for i,x in enumerate(states):
            if sum(x)<M:
                for h in (0,d-1):
                    y=list(x);y[h]+=1
                    yield i,ix[tuple(y)],b,a
            for j in range(d-1):
                if x[j]:
                    y=list(x);y[j]-=1;y[j+1]+=1
                    yield i,ix[tuple(y)],b,b
    u,v,r,q=map(np.array,zip(*edges()))
    G=coo_matrix((np.r_[r,q],(np.r_[u,v],np.r_[v,u])),shape=(len(ix),)*2,dtype=float).tocsr()
    return np.array(states),diags(np.asarray(G.sum(axis=1)).ravel())-G

