"""Independent test of the last-panel uniqueness proof, §§3.4–3.6.
Use all rows through the partition step to isolate this part of the proof.
The independent row-basis and pricing tests are in rounds8.py.
"""
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from math import prod
from random import Random
from fractions import Fraction as F
def params(k,r):
    h=2
    while (r+1)*(2**(h-1))<=k:h+=1
    assert (r+1)*2**(h-2)<=k<(r+1)*2**(h-1)
    a=F(h*2**(r-1),1+(2**(r-1)-1)*h)
    return h,2**(h-1),a
def split(table,r):
    k=len(table);m=len(table[0])
    h,q,a=params(k,r)
    # Anchor is implicitly positive.
    survivors=set(range(m))
    cells=[list(range(k))]
    for _ in range(r-1):
        chosen=set()
        for cell in cells:
            for i in sorted(survivors):
                pos=sum(table[j][i] for j in cell)
                if min(pos,len(cell)-pos)>=q:
                    chosen.add(i);break
        if not chosen:break
        nxt=[]
        for cell in cells:
            d={}
            for j in cell:d.setdefault(tuple(table[j][i] for i in chosen),[]).append(j)
            nxt.extend(d.values())
        cells=nxt
        survivors-=chosen
    for cell in cells:
        for i in survivors:
            pos=sum(table[j][i] for j in cell)
            assert min(pos,len(cell)-pos)<q
    return cells
def marginal(c,h):
    return tuple(sum(prod(row[i] for i in s) for row in c)
                 for j in range(1,h+1) for s in combinations(range(len(c[0])),j))
def main():
    # Directly prove injectivity in small final cells by brute force.
    cnt=0
    for m,h,kmax in [(4,2,6),(4,3,6)]:
        for k in range(1,kmax+1):
            keys=set();q=2**(h-1)
            for c in combinations_with_replacement(product(range(2),repeat=m),k):
                if any(min(sum(v),k-sum(v))>=q for v in zip(*c)):continue
                key=marginal(c,h)
                assert key not in keys
                keys.add(key);cnt+=1
    print('Distinct admissible final cell multisets checked',cnt)
    for k,v in [(4,['3','4/3','8/7','1']),(6,['3','3/2','8/7','16/15']),(8,['4','3/2','6/5','16/15'])]:
        assert [str(params(k,i)[2]) if i<k else '1' for i in range(1,5)]==v
    rng=Random(83111);tests=0
    for k in range(2,34):
        for r in range(1,k):
            for _ in range(3):
                m=17
                split([[rng.randrange(2) for _ in range(m)] for j in range(k)],r);tests+=1
            # Extremal example. Each candidate splits off exactly q columns.
            h,q,a=params(k,r)
            table=[[int(i*q<=j<(i+1)*q) for i in range(r+1)] for j in range(k)]
            split(table,r);tests+=1
    print('Partition tests',tests,'and all tabulated exponents passed.')
if __name__=='__main__':main()

