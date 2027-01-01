from itertools import combinations,product,permutations
from collections import Counter
def det(a):
    return sum((-1)**sum(p[i]>p[j] for i in range(len(a)) for j in range(i+1,len(a)))
               for p in permutations(range(len(a))) if all(a[i][p[i]] for i in range(len(a))))
A=[]
for i in range(3):  # pair i omits reader i
    for d in range(2):A.append([int(i==j) for j in range(3)]+[1-d,d,1])
    A.append([int(i!=j) for j in range(3)]+[1,1,1])
counts=[]
for s in range(2,7):
    h=Counter()
    for I in combinations(range(9),s):
        for J in combinations(range(6),s):
            a=[[A[i][j] for j in J] for i in I]
            v=abs(det(a));h[v]+=1
            assert v<=2
            if v==2:
                assert [x for x in product(range(2),repeat=s) if any(x) and all(sum(t*b for t,b in zip(x,row))%2==0 for row in a)]==[(1,)*s]
                assert s+int(5 in J) in (3,5)
    counts.append(tuple(h[i] for i in range(3)))
assert counts==[(282,258,0),(882,794,4),(855,1029,6),(351,405,0),(84,0,0)]
# A nonintegral vertex for unit resources is half on each reciprocal pair.
print('Minor counts',counts)
for bits in product(range(2),repeat=6):
    x=dict(zip(permutations(range(3),2),bits))
    pair=[x[i,(i+1)%3]^x[i,(i+2)%3] for i in range(3)]
    final=sum(x[i,(i+1)%3] for i in range(3))%2
    for i in range(3):
        u=(i+1)%3;v=(i+2)%3
        kept=x[u,i]^x[v,i]
        r=kept^pair[u]^final
        assert (r,r^pair[i])==(x[i,u],x[i,v])
print('All 64 private-memory executions passed.')

