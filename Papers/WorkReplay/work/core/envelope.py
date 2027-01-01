"""First feasible cuts from arbitrary balance. Check minimality without path selection."""
from order import heights,metric,bad,guard,swap,state
from itertools import combinations
from collections import Counter
def profiles(n,k):
    d=metric(n,k)
    def repair(w):
        h=heights(w)[:-1]
        target=[max(h[j]-d[(i-j)%n] for j in range(n)) for i in range(n)]
        assert not bad(state(target),k)
        c=[(v-u)//2 for u,v in zip(h,target)]
        assert all(v==u+2*a and a>=0 for u,v,a in zip(h,target,c))
        return c
    cache={}
    def check(w):
        if w not in cache:
            c=repair(w)
            if not bad(w,k):assert sum(c)==0
            else:
                outcomes=[]
                for i in range(n):
                    if guard(w,i,k):
                        v=swap(w,i)
                        r=repair(v)
                        assert all(b+int(i==j)>=a for j,(b,a) in enumerate(zip(r,c)))
                        if c[i]:
                            assert sum(r)==sum(c)-1
                            outcomes.append(1+check(v))
                assert min(outcomes)==sum(c)
            cache[w]=sum(c)
        return cache[w]
    for js in combinations(range(n),n//2):
        w=''.join('1' if j in js else '0' for j in range(n))
        check(w)
    counts=Counter(cache.values())
    return len(cache),counts[0],max(counts),cache['1'*(n//2)+'0'*(n//2)]
if __name__=='__main__':
    print('N k   words  stable  worst minimum  segregated')
    for k in (2,3):
        for n in range(8,17,2):
            print(n,k,*profiles(n,k))

