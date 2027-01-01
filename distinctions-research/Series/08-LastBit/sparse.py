"""Bound every row and column weight by four. One private input per reader.
Each added raw coordinate costs one extra word, each check costs zero.
"""
from last_bit import task,rank,transpose
from pathlib import Path
import csv,sys

def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x &= x-1

def split(rows):
    d=len(rows)
    uses=[list(bits(r^(1<<j))) for j,r in enumerate(rows)]
    assert all((r>>j)&1 for j,r in enumerate(rows))
    sums=[]
    def new(a):
        k=len(uses)
        uses.extend([[],[k,*a]])
        sums.append((k,tuple(a)))
        return k
    for j in range(d):
        while len(uses[j])>3:
            v=uses[j]
            uses[j]=[new(v[:2]),*v[2:]]
    top=len(uses)
    for u in range(top):
        loc=[j for j in range(top) if u in uses[j]]
        k=len(loc)
        if k<=3:continue
        line=[u]
        for _ in range(k-3):line.append(new([line[-1]]))
        for j,v in zip(loc,[u]+line+[line[-1]]):
            uses[j][uses[j].index(u)]=v
    out=[(1<<i)+sum(1<<v for v in a) for i,a in enumerate(uses)]
    return out,sums,(top-d)//2

def verify():
    original=task()[-1]
    out,sums,p=split(original)
    d=len(original);D=len(out)
    assert D==d+2*len(sums) and rank(out)==D
    assert max(r.bit_count() for r in out+list(transpose(out)))<=4
    # Each new word is a function of earlier raw words. Compute the ideal
    # input for a formal basis, then validate every requested parity.
    ideal=[1<<i for i in range(D)]
    for k,a in sums:
        ideal[k]=0
        for u in a:ideal[k]^=ideal[u]
    for j,row in enumerate(out):
        result=0
        for u in bits(row):result^=ideal[u]
        assert result==(original[j] if j<d else ideal[j])
    # At zero check offsets, private check equations determine all
    # new raw coordinates uniquely, even when a definition uses copies.
    assert rank([(out[k+1]^(1<<(k+1)))>>d for k,_ in sums])==len(sums)
    print(f'Sparse task d={D}, N={117+len(sums)}, partial sums={p}, copies={len(sums)-p}. Rank and substitution verified.')
    dest=Path(__file__).with_name("Sparse_task.csv")
    if "--export" in sys.argv:
        with dest.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows([[r>>i&1 for i in range(D)] for r in out])
    with dest.open() as f:
        assert [sum(int(x)<<i for i,x in enumerate(row)) for row in csv.reader(f)]==out
if __name__=="__main__":verify()
