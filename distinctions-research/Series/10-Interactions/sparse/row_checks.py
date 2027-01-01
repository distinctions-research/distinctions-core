"""Verify the intended linear solution subspaces against the actual sparse rows."""
from pathlib import Path
import sys
from algebra5 import canonical, dependencies, program
from path5 import _layout, _check_shape, _rank

def split(target, sources):
    # Express the target as a sum of linear combinations of each source's rows.
    basis={}
    k=len(sources)
    for i,word in enumerate(sources):
        for entry in word:
            a=entry
            parts=[0]*k
            parts[i]=entry
            while a:
                ix=a.bit_length()
                if ix not in basis:
                    basis[ix]=(a,parts)
                    break
                m,w=basis[ix]
                a ^= m
                parts=[x^y for x,y in zip(parts,w)]
    out=[[] for _ in sources]
    for a in target:
        parts=[0]*k
        while a:
            m,w=basis[a.bit_length()]
            a ^= m
            parts=[x^y for x,y in zip(parts,w)]
        for dst,b in zip(out,parts):
            dst.append(b)
    return out

def marked_layout(k):
    names,defs,roots=dependencies(*program())
    dummy=[(s,[s]) for s in names for j in range(k)]
    rows,M,ports,paths,steps,gates=_layout(names,defs+dummy,roots)
    # Remove dummy defining uses. Their interiors stay in the paths as
    # ordinary copies. A fresh masked check now uses the free endpoint.
    r=list(rows)
    for u,j in gates.items():
        if j is not None and j[0]>=len(defs):r[u]=1<<u
    mats=[]
    for typ in range(max(k,1)):
        mat=r.copy()
        for j in range(len(dummy)):
            idx=2*(len(defs)+j)
            mat.append((1<<len(mat)) | ((1<<idx) if j%k!=typ else 0))
        _check_shape(mat)
        mats.append(mat)
    return mats,M,defs,paths,steps

def verify(layout,counts):
    mats,M,defs,paths,steps=layout
    k=len(counts) if len(mats)>1 else 0
    n=sum(counts)
    h=min(counts)
    typ=[i for i,count in enumerate(counts) for _ in range(count)]
    sig=canonical(h) if h else {s:() for s in dependencies(*program())[0]}
    values={s:tuple(x&~(1<<h) for x in v)+(0,)*(n-h) for s,v in sig.items()}
    empty=(0,)*n
    local=[empty]*len(mats[0])
    for j,(target,given) in enumerate(defs):
        for index in paths[j]:local[index]=values[target]
        partial=empty
        for idx,word in zip(steps[j],split(values[target],[values[u] for u in given])):
            partial=tuple(x^y for x,y in zip(partial,word))
            local[idx]=partial
        assert partial==values[target]
    if k:
        for j,path in enumerate(paths[len(defs):]):
            # Symbol order must be that in the definition, not the evaluation order.
            s=NAMES[j//k]
            offset=sum(counts[:j%k])
            word=(0,)*offset+values[s][:h]+(0,)*(n-h-offset)
            for idx in path:local[idx]=word
    assert _rank([x for w in local for x in w])==max(0,3*h-1)
    for i,known in enumerate(local):
        want=[]
        for j,kind in enumerate(typ):
            a=mats[kind][i]
            v=0
            while a:
                ix=a.bit_length()-1
                a^=1<<ix
                v^=local[ix][j]
            want.append(v)
        # On the proposed subspace each requested word is locally determined.
        assert _rank(list(known)+want)==_rank(known),(counts,i)
    return M*n-max(0,3*h-1)

NAMES=dependencies(*program())[0]

def sparse_file(m,file):
    out=[]
    for v in m:
        entries=[]
        while v:
            entries.append(str(v.bit_length()))
            v ^= 1<<(v.bit_length()-1)
        out.append(','.join(reversed(entries)))
    path=Path(__file__).with_name(file)
    if '--export' in sys.argv:path.write_text('\n'.join(out)+'\n')
    assert path.read_text().splitlines()==out

if __name__=='__main__':
    layout=marked_layout(0)
    sparse_file(layout[0][0],'Single_9111.csv')
    for n in range(1,11):
        assert verify(layout,(n,))==5467*n+1
    print("All 9111 row decoders factor on the intended subspace at lengths 1 through 10.")
    layout=marked_layout(2)
    # The spare interiors in §12 correspond to the 508 unused defining steps.
    m,M=layout[:2]
    assert M==6994+508
    for i,mat in enumerate(m):sparse_file(mat,f'Mixed_{i}.csv')
    count=0
    for n in range(1,7):
        for p in range(n+1):
            q=n-p
            assert verify(layout,(p,q))==M*n-3*min(p,q)+int(p*q>0)
            count+=1
    print(f"Mixed task rows={len(m[0])}, core={M}, {count} count vectors. All row decoders factor.")
