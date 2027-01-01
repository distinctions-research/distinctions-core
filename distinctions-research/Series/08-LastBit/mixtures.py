"""Two matrix pairs. The type masks become extra private check requests."""
from last_bit import task,rank,unit_words,add,mul,witness,compile_task
from functools import reduce
from operator import xor
from pathlib import Path
import sys,csv

def construct(both):
    symbols,gate_list,names,regs,side,tests,rows=task()
    ops=symbols.copy()
    gates=gate_list.copy()
    checks=[tests["d",j] for j in range(len(tests)-8,len(tests))]
    def gate(op,*args):
        z=("z",len(gates))
        gates.append((op,args,z))
        return z
    def init(op):
        ops.append(op)
        return gate(op,"a")
    if both:
        Pa=init("P")
    Qa=init("Q")
    mask=gate("Q",Pa) if both else Qa
    for i in range(1,4):
        op="L"+str(i)
        init(op)
        args,_=checks[-4+i]
        checks[-4+i]=((*args,gate(op,mask)),None)
    if both:checks.append(((Pa,),0)) # skip P test on type 0
    checks.append(((Qa,),1))          # skip Q test on type 1
    names,regs,side,tests=compile_task(ops,gates,checks)
    pos={k:i for i,k in enumerate(names)}
    def build(t):
        rows=[]
        for k in names:
            args,skip=tests.get(k,(side.get(k,()),None))
            cols=() if skip==t else args
            rows.append(reduce(xor,(1<<pos[u] for u in cols),1<<pos[k]))
        assert rank(rows)==len(rows)
        return rows
    mats=[build(0),build(1)]
    assert sum((a^b).bit_count() for a,b in zip(*mats))==1+both
    return ops,gates,names,regs,side,tests,mats

def verify(setup,both,n,p):
    ops,gates,names,regs,side,tests,mats=setup
    types=[0]*p+[1]*(n-p)
    good= p<n and (p>0 or not both)
    W=witness(n)
    zero=(0,)*n
    if both:W["P"]=(1,)+(0,)*(n-1) if good else zero
    W["Q"]=tuple(int(j==p and good) for j in range(n))
    for i in range(1,4):W["L"+str(i)]=zero
    raw=unit_words(names,n)
    last=raw['a'][0]
    ideal={k:raw[k] for k in names if k not in regs}
    def evaluate():
        for op in ops:
            ideal['b',op]=raw['b']
            ideal['v',op]=mul(W[op],raw['b'])
        for j,(op,args,z) in enumerate(gates):
            t=add(*(ideal[k] for k in args))
            ideal['s',j]=t
            ideal['w',j]=add(t,raw['b'])
            ideal[z]=mul(W[op],t)
    evaluate()
    if good:
        for i in range(1,4):
            args,_=tests["d",len(tests)-(1+both)-4+i]
            err=add(*(ideal[x] for x in args))
            assert set(err)<={0,last}
            W['L'+str(i)]=tuple(1<<p if r else 0 for r in err)
        evaluate()
    diff={k:add(raw[k],ideal[k]) for k in names}
    assert rank([b for k in regs for b in diff[k]]+([] if good else [last]))==len(regs)*n+int(not good)
    for j,k in enumerate(names):
        out=raw[k]
        if k in side:
            op=k[1] if k[0]=='b' else gates[k[1]][0]
            out=add(out,mul(W[op],add(raw[k],diff[k])),*(diff[x] for x in side[k]))
        elif k in tests:
            args,skip=tests[k]
            missing=add(*(ideal[x] for x in args))
            lost=tuple(0 if c==skip else val for c,val in zip(types,missing))
            assert set(lost)<=({0} if good else {0,last})
            fix=add(lost,*(diff[x] for x in args))
            out=add(out,tuple(0 if c==skip else val for c,val in zip(types,fix)))
        target=tuple(mats[c][j] for c in types)
        bits=tuple(sum(1<<(i*n+l) for i in range(len(names)) if row>>i&1) for l,row in enumerate(target))
        assert out==bits
    return len(names)*n

if __name__=="__main__":
    for both in (False,True):
        setup=construct(both)
        d,N=len(setup[2]),len(setup[3])
        for t,rows in enumerate(setup[-1]):
            name=("Both" if both else "One")+f"_{t}.csv"
            path=Path(__file__).with_name(name)
            if "--export" in sys.argv:
                with path.open("w",newline="") as f:
                    csv.writer(f,lineterminator="\n").writerows([[r>>i&1 for i in range(d)] for r in rows])
            with path.open() as f:
                assert [sum(int(x)<<i for i,x in enumerate(row)) for row in csv.reader(f)]==rows
        num=sum(verify(setup,both,n,p) for n in range(1,13) for p in range(n+1))
        print(f'Both required={both}, d={d}, N={N}, {num} basis inputs in 90 mixtures.')
