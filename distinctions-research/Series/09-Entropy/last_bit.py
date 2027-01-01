"""Construct and test the 201-reader family. All matrices use bit masks of rows.
Run with --export to write the task in CSV form. No external dependencies.
"""
from cycle4 import compile_task, rank, add, unit_words
from functools import reduce
from operator import xor
import csv, sys
from pathlib import Path

def mat(*rows):
    return tuple(rows)

def identity(n):
    return tuple(1<<i for i in range(n))

def Ivec(n,i):
    return tuple(int(k==i) for k in range(n))

def mul(A,B):
    return tuple(reduce(xor,(B[i] for i in range(len(B)) if v>>i & 1),0) for v in A)

def transpose(A):
    return tuple(sum((v>>j&1)<<i for i,v in enumerate(A)) for j in range(len(A)))

def vec(A,x):
    return sum(((a&x).bit_count()&1)<<i for i,a in enumerate(A))

def inverse(A):
    n=len(A);M=[a|(1<<(n+i)) for i,a in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j]>>i&1)
        M[i],M[j]=M[j],M[i]
        for k in range(n):
            if k!=i and M[k]>>i&1:M[k]^=M[i]
    B=tuple(v>>n for v in M)
    assert mul(A,B)==identity(n)
    return B

def polynomial(m):
    # A full cycle of x on the nonzero words certifies a primitive polynomial.
    for low in range(1,1<<m,2):
        f=(1<<m)|low
        x=1
        for j in range(1,1<<m):
            x<<=1
            if x>>m:x^=f
            if x==1:break
        if x==1 and j==(1<<m)-1:return f
    raise AssertionError(m)

def cyclic(A,u):
    basis=[]
    for _ in A:
        basis.append(u)
        u=vec(A,u)
    assert rank(basis)==len(A)
    return transpose(basis)

def even(n):
    assert n>0 and n%2==0
    m=n//2
    if n==4:
        A,B=(14,9,4,6),(3,4,6,11)
        x,y=4,3
    else:
        p=polynomial(m)
        S=transpose(tuple(1<<(i+1) for i in range(m-1))+(p^(1<<m),))
        S2=mul(S,S);S3=mul(S2,S)
        A=tuple(x<<m for x in S3)+S3
        B=tuple(x<<m for x in S2)+tuple(x^(x<<m) for x in S2)
        x=y=1
    T=mul(cyclic(B,y),inverse(cyclic(A,x)))
    C=inverse(add(mul(A,B),mul(B,A)))
    return A,B,T,C

def align(E):
    # If E has rank one, choose R invertible with row space of ER equal to <e_1>.
    n=len(E)
    if not any(E):return identity(n)
    u=next(v for v in E if v)
    pivot=(u&-u).bit_length()-1
    P=(u,)+tuple(1<<i for i in range(n) if i!=pivot)
    R=inverse(P)
    assert set(mul(E,R))<={0,1}
    return R

def witness(n):
    if n==1:
        A=B=T=C=(1,)
    elif n%2:
        A,B,T,C=(Q+(1<<(n-1),) for Q in even(n-1))
    else:A,B,T,C=even(n)
    err=[add(mul(A,A),mul(B,mul(B,B))),add(mul(T,A),mul(B,T)),
         add(mul(C,add(mul(A,B),mul(B,A))),identity(n))]
    assert max(map(rank,err))==1
    W=dict(A=A,B=B,T=T,C=C,D=inverse(A),U=inverse(T))
    for i,E in enumerate(err,1):
        R=align(E)
        W['R'+str(i)]=R
        W['S'+str(i)]=inverse(R)
    return W

def task():
    ops='A B T C D U R1 R2 R3 S1 S2 S3'.split()
    gates=[];checks=[]
    def gate(key,*args):
        out=('z',len(gates))
        gates.append((key,args,out))
        return out
    def check(*args):checks.append((args,None))
    init={key:gate(key,'a') for key in ops}
    for l,r in [('D','A'),('U','T'),('S1','R1'),('S2','R2'),('S3','R3')]:
        check(gate(l,init[r]),'a')
    x,y,z=(init['R'+str(i)] for i in range(1,4))
    check(gate('A',gate('A',x)),gate('B',gate('B',gate('B',x))))
    check(gate('T',gate('A',y)),gate('B',gate('T',y)))
    check(gate('C',gate('A',gate('B',z)),gate('B',gate('A',z))),z)
    assert (len(ops),len(gates),len(checks))==(12,31,8)
    names,regs,side,tests=compile_task(ops,gates,checks)
    pos={key:i for i,key in enumerate(names)}
    rows=[]
    for key in names:
        args,skip=tests.get(key,(side.get(key,()),None))
        assert skip is None
        rows.append(reduce(xor,(1<<pos[u] for u in args),1<<pos[key]))
    assert (len(names),len(regs),rank(rows))==(201,117,201)
    return ops,gates,names,regs,side,tests,rows

def verify(n):
    W=witness(n)
    ops,gates,names,regs,side,tests,rows=task()
    raw=unit_words(names,n)
    ideal={key:raw[key] for key in names if key not in regs}
    for op in ops:
        ideal['b',op]=raw['b']
        ideal['v',op]=mul(W[op],raw['b'])
    for j,(op,args,z) in enumerate(gates):
        t=add(*(ideal[key] for key in args))
        ideal['s',j]=t
        ideal['w',j]=add(t,raw['b'])
        ideal[z]=mul(W[op],t)
    diff={key:add(raw[key],ideal[key]) for key in names}
    last=raw['a'][0]
    message=[bit for key in regs for bit in diff[key]]+[last]
    assert rank(message)==117*n+1
    for key,row in zip(names,rows):
        target=add(*(raw[names[j]] for j in range(len(names)) if row>>j&1))
        actual=raw[key]
        if key in side:
            op=key[1] if key[0]=='b' else gates[key[1]][0]
            actual=add(actual,mul(W[op],add(raw[key],diff[key])),*(diff[x] for x in side[key]))
        elif key in tests:
            args,_=tests[key]
            missing=add(*(ideal[x] for x in args))
            # This selects only zero or the last bit of the message.
            assert set(missing)<={0,last}
            actual=add(actual,missing,*(diff[x] for x in args))
        assert target==actual
    return len(rows)*n

def export():
    rows=task()[-1]
    dest=Path(__file__).with_name('Task_201.csv')
    with dest.open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        for row in rows:out.writerow([row>>j&1 for j in range(201)])

def quotient_check():
    # The example of §18: C_31, multiplication by a generator on five
    # binary coordinates, identity on extras. Repair the actual residuals.
    from math import prod
    assert prod(16-2**j for j in range(4))%31
    p=polynomial(5)
    X5=transpose((2,4,8,16,p^32))
    count=0
    for n in range(5,31):
        W=witness(n)
        A,B,T,C=(W[s] for s in ('A','B','T','C'))
        X=X5+identity(n)[5:]
        Xp=identity(n)
        for _ in range(31): Xp=mul(Xp,X)
        assert Xp==identity(n) and X!=Xp
        defects=(add(mul(A,A),mul(B,mul(B,B))),add(mul(T,A),mul(B,T)),
                 add(mul(C,add(mul(A,B),mul(B,A))),identity(n)))
        delta=add(identity(n),X)
        # Use the first column of delta and read one nonzero position.
        y=vec(delta,1); assert y
        for j,E in enumerate(defects,1):
            residual=mul(E,W['R'+str(j)])
            assert set(residual)<={0,1}
            M=(1,)+(0,)*(n-1)
            L=tuple((y&-y) if a else 0 for a in residual)
            assert mul(L,mul(delta,M))==residual
            count+=1
    return count

if __name__=='__main__':
    if '--export' in sys.argv:export()
    print('201 rows and columns, full rank. 12 symbols, 31 gates, 8 equations.')
    print('Protocol unit inputs, dimensions 1 through 30:',sum(verify(n) for n in range(1,31)))
    print('Cyclic group of order 31, residual repairs checked:',quotient_check())
    with Path(__file__).with_name('Task_201.csv').open() as data:
        rows=[sum(int(x)<<j for j,x in enumerate(row)) for row in csv.reader(data)]
    assert rows==task()[-1]
    print('Matrix export matches compiler.')
