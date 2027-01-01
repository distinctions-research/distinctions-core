"""Reconstruct the order graph and solve the projection with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import groupby,combinations
from pathlib import Path
import ast,re


def exact():
    words = []
    for places in combinations(range(8),4):
        seq = tuple(int(i in places) for i in range(8))
        if max([len(list(g)) for _,g in groupby(seq)][1:-1] or [0]) <= 2:
            words.append(seq)
    words.sort()
    n = len(words)
    assert n==42
    rows=[]
    for x in words:
        rows.append([])
        for j in range(7):
            y = list(x)
            y[j],y[j+1]=y[j+1],y[j]
            if x[j]!=x[j+1] and tuple(y) in words:
                rows[-1].append(words.index(tuple(y)))
    assert all(i in rows[j] for i,row in enumerate(rows) for j in row)

    def step(v):
        return [sum(v[j] for j in row) for row in rows]

    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    def subtract(v,b):
        q = dot(v,b)/dot(b,b)
        return [x-q*y for x,y in zip(v,b)]

    # Span starts at the sorted word. Orthogonalize with no tolerance.
    u = [F(int(i==0)) for i in range(n)]
    v = u[::-1]
    basis=[]
    while any(u):
        basis.append(u)
        v = subtract(v,u)
        u = step(u)
        for b in basis:
            u = subtract(u,b)
    assert len(basis)==25 and not any(step(v)) and v[0]==0
    assert dot(v,v)==v[-1]==F(54,1483)
    # Also compare the integer certificate embedded in Lean to this
    # independent projection. No evaluator runs on the source text.
    src=Path(__file__).with_name("BlockedFile.lean").read_text()
    def literal(name):
        m = re.search(r'^def '+name+r' : .*? := (.*)$',src,re.M)
        return ast.literal_eval(m[1])
    assert literal("words")==[int("".join(map(str,w)),2) for w in words]
    assert [1483*x for x in v]==literal("dark")
    col=[0]*n
    for a in reversed(literal("coeff")):
        col = step(col)
        col[0]+=a
    assert col==[literal("scale")*1483*(int(i==n-1)-v[i]) for i in range(n)]
    print(f'File graph {n} words, {sum(map(len,rows))//2} edges. Receiving span {len(basis)}, invisible probability {dot(v,v)}.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    exact()
