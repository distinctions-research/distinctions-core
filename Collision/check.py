"""Check the twelve Lean modules and the independent finite experiments. Python 3.11+."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = "CollisionCones CollisionReadout CollisionFold Collision CollisionWave CollisionScatter CollisionAmplify CollisionArms CollisionPrice CollisionBulk CollisionEdge CollisionEcho".split()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def step(x):
    n = len(x)
    return tuple((a ^ b ^ c, x[(i-1)%n][1], x[(i+1)%n][2])
                 for i, (a,b,c) in enumerate(x))


def back(y):
    n = len(y)
    def cell(i):
        e, w = y[(i+1)%n][1], y[(i-1)%n][2]
        return y[i][0] ^ e ^ w, e, w
    return tuple(cell(i) for i in range(n))


def phase_kick(y):
    return sum(e*w for a,e,w in y) % 2


O, L, R = (0,0,0), (1,1,0), (0,0,1)


def edges(x):
    return tuple(a ^ w ^ b ^ f for (a,e,w),(b,f,g) in zip(x,x[1:]+x[:1]))


def active(x):
    return [j for j,c in enumerate(x) if c in (L,R) and x[(j+1)%len(x)]==O]


def swap(x,j):
    return x[:j]+(L if x[j]==R else R,)+x[j+1:]


def charge_rank():
    from fractions import Fraction
    cells = list(product([0,1],repeat=3))
    basis = {}
    trials = 0
    for x in product(cells,repeat=3):
        z = step(x)
        # No two centers are adjacent, so a 3-ring admits at most one.
        require(len(active(z))<=1,"Neighbor conflict")
        for y in [z]+[swap(z,j) for j in active(z)]:
            row = [Fraction(x.count(c)-y.count(c)) for c in cells]
            for i in sorted(basis):
                row = [a-row[i]*b for a,b in zip(row,basis[i])]
            if any(row):
                k = next(k for k,r in enumerate(row) if r)
                basis[k] = [e/row[k] for e in row]
            trials += 1
    require(len(basis)==6,"Unexpected charge space")
    print(f"{trials} support pairs, exact rank 6 of 8")


def readouts():
    trials = 0
    for d in range(1,33):
        coords = range(-2*d-2,2*d+3)
        center = coords.index(0)
        east = tuple((int(-d<=i<=0),int(i==-d),0) for i in coords)
        west = tuple((int(0<i<=d),0,int(i==d)) for i in coords)
        untagged = [east,west]
        tagged = [(O,)*len(coords),tuple((int(-d<=i<=d),int(i==-d),int(i==d)) for i in coords)]
        tags = [-d,d]
        # Columns of the two signs, tracked as coefficients of whole words.
        cols = [[(1,1),(1,-1)] for _ in range(2)]
        for t in range(2*d+1):
            if t:
                untagged = list(map(step,untagged))
                tagged = list(map(step,tagged))
                tags = [tags[0]+1,tags[1]-1]
            for y in untagged:
                require(edges(y)==tuple(int(i==0) for i in coords),"Defect moved")
                require(sum(e+w for a,e,w in y)==1,"Carrier count")
            for j,(a,b) in enumerate([untagged,tagged]):
                if j:
                    hit = tags[0]==tags[1]
                    if hit:
                        require((a[center],b[center])==(O,(1,1,1)),"Tagged basis")
                else:
                    require(active(a)==active(b),"Different controls")
                    hit = bool(active(a))
                    if hit:
                        require(active(a)==[center] and swap(a,center)==b and a[center]==L,"Wrong block")
                require(hit==(t==d),"Wrong trigger")
                if hit:
                    cols[j] = [(u+v,u-v) for u,v in cols[j]]
                live = {i for i,u,v in zip(coords,a,b) if u!=v}
                require(live==set(range(-abs(d-t),abs(d-t)+1)),"Wrong readout interval")
                if t>=d:
                    require(cols[j]==[(2,0),(0,2)],"Sign was lost")
                trials += 1
    print(f"{trials:,} time slices across the two readers")
    for n in range(1,129):
        y = ((0,1,0),)+(O,)*(n+2)
        for j in range(n):
            y = step(y)
            require(not active(y),"Unexpected trigger while writing")
        require(sum(edges(y))==1 and sum(a for a,e,w in y)==n,"Writing error")
        require(sum(edges(tuple((a,0,0) for a,e,w in y)))==2,"Wrong wall count")
    print("128 interval lengths, two ends each")


def echo_trials():
    # Store full basis words on both rails. Apply local two-by-two
    # blocks to integer amplitudes and divide by sqrt(2) per encounter.
    count = 0
    for n in range(3,66):
        empty = (O,)*n
        seed = tuple((int(j in (n-1,0,1)),int(j==n-1),int(j==1)) for j in range(n))
        for color in (0,1):
            for copy in (False,True):
                start = (seed,empty,0) if not color else (empty,seed,0)
                state = {start:1}
                meetings = []
                for t in range(1,2*n+1):
                    update = {}
                    def add(key,c):
                        update[key] = update.get(key,0)+c
                    batch = set()
                    for (u,v,z),c in state.items():
                        a,b = step(u),step(v)
                        require(not any(edges(a)) and not any(edges(b)),"Nonzero edge")
                        sites = [i for i in range(n) if (a[i],b[i]) in
                                 [((1,1,1),O),(O,(1,1,1))]]
                        batch.add(tuple(sites))
                        if sites:
                            require(sites==[0],"Unexpected collision")
                            add((a,b,z),-c if b[0]!=(0,0,0) else c)
                            add(((b[0],)+a[1:],(a[0],)+b[1:],z),c)
                        else:
                            if t==(n-1)//2+2:
                                require(all(any(w) for w in (a if a!=empty else b)),"Incomplete record")
                                if copy:
                                    z ^= int(b[0][0])
                            add((a,b,z),c)
                    require(len(batch)==1,"Control mismatch")
                    if () not in batch:
                        meetings.append(t)
                    state = {k:v for k,v in update.items() if v}
                    require(sum(c*c for c in state.values())==2**len(meetings),"Norm error")
                    if t==n+1:
                        weights = [sum(c*c for (a,b,z),c in state.items() if a[0][0]==k)
                                   for k in (1,0)]
                        require(weights==([2,2] if copy else ([0,4] if color else [4,0])),"Echo read")
                require(meetings==[1,n+1],"Encounter schedule")
                if not copy:
                    require(state=={start:2},"No return")
                count += 1
    print(f"{count} coherent and copied runs on rings from 3 to 65 sites")


def experiments():
    trials = 0
    alphabet = list(product([0,1], repeat=3))
    for n in range(1,6):
        for x in product(alphabet, repeat=n):
            require(back(step(x)) == step(back(x)) == x, "Inverse failed")
            require(edges(step(x))==edges(x),"Motion changed an edge")
            for j in active(x):
                y = swap(x,j)
                require(edges(y)==edges(x) and active(y)==active(x),"Reader changed an edge")
            trials += 1
    echo_trials()
    charge_rank()
    readouts()
    print(f"Both inverse identities on {trials:,} ring states")
    trials = 0
    for d in range(1,33):
        # Leave a guard of vacant sites at both ends.
        coords = range(-2*d-2,2*d+3)
        x = tuple((int(-d<=i<=d),int(i==-d),int(i==d)) for i in coords)
        sign = 0
        for t in range(2*d+1):
            live = {i for i,cell in zip(coords,x) if any(cell)}
            require(live == set(range(-abs(d-t),abs(d-t)+1)), 'Wrong support')
            for r in range(d+2):
                # Tracing out a nonzero exterior cell kills the cross terms.
                off_diagonal = all(-r<=i<=r for i in live)
                require(off_diagonal == (abs(t-d)<=r), 'Wrong sign window')
                require(bool(sign and off_diagonal) == (d<=t<=d+r), 'Wrong law window')
                trials += 1
            x = step(x)
            sign ^= phase_kick(x)
    print(f"Both detection windows in {trials:,} cases")
    for t in range(1,65):
        x = [1]*(2*t)
        for k in range(t):
            x[k] ^= x[k+1]
            if k+1<t:
                x[-k-1] ^= x[-k-2]
        require(sum(x)==1 and x[t]==1, "Block fold failed")
    print("64 block widths")


def verify():
    with TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out, LEAN_NUM_THREADS="2")
        def lean(*args):
            p = subprocess.run(['lean', *args], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               text=True)
            if p.returncode:
                sys.stderr.write(p.stdout)
                p.check_returncode()
            return p.stdout
        require("version 4.19.0," in lean("--version"), "Expected Lean 4.19.0")
        needed = set()
        for m in MODULES:
            f = m + '.lean'
            text = (ROOT/f).read_text()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b',text), f)
            needed.update((m,n) for n in re.findall(r'^(?:theorem|lemma)\s+(\S+)',text,re.M))
            lean("-DwarningAsError=true", "-o", str(Path(out)/(m+".olean")), f)
        rows = list(map(json.loads,lean("--run","Footprint.lean",*MODULES).splitlines()))
        require(all(any(file==m and name.endswith('.'+suffix) for file,name,_,_ in rows)
                    for m,suffix in needed), "Missing source theorem")
        require(set(r[0] for r in rows)==set(MODULES), "Missing kernel module")
        report = lean("--run","Replay.lean").strip()
        require(report == f"REPLAY {len(rows)} theorem declarations in {len(MODULES)} modules", report)
        print(f"{len(needed)} named proofs · {report}")
        print('Transitive dependencies', sorted({ax for *_, used in rows for ax in used}))


if __name__ == '__main__':
    if (ROOT/'SHA256SUMS').is_file():
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            h, name = line.split('  ',1)
            require(Path(name).name == name and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h, name)
    experiments()
    if sys.argv[1:] != ['--examples']:
        verify()
    print('PASS')

