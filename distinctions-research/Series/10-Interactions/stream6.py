"""Finite checks of the streaming cycle formulas, Python 3.10+, standard library.

Ticks and types start at zero. A job (i,r,d) asks reader i for a bit held
by (i+1) mod k, released on tick r and required by the end of tick d.
Memory[t] bounds the data kept between ticks t and t+1.
"""
from bisect import bisect_right
from heapq import heappop, heappush
from itertools import product
from random import Random


def groups(k,jobs,memory):
    """Return optimal rank groups from the prefix graph of §7."""
    assert all(0 <= i < k and 0 <= r <= d for i,r,d in jobs)
    assert len(memory) >= max(r for i,r,d in jobs) and min(memory,default=0) >= 0
    order = [[] for _ in range(k)]
    for j,(i,r,d) in enumerate(jobs):
        order[i].append(j)
    for row in order:
        row.sort(key=lambda j: jobs[j][1:])
        assert all(jobs[a][2] <= jobs[b][2] for a,b in zip(row,row[1:]))
    if not all(order):
        return []
    releases = [[jobs[j][1] for j in row] for row in order]
    # Vertex 0 is the shared empty prefix and 1 is the shared full prefix.
    adj = [[],[]]
    chain = []
    for row in order:
        line = [0]+list(range(len(adj),len(adj)+len(row)-1))+[1]
        adj.extend([] for _ in row[1:])
        chain.append(line)
        for a,b in zip(line,line[1:]):
            adj[a].append((b,1))
            adj[b].append((a,0))

    def at(i,t):
        return chain[i][bisect_right(releases[i],t)]

    for i,row in enumerate(order):
        for dest,j in zip(chain[i][1:],row):
            adj[at(i-1,jobs[j][2])].append((dest,0))
    for t,bits in enumerate(memory):
        nodes = {at(i,t) for i in range(k)}
        for a in nodes:
            adj[a].extend((b,bits) for b in nodes if a != b)
    dist = [0]+[len(jobs)+1]*(len(adj)-1)
    heap = [(0,0)]
    while heap:
        z,u = heappop(heap)
        if z != dist[u]:
            continue
        for v,w in adj[u]:
            if dist[v]>z+w:
                dist[v] = z+w
                heappush(heap,(z+w,v))
    assert all(dist[v]<=dist[u]+w for u,arcs in enumerate(adj) for v,w in arcs)
    selected = [[j for j,a,b in zip(row,line,line[1:]) if dist[a]<dist[b]]
                for row,line in zip(order,chain)]
    assert all(len(r)==dist[1] for r in selected)
    return list(zip(*selected))


def certify(k,jobs,memory,selected):
    """Check every output on unit inputs in parallel, using XOR masks."""
    active = [0]*len(memory)
    used = set()
    sent = 0
    for group in selected:
        assert len(group)==k and not (set(group) & used)
        assert all(jobs[j][0]==i for i,j in enumerate(group))
        used.update(group)
        first = min(group,key=lambda j:(jobs[j][1],j))
        start = jobs[first][1]
        end = max(jobs[j][1] for j in group)
        for t in range(start,end):
            active[t] += 1
        # Each difference is available at the corresponding release.
        differences = {j:(1 << first) ^ (1 << j) for j in group}
        assert differences[first]==0
        sent += len(group)-1
        for i,j in enumerate(group):
            p = group[i-1]
            assert jobs[p][1] <= jobs[j][2]
            answer = (1 << p) ^ differences[p] ^ differences[j]
            assert answer == 1 << j
    assert all(a<=b for a,b in zip(active,memory))
    assert sent+len(jobs)-len(used)==len(jobs)-len(selected)


def packing(k,jobs,memory):
    """Exhaust all group packings, with no rank or prefix restrictions."""
    types = [[j for j,x in enumerate(jobs) if x[0]==i] for i in range(k)]
    choices = []
    for group in product(*types):
        if any(jobs[p][1]>jobs[q][2] for p,q in zip(group[-1:]+group[:-1],group)):
            continue
        times = [jobs[j][1] for j in group]
        cuts = range(min(times),max(times))
        choices.append((sum(1 << j for j in group),cuts))
    left = list(memory)

    def search(i,seen):
        best = 0
        for j in range(i,len(choices)):
            mask,cuts = choices[j]
            if mask & seen or any(not left[t] for t in cuts):
                continue
            for t in cuts:
                left[t] -= 1
            best = max(best,1+search(j+1,seen|mask))
            for t in cuts:
                left[t] += 1
        return best
    return search(0,0)


def online(k,seq):
    """Slack one. Track sender state and check each received answer symbolically."""
    saved = sent = 0
    run = 0
    answer = {}
    for t,label in enumerate((*seq,None)):
        bit = 1 << t
        if run and label != (previous-1)%k:
            # The old reference is sent, so the preceding job is now known.
            sent += 1
            answer[t-1] = difference ^ anchor
            run = 0
        if label is None:
            break
        if not run:
            anchor = bit
            difference = 0
            first = label
            run = 1
        else:
            sent += 1
            message = bit ^ anchor
            assert previous==(label+1)%k  # current bit belongs to the preceding requester
            answer[t-1] = bit ^ message ^ difference
            difference = message
            run += 1
            if run==k:
                assert label==(first+1)%k
                answer[t] = anchor ^ message
                run = 0
                saved += 1
        previous = label
    assert sent+saved==len(seq)
    assert all(answer[j]==1 << j for j in range(len(seq)))
    return saved


def check_streams():
    cases = streams = 0
    for k in (2,3,4):
        for n in range(1,7):
            for seq in product(range(k),repeat=n):
                streams += 1
                saved = online(k,seq)
                for L,M in product(range(3),repeat=2):
                    jobs = [(i,t,t+L) for t,i in enumerate(seq)]
                    memory = [M]*(n-1)
                    selected = groups(k,jobs,memory)
                    certify(k,jobs,memory,selected)
                    assert len(selected)==packing(k,jobs,memory)
                    if L==1 and M:
                        assert len(selected)==saved
                    cases += 1
    print(f"Fixed slack and memory: {cases:,} instances, {streams:,} online runs.")


def check_variable():
    rng = Random(865)
    for _ in range(1000):
        k = rng.randrange(2,5)
        jobs = []
        remaining = 8
        for i in range(k):
            count = rng.randint(1,min(4,remaining-(k-i-1)))
            remaining -= count
            due = 0
            for r in sorted(rng.choices(range(7),k=count)):
                due = max(due,r+rng.randrange(4))
                jobs.append((i,r,due))
        rng.shuffle(jobs)
        memory = [rng.randrange(4) for t in range(6)]
        selected = groups(k,jobs,memory)
        certify(k,jobs,memory,selected)
        assert len(selected)==packing(k,jobs,memory)
    print("Variable memory, simultaneous arrivals and ordered deadlines: 1,000 instances.")


def check_blocks():
    cases = 0
    for k in range(2,5):
        for lengths in product(range(1,4),repeat=k):
            seq = [i for i,c in enumerate(lengths) for _ in range(c)]
            for L,M in product(range(len(seq)+1),range(4)):
                jobs = [(i,t,t+L) for t,i in enumerate(seq)]
                selected = groups(k,jobs,[M]*(len(seq)-1))
                expected = min(M,min(lengths),max(0,L-sum(lengths[1:-1])))
                assert len(selected)==expected
                cases += 1
    print(f"Consecutive blocks: {cases:,} deadline and memory cases.")


def check_obstruction():
    def pairs(seq):
        jobs = [(i,t,t+2) for t,i in enumerate(seq)]
        assert len(groups(4,jobs,[1]*4))==1
        possible = set()
        for x,y in product(range(32),repeat=2):
            change = x ^ y
            if not change:
                continue
            # An altered answer requires an altered private input by its
            # deadline if these two streams have the same public transcript.
            for t,i in enumerate(seq):
                if change >> t & 1:
                    if not any(change >> j & 1 and h==(i-1)%4
                               for j,h in enumerate(seq[:t+3])):
                        break
            else:
                possible.add(tuple(sorted((x & 3,y & 3))))
        return possible
    A = pairs((0,1,3,2,2))
    B = pairs((0,1,2,0,3))
    assert A=={(0,3),(1,2)} and B=={(0,2),(1,3)} and not A & B
    print("Slack two: disjoint admissible prefix pairs on both continuations.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_streams()
    check_variable()
    check_blocks()
    check_obstruction()
    print("All streaming checks passed.")
