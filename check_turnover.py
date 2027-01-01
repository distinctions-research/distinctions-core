"""Independent, finite checks of the advertised endpoint and signed-strip claims."""
def orbit(n):
    where = list(range(n))
    locations = list(range(n))
    records = [[set() for i in range(n)] for bit in range(2)]
    events = 0
    L = n*(n-1)
    for k in range(-L, L):
        bits = [(where[i] - i)%4//2 for i in range(1,n)]
        same = bits[0] == bits[-1]
        assert same == (len(set(bits)) == 1)
        s,r = divmod(k,n-1)
        assert where[0] == (s-r)%n
        assert all(where[i] == (i+s+(i>=n-r))%n for i in range(1,n))
        if same:
            for i in range(1,n):
                records[bits[0]][i].add(where[i])
            events += bits[0]
        if n==8 and k==8:
            assert bits == [0]*6+[1]
            assert where[1] not in (0,1) and where[-1] not in (0,7) and where[0]==0
        # Move the claimant held by the recipient to the left of the vacancy.
        left, pos = (where[0]-1)%n, where[0]
        i = locations[left]
        locations[left],locations[pos]=0,i
        where[i],where[0]=pos,left
    assert where == list(range(n)) and 4*events*(n-1)==2*L*n
    assert all(x.isdisjoint(y) and x and y for x,y in zip(records[0][1:],records[1][1:]))
    return 2*L

def strips(m):
    a = m**3
    b = m**4
    c,n = 8*b,16*b
    D = n-1
    count = 0
    for s in (2*a,-2*a):
        for t in range(-b,16*a+b): # Every attainable value of r+d
            q,u = divmod(s*D+t,D)
            assert q in (s,s-1)
            # Displacement is monotone before reduction, so testing both ends is sufficient.
            for i in (c,c+a-1):
                assert q+(i>=n-u)==s and 0<i+s<n
                assert i+s+2<c or c+a+2<=i+s
            count += 1
        # Independently check every protected W has two adjacent writable B pairs.
        for j in range(c+s,c+a+s):
            assert not {j-1,j}.intersection(range(c,c+a))
            assert {(j-1)%2,j%2} == {0,1}
    return count
if __name__=='__main__':
    assert __debug__
    print('Two full orbits for all multiples of 4 from N=4 to 96, signed positions',sum(orbit(n) for n in range(4,97,4)))
    print('Every r+d in both signed strips for m=8 through 16, positions',sum(strips(m) for m in range(8,17)))
