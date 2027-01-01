import cells
from packet import move,slot,decoded
def center(st,i):
    return move(st,i,slot(st,i,5),2,5)[3][5*i+2]
def adjust(st,i,delta):
    # The same four edge verdicts and a different center pivot trit.
    k=slot(st,i,5);t=list(st[3]);q=5*i+k
    d=delta*(-1 if k%2 else 1)
    t[q]=(t[q]+d)%3
    for direction in (-1,1):
        a=d
        j=q+direction
        while j//5==i:
            e=1-2*((st[1]>>min(j,j-direction))&1)
            t[j]=(t[j]+e*a)%3
            a=-a
            j+=direction
    return (*st[:3],tuple(t),st[4])
def table(st,i):
    st=move(st,i,slot(st,i,5),0,5)
    out=[]
    from meeting import verdict
    for j in range(4):
        out.append(verdict(st,5*i+j));st=move(st,i,j,j+1,5)
    return tuple(out)
def inner(st,i):
    return (move(st,i,slot(st,i,5),2,5)[4]>>(5*i+1))&7
def word(st,j):
    return sum(inner(st,5*j+i)<<(3*i) for i in range(4))
def checksum(st,j):
    z=0
    for i in range(5):z^=inner(st,5*j+i)
    return z
def put(st,j,w):
    delta=word(st,j)^w;mask=0;c=0
    for i in range(4):
        a=(delta>>(3*i))&7;c^=a;mask|=a<<(25*j+5*i+1)
    mask|=c<<(25*j+21)
    return (*st[:4],st[4]^mask)
