"""Independent high-precision real 3D witness generation, numerical diagnostic only.
Uses mpmath. Logical bounds in precision.py use no approximate arithmetic.
"""
import mpmath as mp
from precision import Plan,audit
import sys
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def scale(x,a):return tuple(a*b for b in x)
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def unit(x):return scale(x,1/mp.sqrt(dot(x,x)))
def cross(x,y):
    a,b,c=x;d,e,f=y
    return unit((b*f-c*e,c*d-a*f,a*e-b*d))
def meridian(x):return unit((x[0],x[1],0))
def ray(u,h):return plus(scale(u,mp.sqrt(1-h)),(0,0,mp.sqrt(h)))
Z=(0,0,1);Y=(0,1,0)
class Draw:
    def __init__(self,dps):
        mp.mp.dps=dps
        self.V={};self.tol=mp.mpf(10)**(-dps//2);self.worst=0
    def put(self,i,x):
        if i in self.V:
            assert abs(abs(dot(x,self.V[i]))-1)<self.tol
        else:self.V[i]=x
    def orbit(self,r,v):
        x,y,z=v
        for j,i in enumerate(r):
            self.put(i,(x if j%2==0 else -x,y if j<2 else -y,z))
    def initialize(self,p):
        self.plan=p
        for i,x in [(p.S,Z),(p.eq,Y),(p.T,unit((1,0,1))),(p.U,unit((-1,0,1))),(p.rows[p.zero][2],(1,0,0))]:
            self.put(i,x)
    def split(self,v,f,n):
        x=self.V[v[0]]
        self.orbit(f,unit(plus(x,Y)));self.orbit(n,cross(x,Y))
    def flip(self,axis,f,new,n):
        x,y,z=self.V[f[0]]
        q=(y*y+z*z,-x*y,-x*z) if axis=='x' else (-x*z,-y*z,x*x+y*y)
        self.orbit(new,unit(q))
        self.orbit(n,cross(self.V[f[0]],(1,0,0) if axis=='x' else Z))
    def cleanup(self,f,u,v,n):
        a=self.V[f[0]]
        w=unit((a[0],0,a[2]));b=cross(w,Y)
        self.orbit(v,w);self.orbit(n,b)
        self.orbit(u,cross(a,b))
    def reference(self,i,k):
        self.put(i,ray((1,0,0),mp.mpf(4)**(-k)))
    def add(self,ids,x,y,z):
        (s,e,w),(a,_,f),(b,c,_)=map(self.plan.rows.__getitem__,ids)
        norm=cross(x,y);zero=cross(norm,z)
        for i,v in [(a,z),(b,x),(c,y),(e,zero),(w,cross(Z,zero)),(f,norm)]:self.put(i,v)
    def compare(self,i,j,seq):
        # Project from the small ray to the large ray, then compare by addition.
        x=self.V[i];y=self.V[j]
        if x[2]<0:x=scale(x,-1)
        if y[2]<0:y=scale(y,-1)
        a=x[2]**2;b=y[2]**2
        n=len(seq)
        if n==18:assert a<=b/2+self.tol
        assert 0<a<b<1
        u=meridian(x);v=meridian(y)
        phi=mp.atan2(u[0]*v[1]-u[1]*v[0],dot(u,v))
        base=phi/n
        R=mp.sqrt(a*(1-b)/(b*(1-a)))
        P=mp.cos(base)**(n-2)
        assert R<P*mp.cos(base)**2
        # To avoid cancellation when R is tiny, solve for the two cosines
        # from their sum and product, using a stable small-root formula.
        r=R/P
        c=mp.cos(base);s=mp.sin(base)
        cd=mp.sqrt(s*s+r);sd=mp.sqrt(c*c-r)
        for h,rows in enumerate(seq):
            if h<n-2:co,si=c,s
            elif h==n-2:
                co=r/(c*cd+abs(s)*sd)
                si=s*cd+(1 if s>=0 else -1)*c*sd
            else:
                co=c*cd+abs(s)*sd
                si=s*cd-(1 if s>=0 else -1)*c*sd
            u=plus(scale(u,co),scale(cross(Z,u),si))
            z=unit(plus(scale(u,mp.sqrt(dot(x[:2],x[:2]))*co),scale(Z,x[2])))
            if h==n-1:
                assert abs(dot(z,y)-1)<self.tol
                z=y
            normal=cross(Z,u)
            g=unit(plus(scale(normal,dot(x,z)),scale(z,-dot(x,normal))))
            self.add(rows,x,g,z)
            x=z
    def double(self,i,j,t,p,a,den):
        x=self.V[i];h=x[2]**2;b=(1+mp.mpf(1)/den)*h
        u=meridian(x);c=-mp.sqrt(h*b/((1-h)*(1-b)))
        y=ray(plus(scale(u,c),scale(cross(Z,u),mp.sqrt(1-c*c))),b)
        self.put(j,y);self.compare(i,j,p)
        self.add(a,x,y,unit(plus(scale(x,x[2]),scale(y,y[2]))))
    def verify(self):
        assert len(self.V)==self.plan.n
        unit_error=max(abs(dot(v,v)-1) for v in self.V.values())
        ortho=max(abs(dot(self.V[t[i]],self.V[t[j]])) for t in self.plan.rows for i,j in [(0,1),(0,2),(1,2)])
        print('Geometry, decimal working places',mp.mp.dps,'norm and orthogonality residuals',mp.nstr(unit_error,5),mp.nstr(ortho,5))
        assert max(unit_error,ortho)<self.tol
def run(k,stable=False):
    d=Draw(70+k)
    p=Plan(d).construct(k,stable)
    d.verify()
    return p.export()
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 32, "--stable" in sys.argv)
