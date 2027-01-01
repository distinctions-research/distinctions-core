"""Passive flags, virtual phase and exact Schur rate. Units of the flight clock."""
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import quad
from scipy.special import rel_entr
from scipy.optimize import brentq
ink,sea,rust,grey='#142e42','#006c68','#ad4825','#496173'
plt.rcParams.update({'font.size':10,'pdf.fonttype':42,'text.color':ink,'xtick.color':ink,'ytick.color':ink,'axes.labelcolor':ink,'axes.spines.top':False,'axes.spines.right':False,'axes.titlecolor':ink})
d,tstar=.48,.36
def q(t,s):return .5*np.sin(d-s*t)**2
def diff(t):
    return quad(lambda u:1/(1+q(u,1))-1/(1+q(u,-1)),0,t,epsabs=1e-13)[0]
scale=np.pi/diff(tstar)
def solve(N,s,active,T,steps):
    a,b,offset=(scale,np.sqrt(scale*N),1) if active else (0,.03*N**(1/3),0)
    dt=T/steps
    D=N*(offset+q((.5+np.arange(steps))*dt,s))
    m=(a+D)/2
    z=(a-D)/2
    r=np.hypot(z,b)
    c=np.cos(r*dt)
    si=-1j*np.sin(r*dt)/r
    ph=np.exp(-1j*m*dt)
    # midpoint unitary with phase retained even on the bypass experiment
    u,v,w=ph*(c+si*z),ph*si*b,ph*(c-si*z)
    X=np.empty((steps+1,2),complex); x,y=1+0j,0j;X[0]=x,y
    for j in range(steps):
        x,y=u[j]*x+v[j]*y,v[j]*x+w[j]*y
        X[j+1]=x,y
    assert np.max(abs(np.sum(abs(X)**2,axis=1)-1))<2e-9
    return X
def active(N,n):
    X,Y=(solve(N,s,True,tstar,n) for s in (1,-1))
    D=np.sqrt(np.maximum(0,1-abs((1+np.sum(X.conj()*Y,axis=1))/2)**2))
    return D,max(np.max(np.abs(X[:,1])**2),np.max(np.abs(Y[:,1])**2))/2
def rate(r,R):
    p=(1+r)/2;u=(1+R)/2
    return rel_entr(p,u)+rel_entr(1-p,1-u)
def cutoff(a,R):
    return 1. if a>=rate(1,R) else brentq(lambda r:rate(r,R)-a,R,1)
def plots():
    fig,axs=plt.subplots(2,1,figsize=(8.54,4.45),layout='constrained')
    ax=axs[0];K=512
    n=38400
    for N,s,col in [(512,1,grey),(32768,1,sea),(32768,-1,rust)]:
        p=abs(solve(N,s,False,2*d,n)[:,1])**2
        a=-np.expm1(K*np.log1p(-p))
        print('passive',N,s,'at t=.36, .96',a[n*3//8],a[-1])
        ax.plot(np.linspace(0,2*d,n+1)[::10],a[::10],color=col,label=('toward' if s==1 else 'away')+f', N = {N:,}')
    ax.axvline(d,ls=':',lw=1.5,color=ink)
    ax.set(xlim=(0,2*d),ylim=(-.035,1.04),ylabel='Any flag excited',xticks=np.linspace(0,.96,9))
    ax.legend(loc='center left',frameon=False,fontsize=9)
    ax.set_title('A   •   Passive array, 512 flags per direction',loc='left',fontsize=11)
    ax=axs[1];print('active c^2',scale)
    for N,col in [(1024,rust),(16384,grey),(262144,sea)]:
        n=2*max(N,12288)
        D,p=active(N,n);D0,p0=active(N,n//2)
        err=np.max(abs(D[::2]-D0))
        print('active N',N,'trace distance',D[-1],'peak sampled excited prob',p,'grid change D',err)
        assert err<1e-4 and abs(p-p0)<1e-4
        if N==262144:assert D[-1]>.999 and p<.001
        j=max(n//3000,1)
        ax.plot(np.linspace(0,tstar,n+1)[::j],D[::j],color=col,label=f'N = {N:,}')
    t=np.linspace(0,tstar,501)
    ax.plot(t,np.sin(scale*np.array(list(map(diff,t)))/2),ls='--',lw=1.4,color=ink,label='phase limit')
    ax.set(xlim=(0,tstar),ylim=(-.035,1.04),ylabel='Trace distance',xlabel='Time in flight units',xticks=np.linspace(0,.36,7))
    ax.set_title('B   •   One flag and an ancillary bit, before arrival',loc='left',fontsize=11)
    ax.legend(loc='upper left',frameon=False,fontsize=9)
    fig.savefig('listener.pdf')
    fig,ax=plt.subplots(figsize=(8.52,2.65),layout='constrained')
    for R,col in [(0,ink),(.4,sea),(.8,rust)]:
        x=np.linspace(R,1,1001)
        y=rate(x,R)
        np.testing.assert_allclose(y[-1],np.log(2/(1+R)))
        print('charge R',R,'at alpha=.1',cutoff(.1,R),'full cost alpha',y[-1])
        ax.plot(np.r_[y,.72],np.r_[x,1],label=f'R = {R:g}',color=col,lw=2)
        ax.plot(y[-1],1,'o',ms=5,color=col)
    ax.set(xlim=(0,.72),ylim=(0,1.06),xlabel=r'Error exponent $\alpha$   (nats per letter)',ylabel='Least price fraction')
    ax.legend(loc='lower right',frameon=False)
    ax.grid(alpha=.18)
    fig.savefig('price.pdf')
if __name__=='__main__':plots()
