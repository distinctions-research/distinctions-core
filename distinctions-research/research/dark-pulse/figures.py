import numpy as np, matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path
path=Path(__file__).resolve().parent/'fig'
path.mkdir(exist_ok=True)
blue,teal,rust,grey,light='#152E47','#006B68','#B04C28','#496173','#D2E4E3'
mpl.rcParams.update({'font.family':'Lato','font.size':10.5,'text.color':blue,'axes.labelcolor':grey,'xtick.color':grey,'ytick.color':grey,'axes.edgecolor':light,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,'axes.linewidth':.8,'pdf.fonttype':42})
def setup(w=7,h=2.6):
    fig,ax=plt.subplots(figsize=(w,h),layout='constrained')
    ax.grid(axis='y',color=light,lw=.65)
    ax.tick_params(length=0,pad=6)
    ax.set_axisbelow(True)
    return fig,ax
def save(f,n):
    f.savefig(path/(n+'.pdf'));plt.close(f)
fig,ax=setup(h=2.76)
a=np.linspace(.68,1.32,241)
z,w=np.polynomial.legendre.leggauss(160)
m=a[:,None]**-2*z**2
pi=.75/a*(((m-(1-z**2)/2)/np.sqrt(m+1-z**2))@w)
gap=4*(a*a-1)
assert np.max(gap*pi)<1e-10
ax.plot(a,gap,lw=2.75,color=teal);ax.plot(a,pi,lw=2.75,color=rust)
ax.axvline(1,ls='--',color=grey,lw=.8)
ax.scatter([1],[0],s=63,color=blue,zorder=4,edgecolors='white')
ax.text(.70,1.95,'Pressure difference',weight='bold')
ax.text(.70,1.44,'per unit gravitational coefficient',color=grey)
ax.text(1.035,2.42,'Required by gravity',color=teal,weight='bold')
ax.text(1.077,-1.14,'Supplied by records',color=rust,weight='bold')
ax.set(xlim=(.68,1.32),xticks=np.arange(.7,1.31,.1),xlabel='Length of one axis relative to the other two')
save(fig,'cover')
fig,ax=setup(h=2.55)
s=np.linspace(0,1,501)
u=1-9*s*s/25
v=1-s*s
ax.plot(s,(u+2*v)**2/6,lw=2.65,color=rust)
ax.plot(s,(u-v)**2,lw=2.65,color=teal)
ax.plot(s,0*s,lw=2,color=blue)
ax.scatter([1],[0],s=46,color=blue);ax.scatter([1],[(u[-1])**2/6],s=52,facecolor='white',edgecolor=rust,lw=1.6,zorder=4)
ax.text(.4,1.27,'Massive tensor',weight='bold',color=rust)
ax.text(.64,.43,'Scalar',weight='bold',color=teal)
ax.text(.03,.09,'Transverse shear',weight='bold',color=blue)
ax.set(xlim=(-.018,1.02),ylim=(-.06,1.62),xlabel='Spatial frequency / temporal frequency')
save(fig,'shear')
fig,ax=setup(h=2.45)
r=np.linspace(-.4,.5,301)
V=(1-np.exp(-2*r))**2/2
ax.plot(r,V,color=teal,lw=2.4)
for scale in [.12,.035]:
    ax.fill_between(r,V+scale*np.exp(-2*r),V+scale*np.exp(-6*r),color=rust,alpha=.23)
    ax.scatter([0],[scale],color=rust,s=24)
ax.text(.11,.59,'Allowed bounds with shape energy',color=rust,weight='bold')
ax.text(.11,.50,'at the reference volume',color=rust,weight='bold')
ax.scatter([0],[0],color=blue,s=34,zorder=4)
ax.text(-.34,.025,'Round',color=teal,weight='bold')
ax.set(xlim=(-.4,.5),ylim=(-.03,.72),xlabel='Log radius relative to the static value',ylabel='Squared expansion / curvature')
save(fig,'drift')
from bands import low,prob
fig,ax=setup(h=2.45)
L=np.arange(1,161)
prices=np.array([low(int(x)) for x in L])
ad=[]
for x in L:
    q,w=prob(int(x))
    ad.append(8.8-1.2*sum(w/q**2))
ax.set_xscale('log',base=2)
ax.plot(L,prices,color=teal,lw=2.35)
ax.plot(L,ad,color=rust,lw=1.9,dashes=(3,2))
ax.scatter(L[:8],prices[:8],color=teal,s=17)
ax.axhline(8.8,color=blue,lw=1,dashes=(4,4))
ax.text(1.25,8.822,'Collisionless limit  8.8',color=blue,weight='bold')
ax.text(3.75,8.565,'Unitary response',color=teal,weight='bold')
ax.text(3.75,8.507,'Adiabatic response',color=rust,weight='bold')
ax.set(xlim=(.95,166),ylim=(8.476,8.87),ylabel='Squared frequency / curvature',xlabel='Pairs in the archive')
ax.set_xticks([1,2,4,8,16,32,64,128],labels=[1,2,4,8,16,32,64,128])
save(fig,'bands')
