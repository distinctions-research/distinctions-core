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
    f.savefig(path/(n+".pdf"));plt.close(f)
from math import comb
from scipy.optimize import brentq
from scipy.special import xlogy
def cost(L):L=int(L);return (2*L+L%2)*comb(L,L//2)/2**L
fig,ax=setup(h=2.74)
x=np.arange(1,129)
ax.plot(x,x,color=teal,lw=2.5)
ax.plot(x,list(map(cost,x)),color=rust,lw=2.5)
ax.axhline(0,color=blue,ls=(0,(4,3)),lw=1.35)
ax.set(xlim=(0,130),ylim=(-10,137),xlabel='Number of shared pairs',ylabel='Energy × radius')
ax.text(5,106,'Minimum available energy',weight='bold',color=teal)
ax.text(5,93,'for the tested transmitter',color=teal)
ax.text(72,29,'Mean signed switch price',weight='bold',color=rust)
ax.text(46,-8,'Net work after refund',color=blue,weight='bold')
save(fig,'energy')
fig,ax=setup(h=2.65)
r=np.linspace(0,1,401)
p=(1+r)/2
d=xlogy(p,2*p)+xlogy(1-p,2*(1-p))
for m,c in [(1,teal),(2,rust)]:
    ax.plot(m*d/np.log(2),r,color=c,lw=2.6)
    ax.plot([m,2.1],[1,1],color=c,lw=1.5,ls='--')
    ax.scatter([m],[1],s=42,color=c,zorder=3)
ax.text(.17,.87,'Shuffled',color=teal,weight='bold')
ax.text(.92,.65,'Fixed position',color=rust,weight='bold')
ax.set(xlim=(0,2.1),ylim=(0,1.06),xlabel='Error exponent in bits per pair',ylabel='Certified fraction of L')
save(fig,'audit')
fig,ax=setup(h=2.45)
N=np.linspace(0,1,400)
ax.fill_between(N,1-np.sqrt(1-N),1+np.sqrt(1-N),color='#D2EBE7')
ax.plot(N,1-np.sqrt(1-N),lw=2,color=teal)
ax.plot(N,1+np.sqrt(1-N),lw=2,color=teal)
ax.scatter([1],[1],s=46,color=blue,zorder=4)
ax.text(.19,1.05,'Allowed by the energy bound',weight='bold',color=teal)
ax.text(1.035,1,'No maximal slice',color=rust,weight='bold')
ax.set(xlim=(0,1.4),ylim=(0,2.1),xlabel='Uniform load / critical load',ylabel='Minimum radius² / matched radius²')
save(fig,'ceiling')
fig,ax=setup(h=2.3)
L=np.arange(1,201)
a=np.sqrt(L)*np.arccos((4*.01*.99)**(.5/L))
ax.plot(L,a,color=teal,lw=2.4)
ax.axhline(np.sqrt(np.log(1/(4*.01*.99))),color=blue,lw=1,ls='--')
ax.plot(L,a/L**.25,color=rust,lw=2.4)
ax.text(38,1.55,'Extensive price',color=teal,weight='bold')
ax.text(16,.36,'Hypothetical square-root price',color=rust,weight='bold')
ax.set_xscale('log',base=2)
ax.set_xticks([1,2,4,8,16,32,64,128],labels=[1,2,4,8,16,32,64,128])
ax.set(ylim=(0,2),xlabel='Number of shared pairs',ylabel='Distance lower bound')
save(fig,'resolution')
