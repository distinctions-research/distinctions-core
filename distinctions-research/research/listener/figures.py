"""Regenerate the figures, using analytic limits, exact blocks and finite consistency checks."""
import numpy as np
from scipy.integrate import cumulative_trapezoid
from cycle import p,mismatch,coeff,arrival,T,finite
from onset import value,par,limit,logscores,price
import matplotlib.pyplot as plt
ink,sea,rust,grey='#142e42','#006c68','#ad4825','#496173'
plt.rcParams.update({'font.size':10,'pdf.fonttype':42,'text.color':ink,'xtick.color':ink,'ytick.color':ink,'axes.labelcolor':ink,'axes.spines.top':False,'axes.spines.right':False,'axes.titlecolor':ink})
t=np.linspace(0,.86,5001);a2,b2=coeff()
fig,(ax,px)=plt.subplots(2,1,figsize=(8.5,4.65),layout='constrained',sharex=True)
for axis in [ax,px]:
    axis.axvspan(.06,.34,color='#e8f4f0')
    axis.axvline(arrival,ls='--',color=ink,lw=1.3)
    axis.axvline(.36,color=rust,lw=1.2,ls=':')
for s,col in [(1,sea),(-1,rust)]:
    q=mismatch(t,s)
    ax.plot(t,q,color=col,lw=2,label='Positive' if s==1 else 'Negative')
    phi=cumulative_trapezoid(p(t)**2*(a2/(1+q)-b2),t,initial=0)
    px.plot(t,np.sin(phi/2)**2,color=col,label='Positive' if s==1 else 'Negative',lw=2)
ax.set(ylabel='Swap mismatch',ylim=(-.015,.56))
ax.set_title('A   •   The moving record and the reference',loc='left',fontsize=11)
ax.legend(loc='upper left',ncol=2,frameon=False)
ax.text(.36,.215,'  Read',color=rust);ax.text(arrival,.27,'Match  ',ha='right',color=ink)
px.set(xlim=(0,.86),ylim=(-.04,1.09),xlabel='Flight time after launch',ylabel='Probability of 11')
px.set_title('B   •   A decision with the coupling already switched off',loc='left',fontsize=11)
px.text(.2,.12,'Listen',ha='center',color=ink)
fig.savefig('decision.pdf')
fig,(ax,px)=plt.subplots(1,2,figsize=(8.6,2.86),layout='constrained')
b=np.arange(8,33)
for e,col in [(.25,sea),(.30,rust),(.33,grey)]:
    y=[abs(value(2**int(j),par(),e)) for j in b]
    ax.plot(b,y,label=r'$\nu$ = '+str(e),color=col,lw=2)
ax.set(ylim=(-.03,1.03),ylabel='Trace distance',xlabel=r'$\log_2 N$',xticks=[8,16,24,32])
ax.legend(loc='center right',frameon=False,fontsize=9)
ax.set_title('A   •   Deadline proportional to '+r'$N^{-\nu}$',loc='left',fontsize=11)
n=2**np.arange(6,21,2)
pwr=np.array([-logscores(int(k))[0]/k for k in n])
px.plot(np.log2(n),pwr,'o-',ms=4,color=sea);px.axhline(price(.4),color=rust,ls='--')
px.set(xlabel=r'$\log_2 N$  (tag count)',ylabel='Tracial error exponent',ylim=(.065,.19),xticks=[6,10,14,18])
px.text(7,.069,'Limit 0.08228',color=rust,fontsize=9)
px.set_title('B   •   A hidden working contact',loc='left',fontsize=11)
fig.savefig('threshold.pdf')
