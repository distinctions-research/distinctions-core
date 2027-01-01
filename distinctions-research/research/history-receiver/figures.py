import numpy as np
import matplotlib.pyplot as plt
from pulse import front,simulate,blind
ink,sea,rust,grey='#142e42','#006c68','#ad4825','#496173'
plt.rcParams.update({'font.size':10,'pdf.fonttype':42,'text.color':ink,'xtick.color':ink,'ytick.color':ink,'axes.labelcolor':ink,'axes.spines.top':False,'axes.spines.right':False,'axes.titlecolor':ink})
t=np.pi/4
fig,axs=plt.subplots(1,3,figsize=(8.7,2.32))
for L,ax in zip([32,128,1024],axs):
    h=np.arange(L+1)
    a=np.arcsin(np.sqrt(h/L))*180/np.pi
    p=front(L,t)
    ax.axvline(45,color=rust,lw=1,ls='--')
    ax.vlines(a,0,p,color=sea,lw=2 if L<300 else 1.3)
    ax.set(xlim=(5,85),ylim=(0,p.max()*1.1),xticks=[15,45,75],xlabel="Estimated angle (degrees)",title=f"{L:,} pairs")
axs[0].set_ylabel('Probability per count')
fig.tight_layout(pad=.25);fig.savefig("arrival.pdf");plt.close()
fig,axs=plt.subplots(1,2,figsize=(8.55,2.73))
Larr=[1,2,3,4,7,10,14,20,26,32]
y=[simulate(L,[t])[0][0,3].real for L in Larr]
axs[0].plot(Larr,y,'o-',ms=4,color=sea)
axs[0].axhline(1/6,ls='--',color=rust)
axs[0].text(14,.178,'Limit  1/6',color=rust,fontsize=10)
axs[0].set(ylim=(-.011,.204),xlabel='Number of pairs',title='One pair  /  real coherence',yticks=[0,.05,.1,.15,.2])
ll=np.array([4,8,16,32,64,128,256,512,1024])
axs[1].plot(ll,[blind(int(L),t) for L in ll],'o-',ms=4,color=sea)
axs[1].set(xscale='log',yscale='log',xlabel='Number of pairs',title='All first halves  /  trace norm')
axs[1].set_xticks([4,16,64,256,1024],['4','16','64','256','1024'])
axs[1].set_yticks([.025,.05,.1,.2,.4],['.025','.05','.1','.2','.4'])
axs[1].minorticks_off()
fig.tight_layout(pad=.5);fig.savefig("evidence.pdf");plt.close()
print("Two figures rebuilt")
