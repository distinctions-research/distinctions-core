"""Recompute edition 4 tables. Pure Python 3.12+, no network, no extraction.
Use --write only when preparing another edition. All averages give equal
weight to the listed units. An observed unit need not be an independent fit.
"""
import csv, io, zipfile, math, sys
from pathlib import Path
from collections import defaultdict
from statistics import fmean as avg, stdev, correlation as corr
from fnmatch import fnmatchcase
root=Path(__file__).resolve().parents[1]
if not __debug__:raise SystemExit("Keep assertions enabled")
# Only inputs read by the published calculations are distributed.
data=zipfile.ZipFile(root/'audit/observations.zip')
def csvdata(blob):
    return list(csv.DictReader(io.StringIO(blob.decode('utf-8-sig'))))
def read(p):
    names=[n for n in data.namelist() if fnmatchcase(n,p)]
    assert len(names)==1,(p,names)
    return data.read(names[0])
def rows(p,header=None):
    return csvdata(read(p)) if header is None else list(csv.DictReader(io.StringIO(read(p).decode()),fieldnames=header.split()))
def group(data,fields):
    r=defaultdict(list)
    for x in data:r[tuple(x[k] for k in fields.split())].append(x)
    return r
def pick(rs,**conditions):
    return [x for x in rs if all(x[k]==str(v) for k,v in conditions.items())]
def mean(rs,key):return avg(float(r[key]) for r in rs)
def total(rs,key):return sum(int(r[key]) for r in rs)
def expect(a,b,tol=.0051):assert abs(a-b)<tol,(a,b)
def scores(rs,keys=('n','wins','ties')):
    n,w,t=[total(rs,k) for k in keys]
    assert 0<=w+t<=n and w>=0 and t>=0
    return n,w,t,100*(w+t/2)/n
def dump(name,cols,out):
    fh=io.StringIO()
    wr=csv.writer(fh,lineterminator='\n')
    wr.writerow(cols.split())
    for row in out:
        assert len(row)==len(cols.split()),row
        wr.writerow([f'{v:.8f}' if isinstance(v,float) else v for v in row])
    p=root/'checks'/(name+'.csv')
    if '--write' in sys.argv:p.write_bytes(fh.getvalue().encode())
    else:
        a=list(csv.reader(io.StringIO(p.read_text())))
        b=list(csv.reader(io.StringIO(fh.getvalue())))
        assert len(a)==len(b),p
        for aa,bb in zip(a,b,strict=True):
            for x,y in zip(aa,bb,strict=True):
                if x!=y:assert abs(float(x)-float(y))<2e-7,(p,x,y)
    print(name,len(out),'rows')
# Independent follow-up. Rows for placebo and unrelated target also stay available in the archive.
budget=rows('ind/budget/s1a.csv','s f a B share correct pre length count')+rows('ind/budget/s1b.csv','s f a B share correct pre length count')
out=[]
for (key,),rs in sorted(group(budget,'B').items(),key=lambda v:int(v[0][0])):
    assert all(r['share']=='1' for r in rs)
    p={(int(x['s']),int(x['f']),int(x['a'])):x for x in rs}
    assert len(p)==len(rs)
    def stat(a,k):return [avg(int(p[s,f,a][k]) for f in range(2)) for s in range(100,196)]
    z=[[1.25*x for x in stat(a,'correct')] for a in range(4)]
    diff=[d-b-c+a for a,b,c,d in zip(*z)]
    h=1.96*stdev(diff)/math.sqrt(len(diff))
    out.append([key,len(diff),*map(avg,z),avg(diff),avg(diff)-h,avg(diff)+h,avg(stat(2,'count')),avg(stat(3,'count'))])
assert len(out)==11
expect(out[0][6],43.24)
dump('budget','templates_per_step seeds neither_pct X_pct Y_pct XY_pct interaction_pp normal_lo normal_hi Y_tests XY_tests',out)
# Separate generic specialist, same 96 seeds. A faster acquisition is assigned positive saved steps.
d=rows('v3/studies/compound/specialist/results.csv')
p={(r['mode'],int(r['seed']),int(r['family']),int(r['arm'])):r for r in d}
def time(r):
    x=r['correct_trace'][-80:]
    return next((i for i in range(20,81) if x[i-20:i].count('1')>=19),80)
out=[]
for s in range(100,196):
    def gain(fun):
        def cell(mode,arm):return avg(fun(p[mode,s,f,arm]) for f in range(2))
        return (cell('archive',2)-cell('archive',0))-(cell('standalone',2)-cell('standalone',0))
    out.append([s,gain(lambda r:int(r['head20'])*5),gain(lambda r:int(r['test80'])*1.25),-gain(time)])
assert min(min(v[1:]) for v in out)>0
expect(avg(r[2] for r in out),7.08)
expect(avg(r[3] for r in out),11.52)
dump('reuse','seed archive_by_Y_first20_pp archive_by_Y_next80_pp steps_saved',out)
out=[]
for name in ('exact','tol'):
    for r in rows('ind/projection/'+name+'.csv'):
        out.append([name,r['n'],r['g'],r['cond'],100*float(r['valid']),100*float(r['exact_block']),r['wires']])
dump('projection','rule n joint_targets condition valid_pct planted_pct mean_inputs',out)
# Matched transfer, all independent follow-up panels. Exclude pilot k=-1.
pre='lap seed tape task '
panels=[('ablate',None),('mech',None),('collide',pre+'encoding arm early mean'),('dilute',pre+'arm early mean'),('familiar','seed tape task arm early mean'),('familiar2','seed tape task arm early mean')]
out=[];units=[]
for name,head in panels:
    raw=rows('ind/lifetime/'+name+'.csv',head)
    selected=[r for r in raw if int(r['tape'])>=0]
    for r in selected:r.setdefault('encoding','default')
    for (task,enc),rr in sorted(group(selected,'task encoding').items()):
        scale=1 if name.startswith('familiar') else 100
        arms=group(rr,'arm')
        for (arm,),aa in sorted(arms.items()):
            def maprows(rs):return {(x['seed'],x.get('lap','48'),x['tape']):x for x in rs}
            aa0=maprows(aa); bb=maprows(arms['carried',])
            assert len(aa0)==len(aa) and aa0.keys()==bb.keys()
            for field in ('early','mean'):
                def values(seed):return [k for k in aa0 if k[0]==str(seed)]
                x=[];y=[]
                for seed in range(501,509):
                    kk=values(seed)
                    assert len(kk)==len(aa)//8
                    a=scale*avg(float(aa0[k][field]) for k in kk)
                    b=scale*avg(float(bb[k][field]) for k in kk)
                    units.append([name,task,enc,arm,field,seed,len(kk),a,b,a-b])
                    x.append(a);y.append(a-b)
                out.append([name,task,enc,arm,field,'pct' if scale==100 else 'utility',8,len(kk),avg(x),avg(y),stdev(y)/8**.5,sum(t>1e-10 for t in y)])
    if name=='ablate':
        z={(r['seed'],r['lap'],r['tape'],r['task'],r['arm']):(r['early'],r['mean']) for r in raw}
        assert all(t==z[k[:-1]+('clock',)] for k,t in z.items() if k[-1]=='-all (closure)')
dump('transfer','study task encoding arm window scale parents runs_per_parent estimate minus_carried se_difference positive',out)
dump('transfer_parents','study task encoding arm window parent runs estimate carried delta',units)
# Boolean output error decomposed from confusion counts.
out=[]
for (k,s),rr in group(rows('Review_Tests/diagnosis3/compose/digit_counts.csv'),'labels_each shared_images').items():
    cnt=[0]*4
    for r in rr:
        for j in range(4):cnt[j^int(r['true_code'])]+=int(r['pred_'+str(j)])
    n=sum(cnt);u,a,b,j=[100*v/n for v in cnt]
    expect(u+j,100-(a+j)-(b+j)+2*j)
    out.append([k,s,n,a+j,b+j,j,u+j])
dump('digits','labels shared predictions bit0_error_pct bit1_error_pct both_error_pct xor_accuracy_pct',out)


# Primary, growth, prediction and construction. Retain per-condition summaries rather than pooling panels.
out=[]
def show(panel,rs,key,cond,unit='seed',scale=100):
    sub=pick(rs,**cond)
    assert sub,cond
    parts=group(sub,unit)
    vals=[mean(v,key)*scale for v in parts.values()]
    out.append([panel,' '.join(k+'='+str(v) for k,v in cond.items()),key,unit,len(vals),len(sub),scale,avg(vals)])
    return avg(vals)
d=rows('Review_Tests/diagnosis3/confirm_by_learner.csv')
for arm in ('two','old_pair'):
    for m in ('early','mean'):show('binding',d,'x',dict(condition='moved',arm=arm,metric=m,reference='clear'))
d=rows('Reassignment_Tests/switchlab/learners.csv')
for a in ('native','transfer','fixed','search','random','specialist'):
    for b in ('main','repeat'):show('reassignment',d,'early',dict(panel=b,arm=a))
for f in ('parents','confirmation_parents'):
    d=rows('Mechanisms_Tests/mechanisms/'+f+'.csv')
    for arm in ('H','HD','CH','CHS'):
        for g in ('compose_triple','compose_pair'):show('composition_'+f,d,'mean',dict(arm=arm,group=g))
for a in ('x1','x4','x16','x64','grow'):
    show('capacity',rows('Growth_Tests/sizecheck/tables/probe.csv'),'accuracy',dict(scale=a,phase='triple'))
    show('capacity',rows('Growth_Tests/sizecheck/tables/probe.csv'),'accuracy',dict(scale=a,phase='four'))
d=rows('Recoding/mapping/results.csv')
for panel,mode in sorted(group(d,'panel mode')):show('adapter',d,'triple',dict(panel=panel,mode=mode))
d=rows('Autonomous_Test/autonomous/evidence/scores.csv')
for a,i in sorted(group(pick(d,task='route'),'arm visit')):show('routing',d,'first8192',dict(task='route',arm=a,visit=i))
d=rows('Text/language/scores.csv')
for k in ('test_bpb','grid_counts_bpb'):
    for b in (16384,114688,122880,131072):show('text',d,k,dict(arm='grow',seed=501,bytes=b),scale=1)
d=rows('Adaptive/evidence/per_run.csv')
for arm in ('original','adaptive-d16-r3-p7'):
    for k in ('online','frozen','final'):show('adaptive',d,k,dict(arm=arm),scale=1)
d=rows('Flight_Lab/*/evidence/replication.csv')
for m in ('uniform0','uniform3','self3','noise3'):
    for active in (0,1):show('glider',d,'hit',dict(active=active,method=m))
d=[r for r in rows('Credit_Lab/*/data/returns.csv') if int(r['stage'])>=4]
for m in ('zero','fresh','fixed','scramble','live'):
    for key in ('early','final'):show('returns',d,key,dict(arm=m))
d=rows('Credit_Lab/*/data/match.csv')
for r in d:r['same']=str(int(r['learn_code']==r['test_code']))
for same in (0,1):
    for metric in ('early','area'):show('crossed',d,metric,{'same':str(same)})
d=rows('Shared_Inventor/*/shared/assignment.csv')
for (m,shift) in sorted(group(d,'arm shift')):
    for k in ('good','mean'):show('sorter',d,k,dict(arm=m,shift=shift),'panel')
d=rows('Inventor_Agency_Lab/*/tables/lives.csv')
for arm in ('g0','g128','g16384','native32','l16384','fixed16384'):
    for k in ('early','h32','by16'):show('advice',d,k,dict(arm=arm),'world mapped seed',1)
d=rows('Three_Heads_Lab/*/tables/scores.csv')
for (a,b) in sorted(group(d,'panel arm')):show('horizons',d,'success',dict(panel=a,arm=b),scale=1)
d=rows('Three_Heads_Lab/*/tables/replication_lives.csv')
for (a,) in sorted(group(d,'arm')):show('repeat',d,'success',dict(arm=a),scale=1)
dump('learning','study selection metric unit groups rows multiplier estimate',out)
# One randomized nomination per slot. Leave out one's own learner for the slot mean.
d=rows('Discrete_Credit/*/out/single.csv')
out=[]
for h in ('now','at4','at12'):
    values=[]
    for (s,),block in group(d,'slot').items():
        n=len(block);assert n==len(group(block,'seed'))==512
        mu=mean(block,h)
        for r in block:
            if int(r['admit_top']) or int(r['admit_next']):
                v=200*(2*int(r['topcoin'])-1)*n/(n-1)*(float(r[h])-mu)
            else:v=0.
            values.append(v)
    assert len(values)==6144
    saved=pick(rows('Discrete_Credit/*/out/trial.csv'),test='top_vs_next',h=h)[0]
    expect(avg(values),float(saved['pp']),1e-6)
    out.append([h,len(values),avg(values),saved['low'],saved['high']])
dump('randomized','horizon slots recomputed_pp archived_lower archived_upper',out)
# Historical league milestones. A draw is always half a win.
out=[]
def add(label,rs,cond,keys=('n','wins','ties')):
    sub=pick(rs,**cond)
    out.append([label,' '.join(k+'='+str(v) for k,v in cond.items()),*scores(sub,keys)])
d=rows('League_Lab/*/data/test480.csv')
for r in d:
    if r['arm']=='0':r['wins']=(int(r['pts'])-int(r['draw']))//2
for o in ('quartermaster','raider'):add('league',d,dict(arm=0,map='forts',opponent=o),('n','wins','draw'))
d=rows('Counterplay_Lab/*/data/final.csv')
for b in (-3,-2,-1,80,81):add('switch',d,dict(bank=b,context=0),('n','w','tie'))
d=rows('Succession/*/evidence/confirm512.csv')
for (a,b) in sorted(group(d,'arm test')):add('succession',d,dict(arm=a,test=b))
for fn in ('primary','direct_refit'):
    d=rows('Influence/*/evidence/'+fn+'.csv')
    for (a,b) in sorted(group(d,'arm test')):add('influence_'+fn,d,dict(arm=a,test=b))
d=rows('Residual/*/evidence/duel.csv')
for (arm,) in sorted(group(d,'arm')):add('residual',d,dict(arm=arm))
dump('competition','study selection games wins ties score_pct',out)
base='Decisions/*/evidence/'
d=sum([rows(base+f+'.csv') for f in ['main','rivals','duoref']],[])
worlds=['Forts','Raids','Siege','Winter','Freight','Market','Grid','Lakes','Race','Foundry','Tour']
out=[]
for (arm,opp),rs in sorted(group(d,'arm opponent').items()):
    if opp=='anchor':continue
    groups=group(rs,'world panel id')
    assert len(groups)==len(rs)==11*2*128 and {x['n'] for x in rs}=={'24'}
    for sel,ws in [('all',worlds),('original',worlds[:3]),('new',worlds[4:9]),('other_ten',[x for x in worlds if x!='Lakes'])]+[(w,[w]) for w in worlds]:
        chosen=[r for r in rs if r['world'] in ws]
        counts=scores(chosen)
        players=group(chosen,'id')
        out.append([arm,opp,sel,*counts,sum(scores(v)[-1]>50 for v in players.values())])
dump('worlds','policy opponent panel games wins ties score_pct students_above_half',out)
# Sweep the evaluation mixture without changing policies, rivals or deals.
def result(arm,opp,world):return next(r[6] for r in out if r[:3]==[arm,opp,world])
L=result('value','squared','Lakes');O=result('value','squared','other_ten')
expect(L,90.14);expect(O,46.61)
mix=[['decision_vs_squared',L,O,(L+10*O)/11,(50-O)/(L-O)]]
for a,b in [('peers',0),('rivals',0)]:
    l,o=[result('value',a,w)-result('squared',a,w) for w in ('Lakes','other_ten')]
    mix.append([a,l,o,(l+10*o)/11,(b-o)/(l-o)])
dump('mixture','comparison Lakes other_ten equal_weight Lakes_weight_at_tie',mix)
out=[]
for branch in ['value','squared']:
    readb=lambda k: rows(base+branch+'_'+k+'.csv')
    app=pick(readb('projections'),accepted=1)
    credit=group(app,'id role')
    fitted=group(readb('gates'),'id role')
    assert credit.keys()==fitted.keys()
    for role in ('0','1'):
        pairs=[]
        for i in range(128):
            k=str(i),role
            ps=credit.get(k,[]);gs=fitted.get(k,[])
            assert len(ps)==len(gs)
            assert [int(t['serial']) for t in gs]==list(range(len(gs)))
            pairs.extend(zip(ps,gs))
        pay=[float(p['pay_C']) for p,g in pairs];fr=[float(p['flip_C']) for p,g in pairs]
        ret=[int(g['six']) for p,g in pairs];ch=[int(g['changes']) for p,g in pairs]
        def payoff(ctrl):
            a=pick(readb('behavior'),control=ctrl,role=role)
            return total(a,'six')/total(a,'changes')
        out.append([branch,role,len(pairs),sum(v>0 for v in ch),sum(x>0 for x in ret),sum(x<0 for x in ret),sum(pay)/sum(fr),payoff('individual'),payoff('mute'),corr(pay,ret),corr(fr,ch)])
dump('credit','branch role proposals ever_changed positive negative search_per_change individual_per_change muted_per_change correlation_payoff correlation_frequency',out)

# Review clarifications from the earlier archive.
out=[]
for file in ('cover','plus','lossy'):
    r=rows('v3/studies/scale/inputs/overnight/Triad_Primary_Harness/learner/interaction/'+file+'.csv')
    for (kind,rule,noise),rs in sorted(group(r,'kind strategy p').items()):
        if file=='plus' and (noise!='0.1' or kind not in ['context','cross']):continue
        assert len({x['seed'] for x in rs})==len(rs)
        out.append([file,kind,rule,noise,len(rs),total(rs,'perfect'),mean(rs,'ticks')])
dump('observation','panel machine policy error_rate seeds perfect_8192 mean_ticks',out)
out=[]
for (rule,),rs in sorted(group(rows('v3/studies/compound/forge/data/guard.csv'),'method').items()):
    assert len(rs)==240 and {len(x['log']) for x in rs}=={12}
    n=sum(x['log'].count('1') for x in rs)
    out.append([rule,len({x['donor'] for x in rs}),len(rs),len(rs)*12,n,100*n/(len(rs)*12)])
dump('forge','policy donors sequences orders filled filled_pct',out)
# Leave every game out once as a robustness diagnostic.
duel=pick(d,arm='value',opponent='squared')
out=[]
for w in worlds:
    rest=[r for r in duel if r['world']!=w]
    out.append([w,*scores(rest)])
dump('leave_one_out','omitted games wins ties score_pct',out)
# Compare ordered slots in the two covering designs.
from itertools import combinations
codes=[set(c)|{0} for c in list(combinations(range(1,8),3))[:16]]
assert all(a&b and a-b and b-a and len(a|b)<8 for a,b in combinations(codes,2))
