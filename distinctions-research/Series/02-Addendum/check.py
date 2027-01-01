"""Rebuild all tables in this addendum from game logs and saved deterministic traces.
Python 3.12, standard library, run without -O. See README for optional native replay.
"""
from pathlib import Path
import sys,csv,io,hashlib
from statistics import mean,stdev,correlation
from itertools import product,combinations
from collections import defaultdict
if not __debug__:raise SystemExit('Run with assertions enabled.')
root=Path(__file__).resolve().parent
if '--make' not in sys.argv:
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,n=line.split('  ',1)
        assert hashlib.sha256((root/n).read_bytes()).hexdigest()==h,n
    print('File digests matched')
def read(n):
    with open(root/n) as f:return list(csv.DictReader(f))
def save(n,fields,rows):
    t=io.StringIO()
    out=csv.writer(t,lineterminator='\n')
    out.writerow(fields.split())
    for row in rows:
        assert len(row)==len(fields.split())
        out.writerow([f'{x:.8f}' if isinstance(x,float) else x for x in row])
    f=root/'checks'/(n+'.csv')
    if '--make' in sys.argv:f.write_text(t.getvalue())
    else:assert f.read_text()==t.getvalue(),n
    print(n,len(rows),'rows')
ids=list(product(range(100,196),range(2)))
def index(rows,cols):
    d={tuple(int(r[c]) for c in cols.split()):r for r in rows}
    assert len(d)==len(rows)
    return d
def s(r,k):return int(r[k])
def total(z,k):return sum(s(r,k) for r in z)
def rate(z):return 100*(total(z,'wins')+.5*total(z,'ties'))/total(z,'n')
def cmp(a,b):return sum(x!=y for x,y in zip(a,b,strict=True))
def acc(r):return 1.25*s(r,'correct')
# Raw sweep, including prefix and target accounting.
pred=index(read('trace/predictions.csv'),'arm B seed family')
raw=[tuple(map(int,r)) for f in ('s1a','s1b') for r in csv.reader(open(root/'inputs'/(f+'.csv')))]
ref={(a,b,i,j):(c,t,p,n) for i,j,a,b,share,c,t,p,n in raw if a in (2,3)}
assert len(pred)==len(ref)==4224
for k,r in pred.items():
    c,t,p,n=ref[k]
    assert (c,t,p,n)==tuple(s(r,f) for f in ['correct','pre','length','count'])
    assert len(r['trace'])==p+80 and r['trace'][:p].count('1')==t and r['trace'][p:].count('1')==c
res=[]
for a in (2,3):
    for r in read('inputs/budget.csv'):
        b=int(r['templates_per_step'])
        z=[pred[a,b,i,j] for i,j in ids]
        ref=[pred[a,0,i,j] for i,j in ids]
        assert abs(mean(map(acc,z))-float(r['Y_pct' if a==2 else 'XY_pct']))<1e-7
        assert abs(total(z,'count')/len(z)-float(r['Y_tests' if a==2 else 'XY_tests']))<1e-7
        diff=[cmp(x['trace'][-80:],y['trace'][-80:]) for x,y in zip(z,ref)]
        if a==3:assert sum(diff)==0
        res.append([a,b,mean(map(acc,z)),total(z,'prefix_count')/192,(total(z,'count')-total(z,'prefix_count'))/192,
                  sum(cmp(x['trace'][:-80],y['trace'][:-80]) for x,y in zip(z,ref)),sum(diff)])
save('sweep','arm limit accuracy_pct mean_prefix_tests mean_target_tests changed_prefix_choices changed_target_choices',res)
# Factorial intervention. Replayed targets always contain 80 decisions.
schedules=index(read('trace/phase.csv'),'arm B mode seed family')
assert len(schedules)==7680
res=[];seeds=[]
for a,b in product([2,3],[100,300,500,1000,30000]):
    for mode in range(4):
        z=[schedules[a,b,mode,i,j] for i,j in ids]
        for (i,j),x in zip(ids,z):
            if mode in [0,3]:assert x['trace']==pred[a,b if mode else 0,i,j]['trace']
            assert len(x['trace'])==s(x,'length')+80 and x['trace'][-80:].count('1')==s(x,'correct')
            assert x['trace'][:-80]==pred[a,b if mode&1 else 0,i,j]['trace'][:-80]
            if not mode&1:assert s(x,'prefix_count')==0
            if not mode&2:assert s(x,'prefix_count')==s(x,'count')
        d=sum(cmp(x['trace'][-80:],pred[a,b,i,j]['trace'][-80:]) for (i,j),x in zip(ids,z))
        res.append([a,b,mode,mean(map(acc,z)),total(z,'prefix_count')/192,(total(z,'count')-total(z,'prefix_count'))/192,d])
    if a==2:
        for i in range(100,196):
            u=[mean(acc(schedules[a,b,m,i,j]) for j in range(2)) for m in range(4)]
            seeds.append([b,i,*u,u[1]-u[2]])
save('phase','arm limit mode accuracy_pct mean_prefix_tests mean_target_tests decisions_different_from_both',res)
save('seeds','limit seed neither prefix_only target_only both prefix_minus_target_pp',seeds)
# Compare rule arrays, holding other current state fixed.
swaps=index(read('trace/cross.csv'),'arm state archive seed family')
assert len(swaps)==4608
res=[]
for a,h,k in product((2,3),range(2),range(6)):
    z=[swaps[a,h,k,i,j] for i,j in ids]
    for (i,j),x in zip(ids,z):
        assert s(x,'correct')==x['trace'].count('1') and len(x['trace'])==80
        if h==k:assert x['trace']==schedules[a,1000,h,i,j]['trace'][-80:]
        if k in (2,5):assert x['rules']==swaps[a,h,1,i,j]['rules']
    diffs=[mean(acc(swaps[a,h,k,i,j])-acc(swaps[a,h,0,i,j]) for j in (0,1)) for i in range(100,196)]
    different=sum(cmp(x['trace'],swaps[a,1,1,i,j]['trace']) for x,(i,j) in zip(z,ids))
    res.append([a,h,k,mean(map(acc,z)),mean(diffs),stdev(diffs)/96**.5,sum(t>0 for t in diffs),
                sum(t==0 for t in diffs),different,total(z,'rules')/192,total(z,'wide_rules')/192])
    if a==2 and k==3:assert [x['rules'] for x in z].count('1')==190 and [x['rules'] for x in z].count('2')==2
    if a==2 and k in (4,5):assert all(sum(s(swaps[a,h,k,i,j],'correct')-s(swaps[a,h,1,i,j],'correct') for j in range(2))<0 for i in range(100,196))
save('cross','arm state archive accuracy_pct effect_vs_base_archive_pp paired_se gain_seeds ties decisions_different_from_rich mean_rules mean_wide',res)
# Fixed opponents, starting peers, direct duels and repeated monitoring deals.
worlds='Forts Raids Siege Winter Freight Market Grid Lakes Race Foundry Tour'.split()
groups={'original':worlds[:3],'new':worlds[4:9],'new4':worlds[4:7]+[worlds[8]],'Winter':['Winter'],'Lakes':['Lakes'],
        'new_eval':worlds[9:],'eval':[worlds[3]]+worlds[9:],'other_ten':[x for x in worlds if x!='Lakes'],'all':worlds}
orig={(r['policy'],r['opponent'],r['panel']):r for r in read('inputs/worlds.csv')}
rows=[]
for scenario in ['main','duoref','track872','track896','track928','track960']:
    ds=read('inputs/'+scenario+'.csv')
    sets=defaultdict(list)
    for r in ds:sets[r['arm'],r['opponent']].append(r)
    for (a,o),block in sorted(sets.items()):
        for k,w in groups.items():
            z=[r for r in block if r['world'] in w]
            if {r['world'] for r in z}!=set(w):continue
            assert total(z,'n')==len(w)*(1024 if scenario.startswith('track') else (3072 if o=='anchor' else 6144))
            v=rate(z)
            if (a,o,k) in orig and not scenario.startswith('track'):assert abs(v-float(orig[a,o,k]['score_pct']))<1e-7
            rows.append([scenario,a,o,k,total(z,'n'),total(z,'wins'),total(z,'ties'),v])
save('games','panel arm opponent group games wins draws score_pct',rows)
# Separate orders and tactics. Recompute per-change values from deployed evidence.
credit={(r['branch'],int(r['role'])):r for r in read('inputs/credit.csv')}
rows=[];beg=[]
for arm in ['value','squared']:
    log=read('inputs/'+arm+'_projections.csv')
    behavior=read('inputs/'+arm+'_behavior.csv')
    gates=read('inputs/'+arm+'_gates.csv')
    beg.append({s(r,'id'):r for r in log if s(r,'step')==865})
    for role in (0,1):
        zz=[r for r in log if s(r,'role')==role and s(r,'accepted')]
        z=sorted(zz,key=lambda r:(s(r,'id'),s(r,'step')))
        g=sorted([r for r in gates if s(r,'role')==role],key=lambda r:(s(r,'id'),s(r,'serial')))
        assert len(z)==len(g)==int(credit[arm,role]['proposals']) and [x['id'] for x in z]==[x['id'] for x in g]
        pay=[float(r['pay_C']) for r in z]
        out=[sum(pay)/sum(float(r['flip_C']) for r in z)]
        for mode in ['individual','mute']:
            t=[r for r in behavior if r['control']==mode and s(r,'role')==role]
            out.append(total(t,'six')/total(t,'changes'))
        out.append(correlation(pay,[s(r,'six') for r in g]))
        for k,v in zip(['search_per_change','individual_per_change','muted_per_change','correlation_payoff'],out):
            assert abs(v-float(credit[arm,role][k]))<1e-7
        rows.append([arm,role,len(z),*out])
save('credit','arm role proposals provisional individual joint correlation',rows)
u,v=beg
assert u.keys()==v.keys()==set(range(128))
assert sum(u[i]['accepted']!=v[i]['accepted'] for i in u)==33
assert [total(z.values(),'accepted') for z in beg]==[100,111]
# Minimality for arbitrary finite strict partial orders.
def below(n):
    pairs=[(i,j) for i,j in product(range(n),repeat=2) if i!=j]
    for b in range(1<<len(pairs)):
        R={p for i,p in enumerate(pairs) if b>>i&1}
        if all((i,k) in R for i,j in R for h,k in R if h==j):yield R
def goals(Y):
    for n in range(1,len(Y)+1):
        for g in combinations(Y,n):yield set(g)
def exact(pi,R,Q,G):
    A={z for z,v in enumerate(pi) if v in G}
    return {pi[z] for z in A if all((t,z) not in R for t in A)}=={v for v in G if all((w,v) not in Q for w in G)}
def theorem(pi,R,Q):
    for v in set(pi):
        L={a for a,b in Q if b==v}
        B=[{pi[a] for a,b in R if b==z} for z,c in enumerate(pi) if c==v]
        if not all(L<=b for b in B) or L not in B:return False
    return True
count=0
for n,m in [(3,2),(3,3),(4,2),(4,3)]:
    maps=[p for p in product(range(m),repeat=n) if len(set(p))==m]
    specs=[(q,list(goals(range(m)))) for q in below(m)]
    for r,pi in product(list(below(n)),maps):
        for q,gs in specs:
            ok=[exact(pi,r,q,g) for g in gs]
            assert all(ok)==theorem(pi,r,q)
            if not all(ok):assert min(len(g) for g,b in zip(gs,ok) if not b)<=1+max(sum(all((w,z) not in r for w,a in enumerate(pi) if a==v) for z,b in enumerate(pi) if b==v) for v in set(pi))
            count+=1
print('Checked',count,'labeled finite order/map triples at a fixed start')
for r in range(1,9):
    # s=0. Underlying a_i and z_i map to i and r+1 respectively.
    pi=[0]+list(range(1,r+1))+[r+1]*r
    R={(0,j) for j in range(1,len(pi))}|{(i,r+i) for i in range(1,r+1)}
    Q={(0,i) for i in range(1,r+2)}
    bad=[g for g in goals(range(r+2)) if not exact(pi,R,Q,g)]
    assert bad==[set(range(1,r+2))]
print('Sharp examples passed for fiber sizes 1 through 8.')
