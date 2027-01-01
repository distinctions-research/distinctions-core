'use strict';
// Run the actual embedded equations and handlers without installing browser dependencies.
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const html=fs.readFileSync(path.join(__dirname,'..','Reaction_Lab.html'),'utf8');
const scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(scripts.length,2);
assert(!/<(?:script|link|iframe|img)[^>]*\b(?:src|href)\s*=/i.test(html));
const [math,ui]=scripts;
const {geometry,network,levels,machine,testCost}=new Function(math+';return {geometry,network,levels,machine,testCost}')();
const dom={};
for(const el of html.matchAll(/<([a-z0-9]+)\s[^>]*?id="([^"]+)"[^>]*>/g)){
 const [tag,type,id]=el;
 assert(!dom[id],id);
 function attr(k){return tag.match(new RegExp('\\b'+k+'="([^"]+)"'))?.[1]}
 dom[id]={type,textContent:(id==='hiddenGap'?'0':undefined),value:attr('value'),min:+attr('min'),max:+attr('max'),style:{},setAttribute(a,b){this[a]=b}};
}
for(const link of html.matchAll(/(?:href="#|for=")([^"]+)"/g))assert(dom[link[1]],link[1]);
new Function('document',math+'\n'+ui)({getElementById:id=>dom[id]});
let passes=0;
const near=(x,y,tol=1.e-10)=>assert(Math.abs(x-y)<=tol*(1+Math.abs(y)),String([x,y]));
function check(){
 for(const [id,e] of Object.entries(dom)){
  if(e.type==='button')assert.equal(typeof e.onclick,'function',id);
  if(e.type==='input'){
   assert.equal(typeof e.oninput,'function',id);
   assert(+e.value>=e.min&&+e.value<=e.max,id);
  }
  if(e.type==='output')assert(e.textContent!==undefined,id);
  assert(!/NaN|Infinity|undefined/.test([e.textContent,e.innerHTML].join(' ')),id);
  if(e.type==='svg'){
   const height={networkPlot:230,gainPlot:265,energyPlot:210,testPlot:265,cutPlot:265}[id];
   assert(e.innerHTML.includes('<text')&&e.innerHTML.includes('<line'),id);
   const point=(x,y)=>assert(x>=0&&x<=600&&y>=0&&y<=height,[id,x,y].join(' '));
   for(const p of e.innerHTML.matchAll(/[ML]([-.0-9e+]+),([-.0-9e+]+)/g))point(+p[1],+p[2]);
   for(const p of e.innerHTML.matchAll(/(?:x|cx|x1|x2)="([-.0-9e+]+)" (?:y|cy|y1|y2)="([-.0-9e+]+)"/g))point(+p[1],+p[2]);
   if(id==='gainPlot'||id==='testPlot')assert(e.innerHTML.includes('<path'));
  }
 }
 passes++;
}
function input(id,x){dom[id].value=String(x);dom[id].oninput()}
check();
for(const name of ['chain','ring','ladder']){
 dom[name].onclick();check();
 for(let d=3;d<=15;d++){
  input('length',d);
  for(const J of [.05,.25,.75,1]){
   input('weak',J);
   for(const blend of [0,.33,1]){
    input('mix',blend*100);check();
    const m=network(name,d,J,blend),I=Array(m.edges.length).fill(0);
    near(m.best[0],1);near(m.best[d],0);
    assert(m.cost>=m.optimum-1e-10);
    const jumps=m.terms.map(([i,j,w])=>{
     const t=w*(m.best[i]-m.best[j]); I[i]+=t;I[j]-=t;
     return Math.abs(m.depth[i]-m.depth[j])
    });
    assert(Math.max(...jumps)<=1);
    for(let i=0;i<I.length;i++){
     assert(m.gain[i]>=-1e-10&&m.gain[i]<=1+1e-10);
     near(I[i],i===0?m.optimum:i===d?-m.optimum:0);
    }
    const step=network(name,d,J,1);
    near(m.cost,m.optimum+blend*blend*(step.cost-m.optimum));
    if(name!=='ladder')near(m.resistance,(d-2+2/J**2)/(name==='ring'?48:24));
   }
  }
 }
}
// Independently act with the Pauli Hamiltonians on every basis vector.
// Y⊗Y either flips with a minus sign when the bits are equal or with
// a plus sign otherwise. The projected matrices are real.
function pauliCost(net,J,g){
 const n=2**net.points.length;
 function mult(vec,withContact){
  const res=Array(n).fill(0);
  for(let a=0;a<n;a++)if(vec[a]!==0)net.edges.forEach(([p,q],e)=>{
   const z=Boolean(a&(1<<p))===Boolean(a&(1<<q))?1:-1;
   const f=a^(1<<p)^(1<<q);
   const t=k=>J[e][k]*(withContact?g[e][k]:1)*vec[a];
   res[f]+=t(0)-z*t(1);res[a]+=z*t(2);
  });
  return res;
 }
 let cost=0;
 for(let j=0;j<n;j++){
  const e=Array(n).fill(0);e[j]=1;
  const GC=mult(mult(e,true),false),CG=mult(mult(e,false),true);
  for(let k=0;k<n;k++)cost+=(GC[k]-CG[k])**2;
 }
 return cost/n;
}
for(const name of ['chain','ring','ladder']){
 const w=network(name,3,.25,.3);
 near(pauliCost(w,w.strong.map(a=>[a,a,a]),w.gain.map(a=>[a,a,a])),w.cost);
 const J=w.edges.map((_,i)=>[1,.3+.1*i,.9-.08*i]);
 const gains=w.edges.map((_,i)=>[.4*i,.25,.05*i*i]);
 let dir=0;
 for(const [e,f] of w.pairs)for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b)
  dir+=4*(J[e][a]*J[f][b]*(gains[e][a]-gains[f][b]))**2;
 near(pauliCost(w,J,gains),dir);
}
// Compare the independently assembled 16-line model in machines/machine.py.
const m=machine(1/32,4);
near(m.ready,.99571307,1e-8);near(m.info,.89380465,1e-8);near(m.accuracy,.99896248,1e-8);
near(m.mean,.35715198,1e-8);near(m.power,.06839914750643519);
const cold=machine(1/32,.5);
near(cold.ready,.53271474,1e-8);near(cold.info,.03130428,1e-8);near(cold.power,0);
for(const [i,{u}] of levels.states.entries())for(const [j,{u:q}] of levels.states.entries()){
 near(u.reduce((s,x,k)=>s+x*q[k],0),+(i===j));
 near(levels.edges[i][j],levels.edges[j][i]);
}
for(const b of [.5,1.5,4])for(const f of [-.125,-1/32,0,1/32,.125]){
 input('field',f);input('cool',b);check();
 const x=machine(f,b),y=machine(-f,b);
 near(x.power,y.power);near(x.mean,-y.mean);near(x.info,y.info);near(x.accuracy,y.accuracy);
 near(x.ready,y.ready);near(x.p.reduce((s,p)=>s+p,0),1);
 near(x.right-x.left,6*f);assert(x.power>=0);
 for(let i=0;i<4;i++)near(x.p[i],y.p[3-i]);
 for(const theta of [0,1,30,60,90])for(const v of [0,.01,.25,.5]){
  input('angle',theta);input('strength',v);check();
  near(testCost(f,v,theta)+testCost(f,v,90-theta),4*(f*v)**2);
 }
}
for(const id of ['weaken','uniform','step','relax','cold','repair','reference','flip','aligned','transverse','reset']){
 dom[id].onclick();check();
}
assert.equal(dom.chain['aria-pressed'],'true');near(+dom.weak.value,.25);near(+dom.field.value,1/32);
for(const n of [4,5,9,15,51,100,125,160]){
 input('nBits',n);
 for(const k of [0,20,40,49,50,70,90,100]){
  input('lost',k);check();
  const b=Math.round(n*k/100),risk=Math.min(.5,(4**b-1)/(2*(2**n-1)));
  assert(Math.abs(parseFloat(dom.maxRisk.textContent.replace('−','-'))-risk)<0.0006);
 }
 dom.missOne.onclick();check();assert.equal(dom.lostView.textContent,'1 of '+n);
 dom.missHalf.onclick();check();assert.equal(parseFloat(dom.maxRisk.textContent),.5);
}
dom.reset.onclick();check();assert.equal(dom.lostView.textContent,'40 of 100');
console.log('Reaction lab checked '+passes+' UI states, SVG geometry, all controls, direct Pauli matrices, current balance and the 16-line recorder.');
