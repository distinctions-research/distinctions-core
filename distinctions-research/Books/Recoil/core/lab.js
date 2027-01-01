'use strict';
// Run the actual embedded equations and handlers without installing browser dependencies.
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const html=fs.readFileSync(path.join(__dirname,'..','Clock_Recoil_Lab.html'),'utf8');
const scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(scripts.length,2);
assert(!/<(?:script|link|iframe|img)[^>]*\b(?:src|href)\s*=/i.test(html));
const [math,ui]=scripts;
const {clock,bound,device,motion,resonator}=new Function(math+';return {clock,bound,device,motion,resonator}')();
const dom={};
for(const el of html.matchAll(/<([a-z0-9]+)\s[^>]*?id="([^"]+)"[^>]*>/g)){
 const [tag,type,id]=el;
 assert(!dom[id],id);
 function attr(k){return tag.match(new RegExp('\\b'+k+'="([^"]+)"'))?.[1]}
 dom[id]={type,textContent:(id==='stiffness'?'0.250':undefined),value:attr('value'),min:+attr('min'),max:+attr('max'),style:{},setAttribute(a,b){this[a]=b}};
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
   assert(e.innerHTML.includes('<text')&&e.innerHTML.includes('<line'),id);
   let count=0;
   for(const p of e.innerHTML.matchAll(/[ML]([-.0-9e+]+),([-.0-9e+]+)/g)){
    const x=+p[1],y=+p[2];
    assert(x>=0&&x<=600&&y>=0&&y<=272,[id,x,y].join(' '));count++;
   }
   if(id==='recordPlot'&&dom.perStep.textContent==='—')assert.equal(count,0);
   else assert(count>=(id==='clockPlot'?8:id==='recordPlot'?6:642),id);
  }
 }
 passes++;
}
function input(id,x){dom[id].value=String(x);dom[id].oninput()}
check();
for(const p of [-1.5,-.85,-.15,0,.05,.75,1.5]){
 input('P',p);
 for(const s of [0,.01,.22,1]){
  input('step',s);
  for(const b of [-1.25,-.1,0,.45,1.25]){
   input('offset',b);
   const m=clock(p,s,b);
   near(m.after-m.before,s*Math.exp(p)*(p*p/2+b));
   near(m.heat,s*s*(p*p/2+b)**2/2);
   check();
  }
  dom.cancel.onclick();check();
  assert.equal(dom.difference.textContent,'0');
  assert.equal(dom.sharp.textContent,'0');
 }
}
dom.reset.onclick();check();
for(const N of [1,300,2000])for(const B of [1,32,256])for(const gain of [0,1,2]){
 input('returns',N);input('capacity',B);input('gain',gain);check();
}
assert.equal(bound(1.01,1,2),null);
for(const v of [0,1e-8,.0001,.15,.52,.75,.9999,1]){
 const d=bound(v,83,32);
 const term=x=>x===0?0:x*Math.log2(x);
 near(d.rate,1+term((1+v)/2)+term((1-v)/2));
 assert(d.total+1e-13>=d.floor);
}
for(const a of [-.95,-.6,0,.4,.95])for(const b of [0,.4,2]){
 const model=device(a,b),u=a*Math.tanh(b),r=.08,eps=1e-5;
 near(model.slope,(model.G(eps)-model.G(-eps))/(2*eps));
 near(model.k,-model.force(eps)/eps);
 near(model.force(model.minX),0);
 assert.equal(model.minX>0,u>0);
 input('drive',b);input('wiring',a);
 for(const e of [-3,-.1,0,.2,3]){
  const z=Math.tanh(e/2),mG=(1+u)*z/(1+u*z*z),Gmid=(1-u*u)*z/(1-u*u*z*z);
  const q=r*(1-u*u*z*z)/(1+u*z*z);
  near(model.G(e),(mG+q*Gmid)/(1+q));
  near(model.force(e),-(model.potential(e+eps)-model.potential(e-eps))/(2*eps));
  input('load',e);check();
 }
 for(const mass of [.5,3])for(const x of [0,.1,2]){
  const seq=motion(model,x,mass);assert.equal(seq.length,321);
  for(const [y,v] of seq)near(mass*v*v/2+model.potential(y),model.potential(x),1e-9);
 }
}
for(const id of ['zeroOffset','zeroP','few','many','flip','unload','apply','trajectoryView','center','nudge','neutral','passive','energyView','reset']){
 dom[id].onclick();check();
}
dom.trajectoryView.onclick();
for(const x of [0,.01,1,2])for(const m of [.5,1,3]){input('start',x);input('mass',m);check()}
dom.reset.onclick();check();assert.equal(dom.energyView['aria-pressed'],'true');
near(+dom.P.value,.8);near(+dom.mass.value,1);near(+dom.wiring.value,.75);
for(const b of [0,.2])for(const l of [0,.01,.6])for(const k of [1,5,12,16]){
 input('initialLoad',b);input('transfer',l);input('rotorTurns',k);check();
 near(resonator(b,l,k).E,2*Math.PI**2*k*k*(b+l*.25)**2)
}
for(const id of ['noTransfer','balanced','transferOn','reset']){dom[id].onclick();check()}
console.log('Clock recoil lab checked '+passes+' UI states, all controls, bounded SVG paths, entropy, response and spring-energy conservation on a minimal DOM.');
