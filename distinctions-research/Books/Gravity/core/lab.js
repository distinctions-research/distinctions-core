'use strict';
// Run the actual embedded equations and handlers without installing browser dependencies.
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const html=fs.readFileSync(path.join(__dirname,'..','Gravity_Cost_Lab.html'),'utf8');
const scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(scripts.length,2);
assert(!/<(?:script|link|iframe|img)[^>]*\b(?:src|href)\s*=/i.test(html));
const [math,ui]=scripts;
const {order,pool,response,ratio,inventory}=new Function(math+';return {order,pool,response,ratio,inventory}')();
const dom={};
for(const el of html.matchAll(/<([a-z0-9]+)\s[^>]*?id="([^"]+)"[^>]*>/g)){
 const [tag,type,id]=el;
 assert(!dom[id],id);
 function attr(k){return tag.match(new RegExp('\\b'+k+'="([^"]+)"'))?.[1]}
 dom[id]={type,value:attr('value'),min:+attr('min'),max:+attr('max'),style:{},setAttribute(a,b){this[a]=b}};
}
for(const link of html.matchAll(/(?:href="#|for=")([^"]+)"/g))assert(dom[link[1]],link[1]);
new Function('document',math+'\n'+ui)({getElementById:id=>dom[id]});
let passes=0;
const near=(x,y,tol=1.e-10)=>assert(Math.abs(x-y)<=tol*(1+Math.abs(y)),String([x,y]));
function check(){
 for(const [id,el] of Object.entries(dom)){
  if(el.type==='button')assert.equal(typeof el.onclick,'function',id);
  if(el.type==='input'){
   assert.equal(typeof el.oninput,'function',id);
   assert(+el.value>=el.min&&+el.value<=el.max,id);
  }
  if(el.type==='output')assert(el.textContent!==undefined,id);
  assert(!/NaN|Infinity|undefined/.test([el.textContent,el.innerHTML].join(' ')),id);
 }
 for(const [id,h] of [['orderPlot',278],['responsePlot',262],['poolPlot',245]]){
  const svg=dom[id].innerHTML;
  assert(svg.includes('<line')&&svg.includes('<text'));
  if(id==='orderPlot'){
   assert(svg.includes('<rect'));
   assert.equal([...svg.matchAll(/<rect |<circle /g)].length,8);
  }else{
   assert(svg.includes('<path')&&svg.includes('<circle'));
   let count=0;
   for(const m of svg.matchAll(/[ML]([-.0-9e+]+),([-.0-9e+]+)/g)){
    const x=+m[1],y=+m[2];
    assert(x>=0&&x<=600&&y>=0&&y<=h,[id,x,y].join(' '));
    count++;
   }
   assert(count>=321);
  }
 }
 passes++;
}
function input(id,x){dom[id].value=String(x);dom[id].oninput()}
const ratios=[99/64,1,663/1024,60/143,22287/81920,3/17,30015/262144];
const f=order(4,1);
near(f.C,67/70);
near(f.s,-1/11025);
near(f.P,1/10);
near(f.Q,1/105);
near(f.b,0);
check();
for(let n=3;n<=9;n++){
 input('dim',n);
 dom.equal.onclick();
 assert.equal(dom.residual.textContent==='0',n===4);
 check();
 const r=ratio(n);
 near(r,ratios[n-3]);
 for(const w of [.1,1,1/r,3.6,9]){
  if(w===1/r){dom.match.onclick();assert.equal(dom.residual.textContent,'0')}
  else input('weight',w);
  check();
  const o=order(n,w);
  near(r,6*o.Q*o.bq/(o.P*o.bp));
  near(o.b,-o.P*o.bp+6*w*o.Q*o.bq);
  near(o.res,1-w*ratios[n-3]);
  for(const error of [.01,.08,.35])for(const y of [.05,.55,.97]){
   const m=pool(o,error,y);
   let prev=0;
   for(const sign of [-1,1]){
    prev=-1;
    for(const d of [0,.05,1,4,6]){
     const a=m.allocate(sign*d);
     near(a.Ah+a.Af,m.A);
     assert(a.Ah>m.M&&a.Af>m.F);
     assert(a.extra>prev);
     prev=a.extra;
     if(d===0){
      near(a.Ah/m.M,a.Af/m.F);
      near(a.P,m.Pmin);
     }
    }
   }
   const p=x=>2*x*m.l*(m.d+Math.atanh(x*m.l/m.A));
   const e=m.lambda*1.e-6;
   const stock=inventory(m,2.,3.);
   near(stock.total,2*m.lambda+3*m.Pmin);
   near(stock.slope,2+3*(p(m.lambda+e)-p(m.lambda-e))/(2*e),1.e-7);
   near(m.price,(p(m.lambda+e)-p(m.lambda-e))/(2*e),5.e-8);
   near(w*m.price,(p(m.lambda+e*w)-p(m.lambda-e*w))/(2*e),1.e-7);
  }
 }
}
for(const i of [1,35])for(const j of [5,97]){
 input('error',i);input('pressure',j);
 for(const k of [-6,0,6]){input('split',k);check()}
 dom.balance.onclick();check();
 assert.equal(dom.extra.textContent,'0%');
}
for(const slot of [0,1,10])for(const horizon of [0,2,10]){
 input('costSlot',slot);input('reserve',horizon);check();
 const q=pool(order(9,9),.35,.97);
 near(+dom.inventory.textContent,Number((q.lambda*slot+q.Pmin*horizon).toFixed(1)));
}
for(const b of [0,.1,1,2.5])for(const a of [-1,-.4,0,.22,1]){
 input('drive',b);input('barrier',a);
 for(const z of [0,.25,1]){
  input('payload',z);check();
  const m=response(b,a,z),h=1.e-6;
  near(m.max/m.min,m.ratio);
  near(m.slope,(response(b,a,h).mean-response(b,a,-h).mean)/(2*h),1.e-8);
  near(m.mean,Math.tanh(z+Math.atanh(Math.tanh(b)*Math.tanh(a*z))));
  near(m.information,4*z*z*m.prob*(1-m.prob));
  if(z===0){near(m.prob,response(b,0,0).prob);near(m.mean,0);near(m.information,0)}
  if(b===0)near(m.mean,Math.tanh(z));
 }
}
for(const [id,target,x] of [['lower','barrier',-1],['upper','barrier',1],['passive','drive',0],['zero','payload',0],['apply','payload',.25]]){
 dom[id].onclick();check();near(+dom[target].value,x);
}
dom.reset.onclick();check();
assert.equal(dom.dimOut.textContent,'4D');assert.equal(dom.residual.textContent,'0');
assert.equal(dom.hPrice.textContent,dom.fPrice.textContent);
console.log('Gravity lab checked '+passes+' states, embedded equations, all controls and SVG coordinates on a minimal DOM.');

