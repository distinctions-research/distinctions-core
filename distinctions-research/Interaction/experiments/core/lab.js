'use strict';
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const html=fs.readFileSync(path.join(__dirname,'..','Interaction_Lab.html'),'utf8');
const [math,ui]=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
const {model,peak,profile,curve,station}=new Function(math+';return {model,peak,profile,curve,station}')();
const dom={};
for(let el of html.matchAll(/<[^>]+ id="([^"]+)"[^>]*>/g)){
 assert(!dom[el[1]]);dom[el[1]]={value:el[0].match(/value="([-0-9]+)"/)?.[1],style:{},setAttribute(a,b){this[a]=b}};
}
new Function('document',math+'\n'+ui)({getElementById:id=>dom[id]});
function check(){
 for(const id of ['band','clock','shape']) {
  assert(dom[id].innerHTML.includes('<path'));
  assert(!/NaN|Infinity|undefined/.test(dom[id].innerHTML));
 }
}
check();
for(const t of [0,.01,.15,.3,.5,.68,.75,.8,.96,1]){
 let m=model(true,t);
 assert(Math.abs(peak(m).y-m.v)<1.e-14);
 let p=model(false,t);
 if(t>.001)assert(peak(p).y>p.v);
 assert(Math.abs(curve(t,0))<1.e-10);
 dom.tune.value=t*1000;dom.tune.oninput();dom.fast.onclick();check();
 dom.three.onclick();assert.equal(dom.gain.textContent,'0.00%');
 dom.fast.onclick();check();dom.two.onclick();
 dom.pos.value=t*1000;dom.bend.value=100*t;dom.pos.oninput();
 dom.station.value=960+80*t;dom.station.oninput();check();
}
assert(Math.abs(model(false,1).f(Math.PI/3)-.875)<1.e-12);
assert(Math.abs(1/model(true,1).v-.8291695321999273)<1.e-13);
assert(Math.abs(station(1.04).N**3*station(1.04).F-.78)<1.e-13);
assert.equal(station(1).N,1);
dom.reset.onclick();check();
console.log('Embedded-JavaScript algebra and controls checked on a minimal DOM.');
