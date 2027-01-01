'use strict'
// Offline checks for the real two-axis example, including the actual UI handlers.
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const {I,X,Z,W,id,lx,lz,mul,kron,combine,trace,mean,questions,prepare,dephase,observe,mount}=
  require('../Reader/bit.js')
const close=(x,y)=>assert.ok(Math.abs(x-y)<1e-12,String(x)+' versus '+String(y))
const equal=(a,b)=>{
  assert.equal(a.length,b.length)
  a.forEach((row,i)=>{
    assert.equal(row.length,b[i].length)
    row.forEach((v,j)=>close(v,b[i][j]))
  })
}
const transpose=a=>a.map((row,i)=>row.map((_,j)=>a[j][i]))
const zero=id.map(row=>row.map(()=>0))
equal(I,[[1,0],[0,1]])
equal(X,[[0,1],[1,0]])
equal(Z,[[1,0],[0,-1]])
equal(W,[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
equal(W,transpose(W))
equal(mul(W,W),id)
close(trace(W),0)
const catalogue=[...questions.flat(),W]
assert.equal(catalogue.length,10)
catalogue.forEach((a,i)=>{
  equal(a,transpose(a))
  equal(mul(a,a),id)
  catalogue.forEach((b,j)=>close(mean(a,b),i===j?4:0))
})
for(const kept of [id,kron(X,I),kron(Z,I),lz])equal(dephase(kept),kept)
for(const lost of [lx,W,kron(X,X),kron(Z,X)])equal(dephase(lost),zero)
const high=prepare(1),low=prepare(-1)
equal(mul(high,low),zero)
equal(dephase(high),dephase(low))
const positive=combine(id,W,.5,.5)
const negative=combine(id,W,.5,-.5)
for(const projector of [positive,negative]){
  equal(mul(projector,projector),projector)
  close(trace(projector),2)
}
equal(mul(positive,negative),zero)

class Element{
  constructor(){this.children=[];this.attributes={}}
  append(x){this.children.push(x)}
  setAttribute(k,v){this.attributes[k]=v}
}
const html=fs.readFileSync(path.join(__dirname,'../Reader/bit.html'),'utf8')
const els={}
for(const [,id] of html.matchAll(/\bid="([^"]+)"/g)){
  assert.ok(!els[id],'Duplicate id '+id)
  els[id]=new Element()
}
for(const [,id] of html.matchAll(/(?:for|aria-describedby)="([^"]+)"/g))assert.ok(els[id])
assert.ok(html.includes('../Read.html#Guide/FourQuestions.md'))
assert.match(html,/id="t" type="range" min="-1" max="1" step="0.02" value="1"/)
els.t.value='1'
els.dephase.checked=false
mount({getElementById:id=>els[id],createElement:()=>new Element()})
const number=el=>Number(el.textContent.replace('−','-'))
const entries=section=>section.children.map(row=>row.children.slice(1).map(number))
const basis=els.matrix.children[1]
const means=[[1,0,0],[0,0,0],[0,0,0]]
assert.equal(els.demo.hidden,false)
for(const erase of [false,true]){
  els.dephase.checked=erase
  els.dephase.onchange()
  for(let i=-50;i<=50;i++){
    const t=i/50, display=observe(t,erase)
    const prob=erase?.5:(i+50)/100
    close(trace(display.rho),1)
    equal(display.rho,transpose(display.rho))
    // Convex combination of orthogonal normalized projectors ensures positivity.
    equal(display.rho,combine(low,high,1-prob,prob))
    close(mean(display.rho,positive),prob)
    close(display.w,erase?0:t)
    close(display.prob,prob)
    close(display.check,erase?0:1)
    equal(display.reads,means)
    els.t.value=String(t)
    els.t.oninput()
    equal(entries(basis),display.rho)
    equal(entries(els.outputs),means)
    close(number(els.value),t)
    assert.equal(els.pplus.textContent,Math.round(100*prob)+'%')
    assert.equal(els.pminus.textContent,(100-Math.round(100*prob))+'%')
    assert.equal(els.bar.value,100-Math.round(100*prob))
    assert.equal(els.zeros.textContent,'8 of 8 zero')
    assert.equal(els.means.className,erase?'erased':'')
    assert.ok(els.calibration.textContent.endsWith(erase?'0.':'+1.'))
  }
}
els.dephase.checked=false
els.dephase.onchange()
for(const [id,t] of [['minus',-1],['middle',0],['plus',1]]){
  els[id].onclick()
  close(number(els.value),t)
  assert.equal(els.pplus.textContent,(50+50*t)+'%')
  for(const k of ['minus','middle','plus'])assert.equal(els[k].attributes['aria-pressed'],String(k===id))
}
console.log('Hidden bit passed all 202 input and map combinations, ten matrix tests, endpoint separation, calibration and controls.')
