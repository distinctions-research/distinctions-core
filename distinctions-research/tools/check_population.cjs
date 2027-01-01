'use strict'
// Exercise the exact script embedded in the offline page.
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const vm=require('node:vm')
const {createHash}=require('node:crypto')
const html=fs.readFileSync(path.join(__dirname,'../Reader/population.html'),'utf8')
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1]
for(const data of [code,html.match(/<style>([\s\S]+?)<\/style>/)[1]]){
  assert.ok(html.includes('sha256-'+createHash('sha256').update(data).digest('base64')))
}
for(const link of ['../Guide/Recruitment.md','../distinctions-lean/Distinctions/Observer/SustainWindow.lean'])
  assert.ok(html.includes('href="'+link+'"'))
let tick=null
const sandbox={setInterval:f=>{tick=f;return 1},clearInterval:()=>{tick=null}}
const {sense,gate,begin,attempt,advance,mount,N}=vm.runInNewContext(
  code+'\n;({sense,gate,begin,attempt,advance,mount,N})',sandbox)
assert.equal(N,128)
for(let i=0;i<1024;i++){
  const bit=j=>(i>>j)&1
  const cell={reader:[bit(0),bit(1)],raw:[bit(2),bit(3)],charged:!!bit(4)}
  const y=bit(5),z=bit(6),h=[bit(7),bit(8),bit(9)]
  const probe=cell.charged?cell.raw[0]:sense(cell.reader)
  const r=gate(y,z,cell,h)
  assert.equal(r.hit,y===probe&&z===probe)
  assert.equal(r.cell.charged,r.hit?!cell.charged:cell.charged)
  assert.equal(sense(r.cell.reader),r.hit?cell.raw[0]:sense(cell.reader))
  const back=gate(y,z,r.cell,h)
  assert.equal(JSON.stringify(back.cell),JSON.stringify(cell))
}
for(const weak of [false,true])for(const seed of [1,2,3,4,5]){
  const p=begin(seed,weak,1024)
  let audit=null
  while(p.n<12000&&attempt(p)){
    const {x,y,z,trade}=p.last
    assert.equal(new Set([x,y,z]).size,3)
    assert.equal(p.cash+p.spill,p.cap+3*(p.sales-p.buys)-p.n)
    assert.ok(p.cash<=p.cap)
    if(!audit&&Math.max(p.plus,N-p.plus)>=120&&p.cash>=0){
      audit=new Set(p.readers.keys())
      assert.equal(p.launched,p.n)
    }else if(audit&&trade.hit)audit.delete(x)
    assert.equal(p.remaining,audit?audit.size:null)
    if(p.n%41===0){
      assert.equal(p.plus,p.readers.reduce((s,r)=>s+sense(r),0))
      assert.equal(p.flags.reduce((s,f)=>s+f,0),p.remaining||0)
    }
  }
  if(p.cash<0)assert.equal(attempt(p),false)
}
class Element{
  constructor(){this.children=[];this.attrs={}}
  append(el){this.children.push(el)}
  setAttribute(k,v){this.attrs[k]=v}
}
const ui={}
for(const [,id] of html.matchAll(/\bid="([^"]+)"/g)){
  assert.ok(!ui[id],'Duplicate id '+id)
  ui[id]=new Element()
}
ui.cap.value='1024'
ui.fuel.value='good'
const state=mount({getElementById:id=>ui[id],createElement:()=>new Element()})
assert.equal(ui.cells.children.length,128)
assert.equal(state().n,1800)
assert.equal(state().launched,1433)
ui.many.onclick()
assert.equal(state().turnover,2698)
assert.equal(state().dip,null)
ui.fuel.value='weak'
ui.fuel.onchange()
assert.equal(state().n,4943)
assert.equal(state().dip,3345)
assert.ok(ui.play.disabled&&state().cash<0)
ui.reset.onclick()
assert.equal(state().cash,1024)
ui.one.onclick()
ui.hundred.onclick()
ui.play.onclick()
tick()
ui.play.onclick()
assert.equal(state().n,131)
assert.equal(tick,null)
ui.cap.value='256'
ui.cap.onchange()
assert.equal(state().cap,256)
ui.new.onclick()
assert.equal(state().seed,2)
assert.equal(state().n,0)
ui.again.onclick()
assert.equal(ui.token.textContent,'Spent')
ui.again.onclick()
assert.equal(ui.token.textContent,'Charged')
console.log('Paid exchange passed 1,024 gate checks, 10 population runs, turnover, cap and controls.')

