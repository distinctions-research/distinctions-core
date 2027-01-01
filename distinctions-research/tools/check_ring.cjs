'use strict'
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const {swap,mismatch,launch,meet,step,cycle,same,depthLimit,mount}=require('../Reader/ring.js')
const reverse=[0,2,1,3]
for(let i=0;i<256;i++){
  const input=[6,4,2,0].map(s=>(i>>s)&3)
  const [c,p,d,q]=meet(input)
  assert.deepEqual([c^reverse[d^p],d,c^reverse[d^q],c],input)
}
let visits=0
for(let n=2;n<=12;n++){
  const end=n*(n%2?8:4)
  const all=cycle(n)
  assert.equal(end,depthLimit(n))
  assert.equal(all.length,end+1)
  for(let t=0;t<=end;t++){
    const s=all[t]
    visits++
    assert.equal(same(s[0],launch(n)[0]),t===0||t===end)
    for(let i=0;i<n;i++){
      const e=mismatch(s[i])
      const hit=t%2===0&&(i+t/2)%n===0
      assert.equal(e,hit?(t%4===0?2:1):0)
      if(t>=2)assert.equal(e,swap(mismatch(all[t-2][(i+1)%n])))
    }
  }
  assert.deepEqual(all[end],all[0])
  assert.equal(all[2*n][0][0],0)
  if(n%2)assert.equal(all[4*n][0][0],1)
  // The rule is linear over binary words. Check every coordinate impulse.
  for(let i=0;i<8*n;i++){
    const init=launch(n).map(a=>a.map(()=>0))
    init[Math.floor(i/8)][(i>>1)%4]=1<<(i%2)
    let current=init
    for(let t=0;t<end;t++)current=step(current)
    assert.deepEqual(current,init)
  }
}
class Element{
  constructor(){this.children=[]}
  append(e){this.children.push(e)}
  replaceChildren(){this.children=[]}
  setAttribute(k,v){this[k]=v}
}
const els={}
const html=fs.readFileSync(path.join(__dirname,'../Reader/ring.html'),'utf8')
for(const [,id] of html.matchAll(/\bid="([^"]+)"/g))els[id]=new Element()
mount({getElementById:id=>els[id],createElement:()=>new Element()})
els.next.onclick()
assert.equal(els.status.textContent,'Agreement at every site')
els.parity.onclick()
assert.equal(els.size.value,'6')
els.jumps.children.at(-1).onclick()
assert.equal(els.status.textContent,'The whole ring returns')
els.prev.onclick()
assert.equal(els.depth.value,'23')
console.log('Ring passed all 256 local inputs, '+visits+' depth checks and all coordinate impulses for sizes 2 through 12.')
