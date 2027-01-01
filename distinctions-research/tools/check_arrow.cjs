// Exercise all 360 choices of length and reader rules, including the UI.
'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const {rules,inspect,power,census,ceiling,mount}=require('../Reader/arrow.js')
const html=fs.readFileSync(path.join(__dirname,'../Reader/arrow.html'),'utf8')
const names=Object.keys(rules)
assert.equal(names.length,6)
assert.deepEqual(power(null),[0,0])
assert.deepEqual(power(-1),[-1,1])
assert.deepEqual(power(2),[1,1])
for (let n=0;n<16;n++) {
  const bits=n.toString(2).padStart(4,'0').split('').map(Number)
  const p=bits[0]^bits[1], f=bits[2]^bits[3]
  for (const left of names) for (const right of names) {
    const d=inspect(bits,0,left,right)
    const validate=y=>p===y || f===y
    assert.equal(d.validL,validate(d.l))
    assert.equal(d.validR,validate(d.r))
    assert.equal(d.pass,d.l===d.r && validate(d.l))
    assert.equal(d.left,[0,-1,1,null][2*(p^d.l)+(f^d.l)])
    assert.equal(d.right,[0,-1,1,null][2*(f^d.r)+(p^d.r)])
    if (d.pass) assert.equal(d.left+d.right,0)
  }
}

// Exact sums in the basis 1,φ. Since there are 2^(k+3) words, each side
// must sum to 8φ^k. The recurrence below computes those integers directly.
let a=8,b=0
for (let k=1;k<=10;k++) {
  const total=2**(k+3)
  ;[a,b]=[b,a+b]
  // The sequence of adjacent changes has two preimages, one per first bit.
  // Always saying no succeeds iff changes two places apart never both equal one.
  let no=0
  for (let mask=0;mask<total/2;mask++) if (!(mask & (mask>>2))) no+=2
  for (const left of names) for (const right of names) {
    const c=census(k,left,right)
    assert.equal(c.total,total)
    assert.deepEqual(c.sums,[[a,b],[a,b]])
    assert.ok(c.passed<=total*ceiling(k))
    for (const m of c.means) assert.ok(Math.abs(m-ceiling(k))<1e-12)
    if (left==='pair' && right==='pair') assert.equal(c.passed,8)
    if (left==='no' && right==='no') assert.equal(c.passed,no)
    if (left==='no' && right==='yes') assert.equal(c.passed,0)
    const tape=Array.from({length:k+3},(_,j)=>j%3===0 ? 1 : 0)
    for (let i=0;i<k;i++) {
      const d=inspect(tape,i,left,right)
      for (let j=0;j<tape.length;j++) {
        const other=tape.slice()
        other[j]^=1
        const e=inspect(other,i,left,right)
        if (j<i+2) assert.equal(e.r,d.r)
        else assert.equal(e.l,d.l)
      }
    }
  }
}

class Element {
  constructor(){this.children=[]}
  setAttribute(key,value){this[key]=value}
  append(child){this.children.push(child)}
  replaceChildren(){this.children=[]}
}
const els={}
for (const [,id] of html.matchAll(/\bid="([^"]+)"/g)){
  assert.ok(!els[id])
  els[id]=new Element()
}
mount({getElementById:id=>els[id],createElement:()=>new Element()})
assert.equal(els.lab.hidden,false)
assert.equal(els.length.children.length,10)
assert.equal(els.left.children.length,names.length)
assert.equal(els.status.textContent,'Fail · The reports disagree')
els.tape.children[3].onclick()
assert.equal(els.status.textContent,'Pass · Both say yes')
els.swap.onclick()
assert.equal(els.population.textContent,'128 of 512 tapes pass all 6 tests.')
assert.match(els.status.textContent,/wrong answer/)
els.length.value='10'
els.length.onchange()
els.trace.children[9].onclick()
assert.equal(els.place.textContent,'Gap 10 of 10')
assert.equal(els.tape.children.length,13)
assert.equal(els.tape.children.filter(t=>t.className.includes('active')).length,4)
assert.equal(els.leftMean.textContent,els.bound.textContent)
els.length.value='1'
els.length.onchange()
assert.equal(els.gap.disabled,true)
assert.equal(els.place.textContent,'Gap 1 of 1')
assert.equal(els.population.textContent,'12 of 16 tapes pass the test.')
els.reset.onclick()
assert.equal(els.trace.children.length,6)
assert.equal(els.gap.disabled,false)
assert.equal(els.population.textContent,'8 of 512 tapes pass all 6 tests.')
els.right.value='yes'
els.right.onchange()
assert.equal(els.leftMean.textContent,els.rightMean.textContent)
console.log('Opposite readers passed 360 exhaustive censuses, exact score identities and interactive controls.')
