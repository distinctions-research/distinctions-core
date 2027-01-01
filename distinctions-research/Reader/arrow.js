'use strict'

// Rules receive only the bits already encountered, in reading order.
const rules = {
  pair: ['My pair differs', seen => seen.at(-2) ^ seen.at(-1)],
  no: ['Always no', () => 0],
  yes: ['Always yes', () => 1],
  edge: ['First bit is 1', seen => seen[0]],
  parity: ['Odd count of 1s', seen => seen.reduce((a,b) => a ^ b, 0)],
  both: ['Both bits 1', seen => seen.at(-2) & seen.at(-1)]
}
const phi = (1 + Math.sqrt(5)) / 2
const ceiling = k => (phi / 2) ** k

// φ − 1 = 1/φ. Store each score as an exponent of φ, with null for zero.
function exponent(y, own, opposite) {
  if (y === own) return y === opposite ? 0 : -1
  return y === opposite ? 1 : null
}
function inspect(bits, i, left, right) {
  const p = bits[i] ^ bits[i+1]
  const f = bits[i+2] ^ bits[i+3]
  const l = rules[left][1](bits.slice(0,i+2))
  const r = rules[right][1](bits.slice(i+2).reverse())
  const validL = l === p || l === f
  const validR = r === p || r === f
  return {p,f,l,r,validL,validR,pass: l === r && validL,
    left: exponent(l,p,f), right: exponent(r,f,p)}
}
function word(k,n) {
  return Array.from({length:k+3}, (_,i) => (n >> (k+2-i)) & 1)
}

// Exact coefficients [a,b] for a + bφ. Multiplication by φ sends
// [a,b] to [b,a+b]. Multiplication by φ − 1 inverts that operation.
function power(n) {
  if (n === null) return [0,0]
  let a=1, b=0
  for (let j=0; j<n; j++) [a,b]=[b,a+b]
  for (let j=0; j>n; j--) [a,b]=[b-a,a]
  return [a,b]
}

function census(k,left,right) {
  const total = 2 ** (k+3)
  let passed=0
  const sums = [[0,0],[0,0]]
  for (let n=0; n<total; n++) {
    const bits=word(k,n)
    let pass=true, l=0, r=0
    for (let i=0; i<k; i++) {
      const gap=inspect(bits,i,left,right)
      pass = pass && gap.pass
      l = l === null || gap.left === null ? null : l+gap.left
      r = r === null || gap.right === null ? null : r+gap.right
    }
    if (pass) passed++
    const [a,b]=power(l), [c,d]=power(r)
    sums[0][0]+=a
    sums[0][1]+=b
    sums[1][0]+=c
    sums[1][1]+=d
  }
  return {total,passed,sums,means:sums.map(([a,b]) => (a+b*phi)/total)}
}

function mount(doc) {
  const get=id=>doc.getElementById(id)
  const put=(id,value)=>{ get(id).textContent=String(value) }
  const add=(node,tag,text)=>{
    const e=doc.createElement(tag)
    e.textContent=text
    node.append(e)
    return e
  }
  const length=get('length'), gap=get('gap'), tape=get('tape'), trace=get('trace')
  const left=get('left'), right=get('right')
  const answer=n=>n ? 'yes' : 'no'
  const percent=x=>(100*x).toFixed(2)+'%'
  const value=x=>x === null ? '0' : ({'-1':'φ − 1',0:'1',1:'φ'})[x]
  const pair=(a,b)=>String(bits[a])+bits[b]
  let bits, k
  for (let i=1; i<=10; i++) add(length,'option',String(i)).value=String(i)
  for (const select of [left,right]) {
    for (const [id,[label]] of Object.entries(rules)) add(select,'option',label).value=id
  }
  function updateTape() {
    const i=Number(gap.value)-1
    put('place','Gap '+(i+1)+' of '+k)
    for (let j=0; j<k+3; j++) {
      const tile=tape.children[j], side=j<i+2 ? 'left' : 'right'
      const active=j>=i && j<i+4
      tile.textContent=String(bits[j])
      tile.className=side+(active ? ' active' : '')+(j===i+2 ? ' edge' : '')
      tile.setAttribute('aria-label','Flip bit '+(j+1)+', now '+bits[j]+', '+side+
        (active ? ' pair' : ' side'))
    }
    let wins=0
    const all=Array.from({length:k},(_,j)=>{
      const data=inspect(bits,j,left.value,right.value)
      if (data.pass) wins++
      const mark=trace.children[j]
      mark.textContent=(j+1)+(data.pass ? ' ✓' : ' ×')
      mark.className=data.pass ? 'pass' : ''
      mark.setAttribute('aria-current',String(j===i))
      mark.setAttribute('aria-label','Inspect gap '+(j+1)+', '+(data.pass ? 'pass' : 'fail'))
      return data
    })
    const d=all[i]
    const show=(pair,y,valid)=>pair+' · Says '+answer(y)+(valid ? ' · valid' : ' · invalid')
    put('leftPair',show(pair(i,i+1),d.l,d.validL))
    put('rightPair',show(pair(i+2,i+3),d.r,d.validR))
    const truth=d.p===d.f ? 'Only “'+answer(d.p)+'” fits.' : 'Either answer fits.'
    put('status',d.pass ? 'Pass · Both say '+answer(d.l) :
      d.l!==d.r ? 'Fail · The reports disagree' : 'Fail · They agree on the wrong answer')
    get('status').className=d.pass ? 'pass' : ''
    put('reason','Do the bits differ? Left, '+answer(d.p)+'. Right, '+answer(d.f)+'. '+truth)
    put('count',wins===k ? 'This tape passes' : wins+' of '+k+' passed')
    const product=side=>all.reduce((p,g)=>g[side]===null ? 0 : p*phi**g[side],1)
    put('pairScores','At gap '+(i+1)+' the left score is '+value(d.left)+
      ' and the right score is '+value(d.right)+'. Across this tape the products are '+
      product('left').toFixed(4)+' and '+product('right').toFixed(4)+'.')
  }
  function recount() {
    const c=census(k,left.value,right.value), limit=ceiling(k)
    put('population',c.passed.toLocaleString('en-US')+' of '+c.total.toLocaleString('en-US')+
      ' tapes pass '+(k===1 ? 'the test.' : 'all '+k+' tests.'))
    const bothNo=left.value==='no' && right.value==='no'
    put('swap',bothNo ? 'Each reports its own pair' : 'Both always say no')
    put('suggest',bothNo ? 'They always agree. Which tapes can still defeat them?' :
      'Can a fixed answer beat two accurate reports about different pairs?')
    put('observed',percent(c.passed/c.total))
    put('ceiling',percent(limit))
    get('successBar').value=c.passed/c.total
    get('limitBar').value=limit
    put('leftMean',c.means[0].toFixed(7))
    put('rightMean',c.means[1].toFixed(7))
    put('power',k)
    put('bound',limit.toFixed(7))
    updateTape()
  }
  function build() {
    k=Number(length.value)
    gap.max=String(k)
    gap.value=String(Math.min(k,Number(gap.value)))
    gap.disabled=k===1
    tape.replaceChildren()
    trace.replaceChildren()
    for (let j=0; j<k+3; j++) {
      const tile=add(tape,'button','')
      tile.onclick=()=>{bits[j]^=1; updateTape()}
    }
    for (let j=0; j<k; j++) {
      const mark=add(trace,'button','')
      mark.onclick=()=>{gap.value=String(j+1);updateTape()}
    }
    recount()
  }
  function reset() {
    bits=Array.from('0111010011010',Number)
    length.value='6'
    gap.value='1'
    left.value='pair'
    right.value='pair'
    build()
  }
  left.onchange=right.onchange=recount
  gap.oninput=updateTape
  length.onchange=build
  get('swap').onclick=()=>{
    const bothNo=left.value==='no' && right.value==='no'
    left.value=right.value=bothNo ? 'pair' : 'no'
    recount()
  }
  get('reset').onclick=reset
  reset()
  get('lab').hidden=false
}
if (typeof module !== 'undefined') module.exports={rules,inspect,power,census,ceiling,mount}
if (typeof document !== 'undefined') mount(document)
