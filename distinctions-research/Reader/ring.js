'use strict'
// Most significant bit first. A site is [a,x,b,y].
const swap=w=>((w&1)<<1)|(w>>1)
const mismatch=([a,,b])=>a^b
const launch=n=>Array.from({length:n},(_,i)=>[i===0?2:0,0,0,0])
const depthLimit=n=>n%2===0 ? 4*n : 8*n
const meet=([a,x,b,y])=>[y,x^swap(y^a),x,x^swap(y^b)]
function step(state){
  const out=state.map(meet)
  return out.map(([a,x],i)=>{
    const [,,b,y]=out[(i+1)%out.length]
    return [a,x,b,y]
  })
}
const same=(a,b)=>a.every((v,j)=>v===b[j])
const bits=x=>x.toString(2).padStart(2,'0')
function cycle(n){
  const all=[launch(n)]
  for(let i=0;i<depthLimit(n);i++) all.push(step(all[i]))
  return all
}
function mount(doc){
  const get=id=>doc.getElementById(id)
  const say=(id,text)=>{get(id).textContent=text}
  function add(el,tag,value){
    const child=doc.createElement(tag)
    child.textContent=String(value)
    el.append(child)
    return child
  }
  const size=get('size'),depth=get('depth'),jumps=get('jumps')
  let n,d,all,milestones
  function draw(value){
    const t=Math.min(d,Math.max(0,value))
    depth.value=String(t)
    const state=all[t],initial=all[0],site=state.findIndex(mismatch)
    const home=state.every((s,i)=>same(s,initial[i]))
    get('prev').disabled=t===0
    get('next').disabled=t===d
    say('place','Depth '+t+' / '+d)
    milestones.forEach(([label,v],i)=>jumps.children[i].setAttribute('aria-pressed',String(t===v)))
    const table=get('tape')
    table.replaceChildren()
    for(const [label,field] of [['Site',null],['a',s=>s[0]],['e',mismatch]]){
      const row=add(table,'tr','')
      add(row,'th',label).scope='row'
      state.forEach((s,i)=>{
        if(!field){add(row,'th',i).scope='col';return}
        const w=field(s)
        const cell=add(row,'td',w ? bits(w) : '·')
        cell.className=w?'lit':''
        cell.setAttribute('aria-label',bits(w))
      })
    }
    const current=get('current')
    current.replaceChildren()
    add(current,'th',t)
    state[0].forEach((v,i)=>{
      const td=add(current,'td',bits(v))
      if(v!==initial[0][i]){
        td.className='changed'
        td.setAttribute('aria-label',bits(v)+', changed')
      }
    })
    const title=t===0?'A single changed bit':home?'The whole ring returns':
      site<0?'Agreement at every site':site===0?'Back at site zero':'The mismatch travels'
    say('status',title)
    say('report',site<0?'The first words match in every column. The mismatch will reappear on the next step.':
      'Site '+site+' has the only mismatch, '+bits(mismatch(state[site]))+'. '+
      (site===0&&mismatch(state[site])===2?'It matches the launch mismatch.':
      mismatch(state[site])===1?'Its two bits have traded places.':'Its bits are in their original order.'))
    say('whole',t===0?'All the other words start at 00. Step forward to see agreement.':
      home?'All four words at every site match the launch for the first time since depth zero. The first words still disagree at site zero.':
      'The pair at site zero still differs from launch. '+(d-t)+' more '+(d-t===1?'step':'steps')+' until the first full return.')
  }
  function start(){
    n=Number(size.value)
    d=depthLimit(n)
    depth.max=String(d)
    all=cycle(n)
    say('period',(n%2?'Odd · 8N':'Even · 4N')+' = '+d+' steps to return')
    milestones=[['Launch',0],['Agreement',1],['2N',2*n],['4N',4*n]]
    if(n%2)milestones.push(['8N',8*n])
    jumps.replaceChildren()
    for(const [label,v] of milestones){
      const b=add(jumps,'button',label+(v===d?' · return':''))
      b.onclick=()=>draw(v)
    }
    draw(0)
  }
  for(let i=2;i<=12;i++) add(size,'option',i).value=String(i)
  size.value='5'
  size.onchange=start
  get('parity').onclick=()=>{size.value=String(n===12?11:n+1);start()}
  get('prev').onclick=()=>draw(Number(depth.value)-1)
  get('next').onclick=()=>draw(Number(depth.value)+1)
  depth.oninput=()=>draw(Number(depth.value))
  start()
  get('experiment').hidden=false
}
if(typeof module!=='undefined')module.exports={swap,mismatch,launch,meet,step,cycle,same,depthLimit,mount}
if(typeof document!=='undefined')mount(document)
