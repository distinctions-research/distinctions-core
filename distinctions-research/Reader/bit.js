'use strict'
// Real matrices in lexicographic order, with the first memory as the high bit.
const I=[[1,0],[0,1]], X=[[0,1],[1,0]], Z=[[1,0],[0,-1]]
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)))
const mul=(a,b)=>mat(a.length,(i,j)=>a[i].reduce((v,x,k)=>v+x*b[k][j],0))
const kron=(a,b)=>mat(4,(i,j)=>a[i>>1][j>>1]*b[i%2][j%2])
const combine=(a,b,p,q)=>mat(a.length,(i,j)=>p*a[i][j]+q*b[i][j])
const trace=a=>a.reduce((s,row,i)=>s+row[i],0)
const mean=(rho,a)=>trace(mul(rho,a))
const local=[I,X,Z]
const questions=local.map(g=>local.map(l=>kron(g,l)))
const W=kron(mul(Z,X),mul(Z,X))
const [id,lx,lz]=questions[0]
const prepare=(t,A=W)=>combine(id,A,.25,t/4)
const dephase=a=>combine(a,mul(lz,mul(a,lz)),.5,.5)
const calibration=prepare(1,lx)
function observe(t,erase){
  const channel=erase?dephase:a=>a
  const rho=channel(prepare(t))
  const reads=questions.map(row=>row.map(a=>mean(rho,a)))
  const w=mean(rho,W)
  return {rho,reads,w,prob:(1+w)/2,check:mean(channel(calibration),lx)}
}
function decimal(x,n){
  const magnitude=Math.abs(x).toFixed(n).replace(/0+$/,'').replace(/\.$/,'')
  return (x<0?'−':'')+magnitude
}
function mount(doc){
  const get=id=>doc.getElementById(id)
  const set=(id,text)=>{get(id).textContent=text}
  const slider=get('t'),sw=get('dephase')
  const presets=[['minus',-1],['middle',0],['plus',1]]
  function add(parent,tag,label){
    const item=doc.createElement(tag)
    item.textContent=label
    parent.append(item)
    return item
  }
  const matrix=get('matrix')
  const head=add(add(matrix,'thead',''),'tr','')
  const basis=['00','01','10','11']
  for(const label of ['',...basis]) add(head,'th',label).scope='col'
  function cells(parent,labels){
    return labels.map(label=>{
      const row=add(parent,'tr','')
      add(row,'th',label).scope='row'
      return labels.map(()=>add(row,'td',''))
    })
  }
  const grid=cells(add(matrix,'tbody',''),basis)
  const table=cells(get('outputs'),['I','X','Z'])
  function draw(){
    const t=Number(slider.value),erase=sw.checked
    const {rho,reads,w,prob,check}=observe(t,erase)
    set('value',(t>0?'+':t<0?'−':'')+Math.abs(t).toFixed(2))
    for(const [id,n] of presets)get(id).setAttribute('aria-pressed',String(t===n))
    const percent=Math.round(prob*100)
    set('pminus',(100-percent)+'%')
    set('pplus',percent+'%')
    get('bar').value=100-percent
    set('verdict',Math.abs(w)===1?'Certain to give '+(w<0?'−1':'+1'):
      w===0?'Either outcome is equally likely':w<0?'More likely to give −1':'More likely to give +1')
    set('result',erase?'Every input on this slider now gives the same state. W has mean zero.':
      'The mean of W is '+decimal(w,2)+'. '+(Math.abs(w)===1?
        'Choose the other endpoint to reverse the outcome.':'Try the two endpoints for perfectly distinct outcomes.'))
    set('formula',w===0?'ρ = I / 4':'ρ = (I '+(w<0?'−':'+')+' '+(Math.abs(w)===1?'':decimal(Math.abs(w),2))+'W) / 4')
    rho.forEach((row,i)=>row.forEach((v,j)=>{
      const cell=grid[i][j]
      cell.textContent=decimal(v,3)
      cell.className=v===0?'':v<0?'neg':i===j?'pos diag':'pos'
    }))
    reads.forEach((row,i)=>row.forEach((v,j)=>{table[i][j].textContent=decimal(v,2)}))
    get('means').className=erase?'erased':''
    set('zeros',reads.flat().slice(1).filter(x=>x===0).length+' of 8 zero')
    set('action',erase?'The map has changed':'Try the two ends')
    set('switch-note',erase?
      'Dephasing removes the hidden distinction. It preserves X and Z on the first memory and Z on the second. The highlighted X column now vanishes for every input, including states outside this family.':
      'At −1 and +1 the table is identical. The joint test gives opposite outcomes. Turn on dephasing to see what it costs to erase the distinction.')
    set('calibration','Separate check · On an input prepared to give +1 on X of the second memory, the output mean is '+(check===1?'+1':'0')+'.')
  }
  slider.oninput=draw
  sw.onchange=draw
  for(const [id,n] of presets)get(id).onclick=()=>{slider.value=String(n);draw()}
  draw()
  get('demo').hidden=false
}
if(typeof module!=='undefined')module.exports={I,X,Z,W,id,lx,lz,mul,kron,combine,trace,mean,questions,prepare,dephase,observe,mount}
if(typeof document!=='undefined')mount(document)
