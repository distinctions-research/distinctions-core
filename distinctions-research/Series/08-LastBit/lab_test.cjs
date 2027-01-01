// Optional offline verification of the HTML computations in Node.
const fs=require('fs'),vm=require('vm'),assert=require('assert').strict;
const html=fs.readFileSync(__dirname+'/Distinctions_Composition_Lab.html','utf8');
const elements={};
for (let [,id] of html.matchAll(/id="([^"]+)"/g)) elements[id]={value:1};
elements.family.value='Both';elements.p.value=10;elements.q.value=0;
const context={assert,document:{getElementById(id){assert(elements[id]);return elements[id]}}};
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0]+
`
assert.equal($('joint').textContent,'1,541')
$('mixed').onclick()
assert.equal($('joint').textContent,'1,540')
assert.equal($('saved').textContent,'2')
for(let i=0;i<256;i++){
 const v=k=>[0,1,2,3].map(j=>(i>>(j+k))&1);
 const r=run(v(0),v(4));
 for(let [a,k] of [[r.a,0],[r.b,4]]){
  const [s,t,u,w]=v(k);
  assert.equal(a.join(''),[s^t^u^w,s^t^u,s^u^w,s^t^w].join(''))
 }
}
for(let i=1;i<=201;i++){
 $('row').value=i;second();assert(rows.task[i-1].includes(i))
}
for(let family of ['One','Both']){
 $('family').value=family
 for(let p=0;p<=12;p++)for(let q=0;q<=12;q++){
  choose(p,q)
  let n=p+q,tot=family==='Both'?154*n+Number(n>0&&!Math.min(p,q)):146*n+Number(n>0&&q===0);
  assert.equal($('joint').textContent,fmt(tot))
 }
}
$('length').value=1000;second();assert.equal($('bits').textContent,'117,001')
`,context);
console.log("Lab passed for all 256 private bit patterns, 201 rows and 338 task mixtures.");
