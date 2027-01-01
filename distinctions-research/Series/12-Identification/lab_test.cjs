// Offline logic checks. Minimal DOM harness, no layout engine.
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync(__dirname+'/Identification_Lab.html','utf8');
const fields={};const lookup=id=>fields[id]??=( {value:1,style:{},textContent:'',getBoundingClientRect(){return {width:710}},insertAdjacentHTML(){},setAttribute(){}} );
Object.entries({m:100,k:8,r:2}).forEach(([k,v])=>lookup(k).value=v);
const ctx={window:{},document:{getElementById:lookup,querySelectorAll:()=>[]}};
vm.createContext(ctx);vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
assert.equal(fields.panel.textContent,'≥ 3,921,225');assert.equal(fields.adapt.textContent,'≤ 792');
assert(fields.detail.textContent.includes('0.500'));
for(let k=2;k<=16;k++)for(let r=1;r<=k;r++){
 fields.k.value=k;fields.r.value=r;ctx.update();
 let [a,b]=ctx.exponent(k,r);assert(a>=b);assert.equal(a==b,k==r);
 assert.equal(fields.plot.innerHTML.split('<circle').length-1,k)
}
let n=0;for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)for(let d=0;d<=8;d++){
 const w=[a,b,c,d];ctx.setW(w);
 const s=a+b+c+d;if(!s)continue
 if(Math.min(...w)==0||2*Math.max(...w)>=s)assert.equal(fields.pc.textContent,fields.oc.textContent)
 assert(Math.abs(+fields.pc.textContent-fields.oc.textContent)<=0.501)
 n++
}
console.log('All 135 round settings and '+n+' four-name mixtures passed the offline logic tests.')
