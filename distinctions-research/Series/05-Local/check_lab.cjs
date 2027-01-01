// Optional, dependency-free logic checks with a minimal DOM stand-in.
const assert=require('node:assert/strict'),vm=require('node:vm'),fs=require('node:fs');
const html=fs.readFileSync(__dirname+'/Distinctions_Lab.html','utf8');
const element=()=>({options:[], value:'', innerHTML:'', innerText:'',
   setAttribute(i,x){this[i]=String(x)},getAttribute(i){return this[i]},
   click(){this.onclick()},replaceChildren(){this.options=[];this.value=''},add(x){this.options.push(x)}});
const ids={},buttons=[element(),element(),element()],articles=[element(),element(),element()];
for(const a of html.matchAll(/id="([a-zA-Z]+)"([^>]*)>/g)){
  assert(!ids[a[1]]); const x=ids[a[1]]=element();
  for(const attr of a[2].matchAll(/([\w-]+)="(.*?)"/g))x[attr[1]]=attr[2];
}
const ctx={document:{getElementById:s=>{assert(ids[s],s);return ids[s]},
 querySelectorAll:q=>q==='article'?articles:buttons},Option:class{constructor(n,v){this.value=v}}, assert,console};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
vm.runInContext(`
for(let i=0;i<3;i++){tabs[i].click();pages.forEach((p,j)=>assert.equal(p.hidden,j!==i))}
for(let n=1;n<=100;n++){
 $('size').oninput({target:{value:n}});
 assert(profile());assert.equal(rows[0].length,5*n+2);assert.equal(rows[1].length,5*n+2);
 $('third').click();assert.equal(profile(),false);$('third').click();
 for(const i of [1,n+1]){$('bits').value=i;chance();assert.equal($('chance').innerHTML.includes('every time'),i===n+1)}
}
for(let n=1;n<=12;n++){
 make(n);
 const a=$('x').options;
 for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
    $('x').value=a[i].value;$('y').value=a[j].value;assert(profile());
 }
}
for(let i=0;i<=50;i++)for(let j=0;j<=50;j++){
 const [a,b]=pair(i/100,j/100);
 assert(a>=-1e-12&&a<=b+1e-12&&b<=1.0000001);
 if(i===0||j===0||j===50||i===50){$('rho').value=i;$('delta').value=j;graph();assert(!/NaN|Infinity/.test($('plot').innerHTML))}
}
for(let i=0;i<4;i++){
 $('left').setAttribute('aria-pressed',!!(i&1));$('down').setAttribute('aria-pressed',!!(i&2));board();
 assert.equal($('answer').innerHTML.includes('No lift'),i===3)
}
console.log('Lab logic passed. Tested 100 sizes, all pair selections through s=12, 2,601 rate points and four rival sets.');
`,ctx);
