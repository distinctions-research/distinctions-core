// Test the offline laboratory using Node and a small local DOM model.
const assert=require('node:assert/strict'),vm=require('node:vm'),fs=require('node:fs');
const html=fs.readFileSync(__dirname+'/Distinctions_Threshold_Lab.html','utf8');
const element=()=>({value:'',innerHTML:'',innerText:'',
 setAttribute(i,x){this[i]=String(x)},getAttribute(i){return this[i]},
 click(){this.onclick()},querySelectorAll(){return Array.from({length:25},element)}});
const ids={},buttons=[element(),element(),element()],articles=[element(),element(),element()];
for(const a of html.matchAll(/id="([a-zA-Z0-9]+)"([^>]*)>/g)){
 assert(!ids[a[1]]);const x=ids[a[1]]=element();
 for(const attr of a[2].matchAll(/([\w-]+)="(.*?)"/g))x[attr[1]]=attr[2];
}
const ctx={document:{getElementById:s=>{assert(ids[s],s);return ids[s]},
 querySelectorAll:q=>q==='article'?articles:buttons},assert,console};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
vm.runInContext(`
for(let i=0;i<3;i++){tabs[i].click();pages.forEach((p,j)=>assert.equal(p.hidden,j!==i))}
for(let b=1;b<=5;b++) {
 let old=0;
 for(let j=0;j<=100;j++){
   const f=price(b,j/100);assert(f>=old && f<=1);old=f;
   for(let d=0;d<=50;d++){let v=RD(f,d/100);assert(v>=0&&v<=f)}
 }
 assert(Math.abs(price(b,1/Math.sqrt(2**b-1))-1)<1e-12);
 for(let d of [0,10,50]){
  $('budget').value=b;$('loss').value=d;curves();assert(!/NaN|Infinity/.test($('plot').innerHTML))
 }
}
assert.equal(groups.length,25);
for(let i=0;i<5;i++)assert.equal(groups.filter(z=>z===i).length,4);
for(let i=0;i<32;i++){
 let S=new Set(groups.map((z,j)=>z>=0&&z<5&&i>>z&1?j:-1).filter(j=>j>=0));
 let P=count(S);assert.equal(P.every(([a,[x,y]])=>x===y),i!==31);
 for(let k=0;k<=1;k++)assert.equal(P.reduce((s,t)=>s+t[1][k],0),16);
}
$('five').click();assert($('result').innerHTML.includes('separate'));$('reset').click();$('four').click();assert($('result').innerHTML.includes('agree'));
for(let i=0;i<4;i++){$('remove0').setAttribute('aria-pressed',!!(i&1));$('remove7').setAttribute('aria-pressed',!!(i&2));cube();
 assert.equal($('needed').innerText,[12,9,9,6][i]);assert.equal($('total').innerText,[255,127,127,63][i])}
console.log('Checked 25,755 rate settings, every line subset and four deletion patterns.');
`,ctx);
