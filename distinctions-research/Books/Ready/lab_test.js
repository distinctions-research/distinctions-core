const fs=require('fs'),vm=require('vm'),assert=require("assert");
const src=fs.readFileSync("Return_Lab.html","utf8");
const dom=Object.fromEntries([...src.matchAll(/<\w+\s[^>]*\bid="([^"]+)"[^>]*>/g)].map(a=>[a[1],{id:a[1],value:(a[0].match(/value="([^"]+)"/)||[])[1]}]));
const pages=['reuse','read','spend','hide','watch','auto'].map(tab=>({dataset:{tab},setAttribute(){}}));
const document={getElementById:id=>dom[id],querySelectorAll:s=>pages};
const ctx=vm.createContext({document,assert,dom});
vm.runInContext(src.split('<script>')[1].split('</script>')[0],ctx);
vm.runInContext(`
for(const tab of tabs){tab.onclick();assert(!dom[tab.dataset.tab].hidden)}
assert(train.length===513&&outside.length===301);
assert(train.every((x,j)=>!j||x>=train[j-1]-1e-5));
el('pure').onclick();assert.equal(el('clean').textContent,60);
el('max').onclick();assert.equal(el('clean').textContent,0);
el('one').onclick();assert.equal(el('kept').textContent,"17.818");
for(let i=1;i<=256;i++){
 el('horizon').value=i;report();
 assert(Math.abs(+el('can').textContent-1/Math.sqrt(i))<.000051);
 assert(Math.abs(+el('must').textContent-1/i)<.000051);
}
el('horizon').value=100;el('visit').value=50;report()
for(let b=1;b<=32;b++){
 el('budget').value=b;reserve();assert(+el('long').textContent>=b)
}
el('budget').value=12;reserve();
el('safe').onclick();assert.equal(el('avg').textContent,"0.00%")
el('reveal').onclick();assert.equal(el('avg').textContent,"43.88%");
el('slow').onclick();assert.equal(el('flag').textContent,"24.3762%");
el('fast').onclick();assert.equal(el('flag').textContent,"4.4915%");
el('slow').onclick();
el('zerox').onclick();assert.equal(el('contrast').textContent,"1.000000");
el('smallx').onclick();assert.equal(el('contrast').textContent,"0.986864");
el('strongx').onclick();assert.equal(el('contrast').textContent,"0.472912");
for(let [a,b] of runs)for(let i=0;i<241;i++)assert(a[i]+2*b[i]<=1+1e-10)
for(let v of Object.values(dom))if(v.innerHTML)assert(!/undefined|NaN/.test(v.innerHTML));
`,ctx);
console.log('All six panels, 513 ranks, 256 visit horizons and 32 reserves passed.')
