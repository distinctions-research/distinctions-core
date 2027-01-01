const fs=require('fs'),vm=require('vm'),assert=require("assert");
const src=fs.readFileSync("Internal_Standard_Lab.html","utf8");
const dom=Object.fromEntries([...src.matchAll(/<\w+\s[^>]*\bid="([^"]+)"[^>]*>/g)].map(a=>[a[1],{id:a[1],value:(a[0].match(/value="([^"]+)"/)||[])[1]}]));
const pages=['meter','ellipse','stock','advance'].map(tab=>({dataset:{tab},setAttribute(){}}));
const document={getElementById:id=>dom[id],querySelectorAll:s=>pages};
const ctx=vm.createContext({document,assert,dom});
vm.runInContext(src.split('<script>')[1].split('</script>')[0],ctx);
vm.runInContext(`
for(const tab of tabs){tab.onclick();assert(!dom[tab.dataset.tab].hidden)}
data.forEach((arr,i)=>arr.forEach(([c,d])=>{assert(Math.abs(c-(i-4)/10)<d+1e-10);assert(Math.abs(c)+d<1+1e-10)}));
el('launch').onclick();assert.equal(el('blank').textContent,'100.00%');el('outward').onclick();
el('circle').onclick();assert.equal(el('peak').textContent,'0.0000');el('oval').onclick();assert(+el('peak').textContent>.4);
for(let k=1;k<=8;k++){el('uses').value=k; el('move').value=k;stock(); assert.equal(el('overlap').textContent,el('worst').textContent)}
el('prob').value=0;advance();assert.equal(el('bound').textContent,'1.00000');el('prob').value=50;advance();assert(+el('bound').textContent<.2)
for(let v of Object.values(dom))if(v.innerHTML)assert(!/undefined|NaN/.test(v.innerHTML));
`,ctx);
console.log("Four panels, 5760 energy intervals, circle, ellipse, return and order checks passed.");
