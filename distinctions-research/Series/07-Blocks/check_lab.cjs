// Verify the interactive mathematics and event wiring without a browser.
const assert=require("node:assert/strict"),vm=require('node:vm'),fs=require('node:fs');
const html=fs.readFileSync(__dirname+'/Distinctions_Blocks_Lab.html','utf8');
const ids={};
for(const a of html.matchAll(/id="([a-zA-Z0-9]+)"([^>]*)>/g)){
 assert(!ids[a[1]]);
 const item=ids[a[1]]={querySelectorAll:s=>Array.from({length:4},()=>({focus(){}}))};
 for(const attr of a[2].matchAll(/([a-z]+)="(.*?)"/g))item[attr[1]]=attr[2];
}
const ctx={document:{getElementById:s=>{assert(ids[s],s);return ids[s]}},assert,console};
vm.createContext(ctx);
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
vm.runInContext(`
for(let a=0;a<16;a++)for(let b=0;b<16;b++){
 x=a;y=b;draw();assert($("valid").textContent.startsWith("Both"));
 assert.equal(J(J(a)),a^J(a));assert.equal(J(a),[15,7,13,11].reduce((y,v,i)=>y|((Array.from((v&a).toString(2)).filter(z=>z==="1").length%2)<<i),0));
 flip("x",1);assert.equal(x,a^2);flip("y",0);assert.equal(y,b^1);
}
for(let i=0;i<=200;i++){
 let d=i/100;$("delta").value=i;plot();
 assert(!/NaN|undefined/.test($("curve").innerHTML));
 assert(rate(d,1)+1e-12>=rate(d,2)&&rate(d,2)+1e-12>=lower(d));
}
for(let i=1;i<=24;i++){$("n").value=i;batch();assert($("exact").textContent.includes((2*i+i%2)+" bits pooled"))}
for(let i=2;i<=9;i++)for(let j=1;j<=7;j++){
 $("budget").value=i;$("degree").value=j;views();
 assert($("exponent").textContent.includes((16**j+1).toLocaleString("en-US")));
}
for(let k=2;k<=20;k++)for(let j=-16;j<=16;j++){
 $("k").value=k;$("mult").value=j/4;let v=rare();assert(v>0&&v<=2**(-k)+1e-12)
}
console.log("256 input pairs, 201 distortion settings, 24 batch sizes, 56 observation settings, 627 rare-event configurations passed.");
`,ctx);
