const fs = require('fs'), assert=require('assert'), vm=require('vm');
const page=fs.readFileSync(require('path').join(__dirname,'Distinctions_Atlas.html'),'utf8'), code=page.split('<script>')[1].split('</script>')[0];
const ids={},make=()=>({
 innerHTML:'',value:'0',innerText:'',classList:{toggle(){}},style:{setProperty(){}},
 setAttribute(key,val){this[key]=val},focus(){},children:Array.from({length:260},()=>({focus(){}})),
 append(el){ids[el.id]=el},add(){},insertAdjacentHTML(_,s){this.innerHTML+=s},getBoundingClientRect(){return {top:0,left:0,right:100,bottom:60}}
});
for(let i of page.matchAll(/\bid="([a-zA-Z0-9]+)"/g)){ids[i[1]]=make()}
ids.rows.value='6';ids.resource.value='10';
const con={document:{getElementById:i=>{assert(ids[i],i);return ids[i]},createElement:make},ResizeObserver:class {observe(){}},Option:class{},requestAnimationFrame:f=>f(),innerWidth:1020,window:{scrollY:0},addEventListener(){},assert,console};
vm.createContext(con);
vm.runInContext(code,con);
vm.runInContext(`
for(let j=0;j<5;++j)show(j);
show(0);for(let i=0;i<16;i++){selectTopic(i);assert($('detail').innerHTML.length>200);}
for(let i=0;i<8;i++){allocate(i);const [a,b,d]=score(i);assert(d[0]<=d[1] && d[1]<=2*d[0]);}
$('best').onclick();assert(owner===1);
for(let j=0;j<7;j++)for(let k=0;k<7;k++){if(j===k)continue; $('row1').value=j;$('row2').value=k;paintPair();$('sort').onclick();assert($('profiles').innerHTML.match(/>32</g).length===6);}
for(let r0=4;r0<=8;r0++){
 $('rows').value=r0;reset(0);for(let c=0;c<24;c++){reset(c%4);toggleBit(c%target.length);let read=t=>Array.from($(t).innerHTML.matchAll(/>([01])<\\/span>/g),m=>Number(m[1]));assert(read('actualA').every(x=>!x));assert(read('actualB').join('')===target.join(''))}
 console.log('r',r0,$('editStats').innerHTML.replace(/<[^>]+>/g,' '),$('editBound').innerHTML)
}
for(let i=0;i<=100;i++){$('resource').value=i/2;curve();assert(!$('plot').innerHTML.includes('NaN'));}
console.log('All interactive arithmetic and navigation tests passed.');
`,con);
