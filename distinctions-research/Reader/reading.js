'use strict';
const el=id=>document.getElementById(id);
const menu=el('menu'), shelf=el('shelf'), copy=el('copy'), toc=el('toc');
const small=()=>window.matchMedia('(max-width:850px)').matches;
const monograph='Books/What_a_World_Must_Remember.md', journey='Books/How_the_Question_Changed.md';
const start='Guide/README.md', loading=new Map();
let current='', observer, size=20;
function node(tag,parent,label,css){
  const n=document.createElement(tag);
  if(label!==undefined)n.textContent=label;
  if(css)n.className=css;
  parent.append(n);return n;
}
function go(k){location.hash=encodeURI(k)}
function load(group){
  if(!loading.has(group))loading.set(group,new Promise((ok,fail)=>{
    const src=node('script',document.head);
    src.onload=ok;src.onerror=fail;src.src='Reader/data/'+group+'.js';
  }));
  return loading.get(group);
}
const guides=Object.keys(catalogue).filter(k=>k.endsWith('.md'));
const topBooks=[monograph,journey,start,'maps/IMPACT.md','maps/PROBLEMS.md','maps/lean/README.md'];
for(const k of [...topBooks,...guides.filter(k=>!topBooks.includes(k))]){
  const title=catalogue[k][1];
  node('option',shelf,title).value=k;
}
const sourceOpt=node('option',shelf,'Lean source');sourceOpt.disabled=true;sourceOpt.value='';
shelf.onchange=()=>go(shelf.value);
for(const [id,delta] of [['less',-2],['more',2]])el(id).onclick=()=>{
  size=Math.min(30,Math.max(16,size+delta));
  document.documentElement.style.setProperty('--size',size/16+'rem');
  el('more').disabled=size===30;el('less').disabled=size===16;
};
document.querySelector('.skip').onclick=e=>{e.preventDefault();el('reading').focus()};
function link(name,id,cls=''){
  const a=node('a',toc,name,cls);
  a.href='#'+current+'!'+id;
  a.onclick=()=>{if(small())menu.open=false};
  return a;
}
function source(text){
  copy.className='lean';
  node('h1',copy,catalogue[current][1]);
  node('div',copy,current,'hint');
  const listing=node('pre',copy);
  text.split('\n').forEach((line,i)=>{
    const span=node('span',listing,'','line'), id='L'+(i+1);
    span.id=id;
    node('a',span,String(i+1)).href='#'+current+'!'+id;
    const m=line.match(/^(.*?\b(?:theorem|lemma|structure|def|class|inductive|abbrev))\s+([^\s(:{]+)/);
    if(m){
      link(m[2],id);
      node('b',span,m[0]);
      span.append(line.slice(m[0].length));
    } else span.append(line||' ');
  });
  if(!toc.children.length) link('Start of file','L1');
}
function prose(text,book){
  copy.className='';
  copy.innerHTML=text;
  const sections=Array.from(copy.querySelectorAll(book?'h1':'h2,h3'));
  const navs=new Map();
  sections.forEach((s,i)=>{
    if(book){
      const part=(current===journey?'Episode ':'Chapter ')+i;
      const b=document.createElement('div'); b.textContent=i?part:'Prologue'; b.className='part flag';
      s.before(b);
    }
    navs.set(s,link((book&&i?i+' · ':'')+s.textContent,s.id,s.tagName==='H3'?'sub':''));
  });
  if('IntersectionObserver' in window){
    observer=new IntersectionObserver(changes=>{
      for(const e of changes)if(e.isIntersecting&&navs.has(e.target)){
        toc.querySelectorAll('[aria-current]').forEach(a=>a.removeAttribute('aria-current'));
        navs.get(e.target).setAttribute('aria-current','location');
      }
    },{rootMargin:'0px 0px -45% 0px'});
    sections.forEach(s=>observer.observe(s));
  }
  for(const box of copy.querySelectorAll('math[display=block]'))box.tabIndex=0;
}
let change=0;
async function display(){
  const n=++change;
  let [k,id]=decodeURI(location.hash.slice(1)).split('!');
  if(!k)k=start;
  if(!Object.prototype.hasOwnProperty.call(catalogue,k))throw Error('Unrecognized page');
  const [group,title]=catalogue[k];
  if(k!==current){
    await load(group);
    if(n!==change)return;
    if(observer)observer.disconnect();
    current=k;
    const code=k.endsWith('.lean'),book=k===journey||k===monograph;
    document.title=title+' · Distinctions';
    shelf.value=code?'':k;
    el('raw').href=k;el('raw').hidden=false;
    el('pdf').hidden=!book;
    if(book)el('pdf').href=k.replace(/\.md$/,'.pdf');
    el('title').textContent=code?'Declarations':book?'Contents':'On this page';
    menu.open=!small();
    toc.replaceChildren();copy.replaceChildren();
    if(code)source(edition[k]);else prose(edition[k],book);
    menu.hidden=!toc.childElementCount;
    menu.scrollTop=0;
  }
  copy.querySelectorAll('.mark').forEach(a=>a.classList.remove('mark'));
  const target=id&&Array.from(copy.querySelectorAll('[id]')).find(a=>a.id===id);
  if(target&&copy.contains(target)){
    if(k.endsWith('.lean'))target.classList.add('mark');
    target.scrollIntoView({block:k.endsWith('.lean')?'center':'start'});
    target.tabIndex=-1;target.focus({preventScroll:true});
  } else window.scrollTo(0,0);
}
function route(){
  display().catch(()=>{
    current='';copy.replaceChildren();toc.replaceChildren();
    node('h1',copy,'Page unavailable');
    node('p',copy,'Keep the Reader folder beside Read.html. You can also open the two books directly from the home page.');
  });
}
window.addEventListener('hashchange',route);
route();
