'use strict';
const get=id=>document.getElementById(id);
function attr(item,attributes){
  for(const [key,value] of Object.entries(attributes))item.setAttribute(key,String(value));
}
function drawGlobe(){
  const grid=get('globe');
  for(let a=10;a<90;a+=10){
    const meridian=document.createElementNS(grid.namespaceURI,'ellipse');
    attr(meridian,{rx:160*Math.cos(a*Math.PI/180),ry:160,'stroke-width':a%30?.65:1.35});
    grid.append(meridian);
  }
  for(let a=-80;a<=80;a+=10){
    const parallel=document.createElementNS(grid.namespaceURI,'path');
    const x=160*Math.cos(a*Math.PI/180),y=160*Math.sin(a*Math.PI/180);
    attr(parallel,{d:'M'+(-x)+' '+y+'H'+x,'stroke-width':a%30?.65:1.35});
    grid.append(parallel);
  }
}
function draw(deg){
  const angle=deg*Math.PI/180,x=160*Math.sin(angle),y=-160*Math.cos(angle);
  attr(get('slice'),{d:'M'+(-x)+' '+y+'H'+x});
  attr(get('height'),{d:'M'+x+' '+y+'H208'});
  attr(get('vector'),{d:'M0 0L'+x+' '+y});
  attr(get('state'),{cx:x,cy:y});
  attr(get('level'),{d:'M208 160V'+y});
  const percent=Number((50*(1+Math.cos(angle))).toFixed(2))+'%';
  get('theta').textContent=deg+'°';get('odds').textContent=percent;
  attr(get('angle'),{'aria-valuetext':deg+' degrees, probability '+percent});
}
drawGlobe();
get('angle').oninput=e=>draw(+e.target.value);
for(const btn of document.querySelectorAll('[data-deg]'))btn.onclick=()=>{
  get('angle').value=btn.dataset.deg;draw(+btn.dataset.deg);
};
draw(+get('angle').value);
