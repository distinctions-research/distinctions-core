// Test the actual display callbacks against a squared half-angle calculation.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const read = file => fs.readFileSync(path.join(__dirname,'..',file),'utf8');
const html = read('index.html');
const element = () => ({
  children: [], append(n){ this.children.push(n); },
  setAttribute(name, value){ this[name] = value; }
});
const items = Object.fromEntries(Array.from(html.matchAll(/\bid="([^"]+)"/g),m=>[m[1],element()]));
const presets = Array.from(html.matchAll(/data-deg="(\d+)"/g),m=>({dataset:{deg:m[1]}}));
const range = html.match(/<input type="range".*?>/)[0];
const initial = range.match(/value="(\d+)"/)[1];
assert.ok(range.includes('min="0"') && range.includes('max="180"'));
items.angle.value = initial;
const document = {
  getElementById: id => items[id],
  createElementNS: element,
  querySelectorAll: selector => selector==='[data-deg]' ? presets : []
};
vm.runInNewContext(read('Reader/home.js'),{document});
function verify(deg){
  const x = +items.state.cx, y = +items.state.cy;
  assert.ok(Math.abs(Math.hypot(x,y)-160)<1e-9);
  assert.ok(Math.abs(Math.atan2(x,-y)*180/Math.PI-deg)<1e-9);
  const chance = Math.cos(deg*Math.PI/360)**2;
  assert.ok(Math.abs(parseFloat(items.odds.textContent)-chance*100)<0.00501);
  assert.ok(Math.abs((160-y)/320-chance)<1e-10);
  assert.equal(items.theta.textContent,deg+'°');
  assert.ok(items.angle['aria-valuetext'].includes(items.odds.textContent));
  assert.equal(items.level.d,'M208 160V'+y);
}
verify(+initial);
assert.equal(items.odds.textContent,'75%');
for(let d=0; d<=180; d++)items.angle.oninput({target:{value:String(d)}}), verify(d);
assert.deepEqual(presets.map(b=>+b.dataset.deg),[0,60,90,120,180]);
for(const b of presets){b.onclick(); assert.equal(items.angle.value,b.dataset.deg); verify(+b.dataset.deg);}
console.log('Sphere passed all 181 angles and 5 presets.');
