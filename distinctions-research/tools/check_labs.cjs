// Exercise the shipped controls with no network or external dependencies.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const dir = path.resolve(__dirname, "../Labs");
const files = fs.readdirSync(dir).filter(x => x.endsWith(".html"));
const lab = file => fs.readFileSync(path.join(dir, file), "utf8");

for (const file of files) {
  const page = lab(file);
  if (file !== "index.html") {
    assert(lab("index.html").includes('href="' + file + '"'));
    assert(page.includes('href="index.html"'));
  }
  for (const [, url] of page.matchAll(/(?:src|href)="([^"]+)"/g)) {
    const [target, anchor] = url.split("#");
    assert(!target || files.includes(target), file + " links to " + url);
    if (anchor) assert(lab(target || file).includes('id="' + anchor + '"'), file + " missing " + url);
  }
  const scripts = Array.from(page.matchAll(/<script>([\s\S]*?)<\/script>/g));
  assert.equal(scripts.length, 1);
  new vm.Script(scripts[0][1], {filename: file});
}

function element() {
  return {setAttribute() {}, addEventListener() {}, classList:{toggle() {}},
          clientWidth: 340, rows: [], children: [], firstElementChild:{style:{}}};
}
function load(file) {
  const html = lab(file), ids = new Map();
  for (const [, id, rest] of html.matchAll(/\bid="([^"]+)"([^>]*)>/g)) {
    const node = element();
    for (const [, name, value] of rest.matchAll(/(min|max|value)="(\d+)"/g)) node[name] = +value;
    ids.set(id, node);
  }
  const get = id => { assert(ids.has(id), id); return ids.get(id); };
  if (ids.has("bits")) get("bits").children = Array.from({length:3}, element);
  const bars = [element(), element()];
  const context = vm.createContext({
    document:{getElementById:get, querySelectorAll:s => s === ".track" ? bars : []},
    window:{addEventListener() {}}, clearInterval() {}, crypto:{getRandomValues:a=>a}
  });
  const evaluate = source => vm.runInContext(source, context);
  evaluate(html.match(/<script>([\s\S]*?)<\/script>/)[1]);
  return {get, evaluate};
}

const dashboard = load("index.html");
for (let d=2; d<=dashboard.get("axes").max; ++d) {
  dashboard.get("axes").value = d;
  dashboard.evaluate("update()");
  const count = (d+1)**2;
  assert.equal(dashboard.get("listed").textContent, count);
  for (const [offset, label] of ["with","without"].entries()) {
    const ratio = (count-offset) + "/" + (count+(d-1)**2-offset);
    assert.equal(dashboard.get(label).textContent, d === 3 ? "No exclusion" : "≤ " + ratio);
  }
}
const {get, evaluate} = load("Twin.html");
assert.equal(get("ordinary").textContent, "23 cells");
assert.equal(get("short").textContent, "13 cells");
let count = 0;
for (let w=1; w<=get("width").max; ++w) {
  get("width").value = w;
  for (let t=0; t<=get("deadline").max; ++t) {
    get("deadline").value = t;
    for (const id of ["sample", "pulse", "clear"]) {
      get(id).onclick();
      assert.equal(evaluate("n"), w+2*Math.ceil(t/2));
      assert.equal(evaluate("N"), w+2*t);
      assert(evaluate("line[0].c.every(x=>Number.isInteger(x) && x>=0 && x<4)"));
      assert.match(get("result").textContent, /^All three diaries agree/);
      count++;
    }
  }
}
// Check both control bits and every cyclic four-symbol word through five sites.
assert(evaluate(`
  [1,2,3,4,5].every(d=>list(4**d,j=>list(d,i=>(j>>(2*i))&3))
    .every(c=>[0,1].every(q=>step(step(c,q),q,true).every((v,i)=>c[i]===v))))
`));
let worst = 4;
for (let j=0; j<8; ++j) {
  const bits = [j&1, (j>>1)&1, j>>2];
  bits.forEach((v,i)=>{
    if (evaluate("bits["+i+"]")!==v) get("bits").children[i].onclick();
  });
  get("commit").onclick();
  const score = 4 - Number(!bits[0] && !bits[1] && !bits[2]) -
                    Number(!bits[0] && bits[1] && !bits[2]);
  assert(get("score").textContent.includes(score+"/4"));
  worst = Math.min(worst, score);
  get("commit").onclick();
}
assert.equal(worst,3);
console.log(files.length, "lab pages ·",count, "diaries · 8 possible launches · minimum 3/4");
