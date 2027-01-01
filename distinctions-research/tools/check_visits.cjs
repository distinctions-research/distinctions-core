// Run with node tools/check_visits.cjs. No browser or third-party packages needed.
'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const vm = require('node:vm')
const {compare, percent, verdict} = require('../Reader/visits.js')
const read = file => fs.readFileSync(path.join(__dirname, '..', 'Reader', file), 'utf8')
const html = read('visits.html')

// Independent spin-addition recurrence. Index the rows by twice the total spin.
const counts = [[1n]]
for (let n=1; n<=100; n++) {
  const prev = counts[n-1]
  counts.push(Array.from({length:n+1}, (_,j) => (prev[j-1] || 0n) + (prev[j+1] || 0n)))
}

// Enumerate the two-body phase response instead of using the closed rate formula.
function order(histogram) {
  let twice = 0n
  histogram.forEach((a, i) => histogram.forEach((b, j) => {
    twice += a*b*[2n,1n,0n,1n][(i+j)%4]
  }))
  return 2n*twice
}
for (let n=4; n<=100; n++) {
  const {sectors, N,D,E,P,B,T, numerators, denominator, rates} = compare(n)
  let all = 0n, ready = 0n
  const five = [0n,0n,0n,0n], six = [0n,0n,0n,0n]
  for (const s of sectors) {
    const {r,d,m,a,blocks,fixed,idle5,dense,sparse,pairs,idle6} = s
    assert.equal(m, counts[n][n-2*r])
    assert.equal(a, counts[n-2][n-2*r] || 0n)
    assert.equal(d, BigInt(n-2*r+1))
    all += m*d
    ready += a*d
    assert.ok([blocks,fixed,idle5,dense,sparse,pairs,idle6].every(x => x >= 0n))
    assert.equal(5n*blocks+fixed+idle5, m)
    assert.equal(blocks+fixed, a)
    assert.equal(6n*(dense+sparse)+2n*pairs+idle6, m)
    assert.equal(5n*dense+sparse+pairs, a)
    assert.ok(idle5 <= (m > 5n*a ? m-5n*a : 0n)+3n)
    assert.ok(2n*pairs+idle6 <= (m > 6n*a ? m-6n*a : 0n)+11n)
    if (n <= 11) {
      for (let i=0n; 6n*i<=m; i++) {
        for (let j=0n; 6n*(i+j)<=m; j++) {
          const rest = a-i-5n*j
          if (rest >= 0n && 6n*(i+j)+2n*rest <= m) assert.ok(i+j <= sparse+dense)
        }
      }
    }
    five[0] += d*idle5
    five[1] += d*(5n*blocks+fixed)
    six[0] += d*idle6
    six[1] += d*6n*(dense+sparse)
    six[3] += d*2n*pairs
  }
  assert.equal(all, N)
  assert.equal(4n*ready, N)
  assert.equal(16n*P, N+4n*E)
  assert.equal(B, six[0]+six[3])
  assert.equal(T, six[3])
  assert.equal(denominator, 4n*N*N)
  assert.deepEqual(numerators, [denominator-(2n*N-D)**2n, order(five), order(six)])
  assert.ok(rates.every(x => x > 1e-10 && x <= 1))
}

for (const [n,d,e,b,t] of [
  [8,30n,48n,76n,36n],
  [12,350n,192n,130n,54n],
  [16,3822n,1352n,670n,26n],
  [100,11813836707124544873373021072n,1015956089674668035789156n,1017600640410065979568n,1864n]
]) {
  const {D,E,B,T} = compare(n)
  assert.deepEqual([D,E,B,T], [d,e,b,t])
}
assert.match(verdict(compare(8)), /Five visits.*Neither/)
assert.match(verdict(compare(16)), /Six visits.*Both/)
assert.equal(percent(compare(16).rates[2]), '1.061%')

// Run the shipped handlers against the IDs and presets in the shipped HTML.
function element() {
  return {
    children: [], clientWidth: 560, clientHeight: 320,
    append(...nodes) { this.children.push(...nodes) },
    replaceChildren() { this.children = [] },
    setAttribute(k,v) { this[k] = v },
    addEventListener(k,f) { this[k] = f },
    getBoundingClientRect() { return {left:0} }
  }
}
const ids = Object.fromEntries([...html.matchAll(/ id="(\w+)"/g)].map(m=>[m[1],element()]))
const buttons = [...html.matchAll(/<button type="button">(\d+)<\/button>/g)]
  .map(m=>({...element(),textContent:m[1]}))
const input = html.match(/<input id="spins"[^>]+>/)[0]
for (const [,k,v] of input.matchAll(/(min|max|value)="(\d+)"/g)) ids.spins[k] = v
assert.deepEqual([ids.spins.min,ids.spins.max], ['4','100'])
const window = element()
vm.runInNewContext(read('visits.js'), {window, document:{
  getElementById: id=>ids[id], createElement:element, createElementNS:element,
  querySelectorAll: () => buttons
}})
assert.equal(ids.six.textContent,'1.061%')
assert.equal(ids.cursor.children.length,4)
assert.equal(buttons.length,5)
for (const button of buttons) {
  button.click()
  assert.equal(ids.size.textContent,Number(button.textContent))
  assert.equal(button['aria-pressed'],'true')
  assert.equal(ids.totals.children.length,14)
}
ids.spins.value='9'
ids.spins.input()
assert.equal(ids.sector.children.length,5)
ids.sector.value='0'
ids.sector.change()
assert.match(ids.population.textContent,/10 times/)
assert.equal(ids.rows5.children.length,3)
assert.equal(ids.rows6.children.length,4)
window.resize()
ids.plot.click({clientX:74})
assert.equal(ids.size.textContent,4)
console.log('Visit comparison passed for all 97 sizes, both phase tables and local controls.')
