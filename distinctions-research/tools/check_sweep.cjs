// Exercise the actual UI callbacks, without a browser or third-party packages.
'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const vm = require('node:vm')
const read = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8')
const html = read('Reader/sweep.html')
const lean = read('distinctions-lean/Distinctions/Observer/RenewalLayout.lean')
const [anchors, pivots] = [...lean.matchAll(/\[([\d, ]+)\] : List ℤ/g)]
  .map(m => m[1].split(',').map(Number))
assert.equal(anchors.length, 14)
assert.equal(pivots.length, 4)
assert.ok(pivots.every(i => i % 3 === 0))

function expected(site, time, late) {
  const i = site % 69
  if (anchors.includes(i)) return 1
  for (const pivot of pivots) {
    const left = pivot === 12 && time > 12 + Number(late)
    if (i === pivot + Number(!left)) return 1
  }
  return 0
}
const {bit, scan, reverseTrace} = require('../Reader/sweep.js')
for (let start = 0; start < 69; start++) {
  const sites = Array.from({length: 5}, (_, k) => (start + k) % 69)
  assert.ok(sites.some(i => anchors.includes(i)) ||
    sites.slice(0, 4).some(i => pivots.includes(i)))
  assert.ok(sites.some(i =>
    !anchors.includes(i) && !pivots.includes(i) && !pivots.includes(i - 1)))
  for (const reader of [0, 1, 2]) {
    assert.ok(scan(start, reader, false).some(m => m.trade))
  }
  for (const time of [12, 13, 14]) {
    for (const late of [false, true]) {
      assert.equal(bit(start, time, late), expected(start, time, late))
    }
  }
}

function element() {
  return {
    children: [],
    append(el) { this.children.push(el) },
    setAttribute(name, value) { this[name] = value },
    classList: {toggle(name, on) { this[name] = on }}
  }
}
const ui = Object.fromEntries([...html.matchAll(/\bid="([^"]+)"/g)].map(m => [m[1], element()]))
ui.reader.value = html.match(/<option value="(\d+)" selected>/)[1]
const range = html.match(/<input id="start"[^>]+>/)[0]
ui.start.value = range.match(/value="(\d+)"/)[1]
assert.ok(range.includes('min="6"') && range.includes('max="16"'))
let tick = null
vm.runInNewContext(read('Reader/sweep.js'), {
  document: { getElementById: id => ui[id], createElement: element, createElementNS: element },
  setInterval(callback) { tick = callback; return 1 },
  clearInterval() { tick = null }
})

function verify(first, j, late, k) {
  const site = first + k
  const time = site + j
  const target = Number(j % 3 !== 0)
  assert.equal(ui.meeting.textContent, 'Meeting ' + (k + 1) + ' of 5')
  assert.equal(ui.time.textContent, 'Time ' + time)
  assert.equal(ui.target.textContent, target)
  assert.equal(ui.late['aria-pressed'], String(late))
  assert.equal(ui.on['aria-pressed'], String(!late))
  assert.equal(ui.previous.disabled, k === 0)
  assert.equal(ui.next.disabled, k === 4)
  assert.equal(ui.rail.transform, 'translate(' + (350 - site * 100) + ' 0)')
  assert.equal(ui.rail.children.at(-1).transform,
    time > 12 + Number(late) ? 'translate(1200 0)' : 'translate(1300 0)')
  assert.equal(ui.picture.classList.match, expected(site, time, late) === target)
  for (const delayed of [false, true]) {
    const key = delayed ? 'Late' : 'On'
    let n = 0
    for (let index = 0; index < 5; index++) {
      const i = first + index
      const b = expected(i, i + j, delayed)
      const btn = ui['row' + key].children[index].children[0]
      assert.equal(btn.textContent, (b === target ? '✓ ' : '') + b)
      assert.equal(btn['aria-pressed'], String(delayed === late && index === k))
      if (b === target) n++
    }
    const score = n ? n + (n === 1 ? ' trade' : ' trades') : 'Miss'
    assert.equal(ui['count' + key].textContent, score)
    assert.equal(ui['score' + key].textContent, score)
  }
}
verify(10, 1, false, 2)
ui.late.onclick()
assert.equal(ui.scoreLate.textContent, 'Miss')
ui.next.onclick()
verify(10, 1, true, 3)
ui.previous.onclick()
ui.on.onclick()
verify(10, 1, false, 2)
for (let first = 6; first <= 16; first++) {
  ui.start.value = String(first)
  ui.start.oninput()
  for (let j = 0; j <= 2; j++) {
    ui.reader.value = String(j)
    ui.reader.onchange()
    for (const row of [ui.rowOn, ui.rowLate]) {
      row.children.forEach((cell, k) => {
        cell.children[0].onclick()
        verify(first, j, row === ui.rowLate, k)
      })
    }
  }
}
ui.anchor.onclick()
verify(9, 1, true, 0)
ui.example.onclick()
verify(10, 1, true, 2)
ui.play.onclick()
verify(10, 1, true, 0)
ui.play.onclick()
assert.equal(tick, null)
ui.play.onclick()
for (let k = 1; k < 5; k++) {
  tick()
  verify(10, 1, true, k)
}
assert.equal(tick, null)
// Reverse exhibit. Check the eight incoming places and ranks against the
// p=12, j=0 specialization of Sweep.detour, independent of the renderer.
const trace = reverseTrace()
assert.deepEqual(trace.map(m => m.time), [9, 10, 11, 12, 13, 14, 15, 16])
assert.deepEqual(trace.map(m => m.place), ['U11', 'U11', 'U11', 'L0', 'L0', 'L0', 'U14', 'U14'])
assert.deepEqual(trace.map(m => m.rank), [-14, -13, -12, -12, -13, -14, -14, -13])
assert.deepEqual(trace.filter(m => m.trade).map(m => m.time), [11, 14])
assert.deepEqual(trace.map(m => m.earlier), [[], [], [], [11], [10], [9], [9, 14], [10, 13]])
for (const m of trace.slice(3)) {
  assert.ok(m.earlier.some(t => t < 12), 'Each return needs a witness before time 12.')
}
const contacts = ui.traceBody.children
const rankBtn = row => row.children[3].children[0]
assert.equal(contacts.length, 8)
assert.equal(rankBtn(contacts[6])['aria-pressed'], 'true')
assert.equal(ui.calculation.textContent, '1 − 14 − 1 = −14')
contacts.forEach((row, n) => {
  const m = trace[n]
  const [time, shell, trade, , prior] = row.children
  assert.equal(time.textContent, m.time)
  assert.equal(shell.textContent, m.place)
  assert.equal(trade.textContent, m.trade ? 'Yes' : 'No')
  assert.equal(trade.classList.turn, m.trade)
  assert.equal(rankBtn(row).textContent, '−' + Math.abs(m.rank))
  assert.equal(prior.textContent, m.earlier.join(', ') || '—')
  rankBtn(row).onclick()
  assert.ok(ui.encounter.textContent.startsWith('Time ' + m.time + ' · '))
  assert.ok(ui.encounter.textContent.endsWith(m.place))
  assert.ok(ui.calculation.textContent.endsWith(' = −' + Math.abs(m.rank)))
  if (m.time === 9) assert.equal(ui.calculation.textContent, '−2 − 11 − 1 = −14')
  if (m.time === 14) assert.equal(ui.calculation.textContent, '0 − 14 = −14')
  contacts.forEach((other, k) => {
    assert.equal(other.classList['same-rank'], trace[k].rank === m.rank)
    assert.equal(rankBtn(other)['aria-pressed'], String(k === n))
    if (trace[k].rank === m.rank) assert.ok(ui.visits.textContent.includes(String(k + 9)))
  })
})
// The two experiments have independent settings.
verify(10, 1, true, 4)
ui.anchor.onclick()
assert.equal(rankBtn(contacts[7])['aria-pressed'], 'true')
console.log('Sweep passed 69 layout windows, 330 display states, presets, playback and 8 reverse contacts.')
