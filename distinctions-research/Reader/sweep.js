'use strict'

// A single right-to-left move on the first pair of a periodic upper row.
// All other pairs stay on their right endpoints throughout the experiment.
const anchors = new Set([0, 5, 9, 16, 20, 24, 31, 35, 39, 46, 50, 54, 61, 65])
const pivots = [12, 27, 42, 57]

function position(time, late) {
  return time <= (late ? 13 : 12) ? 13 : 12
}

function bit(site, time, late) {
  const i = ((site % 69) + 69) % 69
  return Number(anchors.has(i) ||
    pivots.some(p => i === (p === 12 ? position(time, late) : p + 1)))
}

function scan(first, reader, late) {
  const target = Number(reader % 3 !== 0)
  return Array.from({ length: 5 }, (_, k) => {
    const site = first + k
    const time = site + reader
    const digit = bit(site, time, late)
    return { site, time, digit, target, trade: digit === target }
  })
}

function mount(doc) {
  const byId = id => doc.getElementById(id)
  const reader = byId('reader')
  const start = byId('start')
  let step = 2
  let late = false
  let timer = null

  function shape(parent, kind, attrs, label) {
    const el = doc.createElementNS(byId('picture').namespaceURI, kind)
    for (const [key, value] of Object.entries(attrs)) el.setAttribute(key, value)
    if (label !== undefined) el.textContent = label
    parent.append(el)
    return el
  }

  const rail = byId('rail')
  function drawSite(group, x, cls, value) {
    shape(group, 'circle', {cx: x, cy: 83, r: 31, class: cls})
    shape(group, 'text', {x, y: 83, class: 'digit ' + cls}, value)
  }
  for (let i = 2; i <= 24; i++) {
    const x = i * 100
    shape(rail, 'text', {x, y: 23, class: 'index'}, i)
    drawSite(rail, x, anchors.has(i) ? 'fixed' : 'empty', Number(anchors.has(i)))
  }
  shape(rail, 'path', {d: 'M1200 123 Q1250 156 1300 123', class: 'pair'})
  const mark = shape(rail, 'g', {class: 'mark'})
  drawSite(mark, 0, 'shift', 1)

  const columns = Array.from({length: 5}, (_, k) => {
    function cell(id, header) {
      const el = doc.createElement(header ? 'th' : 'td')
      if (header) el.scope = 'col'
      byId(id).append(el)
      return el
    }
    const buttons = ['rowOn', 'rowLate'].map((row, r) => {
      const button = doc.createElement('button')
      button.type = 'button'
      button.onclick = () => change(k, r === 1)
      cell(row, false).append(button)
      return button
    })
    return { site: cell('sites', true), time: cell('times', true), buttons }
  })

  function render() {
    const first = Number(start.value)
    const j = Number(reader.value)
    const rows = [scan(first, j, false), scan(first, j, true)]
    const current = rows[Number(late)][step]
    const {site, time, target, trade, digit} = current
    const result = trade ? 'Trade' : 'No trade'
    const set = (id, value) => { byId(id).textContent = value }
    set('meeting', 'Meeting ' + (step + 1) + ' of 5')
    set('time', 'Time ' + time)
    set('range', first + ' to ' + (first + 4))
    start.setAttribute('aria-valuetext', 'Sites ' + first + ' to ' + (first + 4))
    set('tag', 'Reader ' + j)
    set('target', target)
    set('hit', result)
    set('now', 'Site ' + site + ' · ' + result)
    set('drawingDesc', 'Reader ' + j + ' needs ' + target + '. At time ' + time +
        ' site ' + site + ' shows ' + digit + '. ' + result + '.')
    rail.setAttribute('transform', 'translate(' + (350 - site * 100) + ' 0)')
    mark.setAttribute('transform', 'translate(' + position(time, late) * 100 + ' 0)')
    byId('picture').classList.toggle('match', trade)
    byId('on').setAttribute('aria-pressed', String(!late))
    byId('late').setAttribute('aria-pressed', String(late))
    byId('previous').disabled = step === 0
    byId('next').disabled = step === 4
    set('play', timer === null ? 'Play five' : 'Stop')

    const counts = rows.map((row, r) => {
      const count = row.filter(m => m.trade).length
      const timing = r ? 'Late' : 'On'
      const score = count === 0 ? 'Miss' : count + (count === 1 ? ' trade' : ' trades')
      set('count' + timing, score)
      set('score' + timing, score)
      row.forEach((m, k) => {
        const col = columns[k]
        col.site.textContent = m.site
        col.time.textContent = m.time
        const button = col.buttons[r]
        button.textContent = (m.trade ? '✓ ' : '') + m.digit
        button.classList.toggle('trade', m.trade)
        button.setAttribute('aria-pressed', String(r === Number(late) && k === step))
        button.setAttribute('aria-label', (r ? 'Late' : 'On time') + ', site ' + m.site +
          ', time ' + m.time + ', digit ' + m.digit + (m.trade ? ', trade' : ', no trade'))
      })
      return count
    })
    const anchor = rows[0].find(m => anchors.has(m.site))
    let summary
    if (!target) {
      summary = 'Reader 0 wants a zero. ' + (counts[0] === 5 ?
        'It misses the moving 1 on time and trades at all five sites.' :
        'A permanent zero guarantees a trade under either timing.')
    } else if (!counts[1]) {
      summary = 'On time, reader 1 catches the 1 at site 12. One tick late, the mark jumps behind the reader. All five meetings miss.'
    } else if (anchor) {
      summary = 'Site ' + anchor.site + ' is an anchor. Reader ' + j +
        ' gets a trade there at time ' + anchor.time + ' under either timing.'
    } else {
      summary = 'Reader 2 reaches site 12 at time 14. The 1 has already arrived there under either timing.'
    }
    if (byId('explanation').textContent !== summary) set('explanation', summary)
  }

  function stop() {
    clearInterval(timer)
    timer = null
  }
  function change(k, delayed) {
    stop()
    step = k
    late = delayed
    render()
  }
  byId('play').onclick = () => {
    if (timer !== null) return change(step, late)
    step = 0
    timer = setInterval(() => {
      step++
      if (step === 4) stop()
      render()
    }, 1250)
    render()
  }
  byId('previous').onclick = () => change(step - 1, late)
  byId('next').onclick = () => change(step + 1, late)
  byId('on').onclick = () => change(step, false)
  byId('late').onclick = () => change(step, true)
  reader.onchange = start.oninput = () => change(step, late)
  byId('example').onclick = () => {
    start.value = '10'
    reader.value = '1'
    change(2, true)
  }
  byId('anchor').onclick = () => {
    start.value = '9'
    reader.value = '1'
    change(0, true)
  }
  render()
}

// Reverse the direction and keep the scheduled boundary. We only need the
// four upper sites from 11 to 14. Along this path both equalities force
// trades, since the two guard shells have no other compatible lower contact
// in the window from -2 to 2. Elsewhere equality alone need not force a trade.
function reverseTrace() {
  const path = []
  let upper = true
  let shell = 11
  for (let time = 9; time <= 16; time++) {
    const i = upper ? shell : time - shell
    const j = upper ? time - shell : shell
    const mark = time <= 12 ? 12 : 13
    const trade = (i === mark) === (j % 3 !== 0)
    const rank = j - i - Number(upper)
    const earlier = path.filter(m => m.rank === rank).map(m => m.time)
    const place = (upper ? 'U' : 'L') + shell
    path.push({time, place, i, j, upper, rank, trade, earlier})
    if (trade) {
      shell = upper ? j : i
      upper = !upper
    }
  }
  return path
}

function mountTrace(doc) {
  const byId = id => doc.getElementById(id)
  const signed = n => String(n).replace('-', '−')
  const trace = reverseTrace()
  const rows = trace.map(m => {
    const row = doc.createElement('tr')
    function field(label, heading = false) {
      const cell = doc.createElement(heading ? 'th' : 'td')
      if (heading) cell.scope = 'row'
      if (label !== undefined) cell.textContent = label
      row.append(cell)
      return cell
    }
    field(m.time, true)
    field(m.place)
    field(m.trade ? 'Yes' : 'No').classList.toggle('turn', m.trade)
    const button = doc.createElement('button')
    button.type = 'button'
    button.textContent = signed(m.rank)
    button.setAttribute('aria-label', 'Rank ' + signed(m.rank) + ' at time ' + m.time)
    button.setAttribute('aria-controls', 'rankDetail')
    button.onclick = () => select(m)
    field().append(button)
    field(m.earlier.length ? m.earlier.join(', ') : '—')
    byId('traceBody').append(row)
    return {row, button, meeting: m}
  })

  function select(m) {
    for (const {row, button, meeting} of rows) {
      row.classList.toggle('same-rank', meeting.rank === m.rank)
      button.setAttribute('aria-pressed', String(meeting === m))
    }
    byId('encounter').textContent = 'Time ' + m.time + ' · U' + m.i +
      ' meets L' + signed(m.j) + ' · Arriving on ' + m.place
    byId('calculation').textContent = signed(m.j) + ' − ' + m.i +
      (m.upper ? ' − 1' : '') + ' = ' + signed(m.rank)
    const times = trace.filter(other => other.rank === m.rank).map(other => other.time)
    byId('visits').textContent = 'Visits to rank ' + signed(m.rank) + ' at times ' +
      times.slice(0, -1).join(', ') + ' and ' + times.at(-1) + '.'
  }
  select(trace[6])
}

if (typeof document !== 'undefined') {
  mount(document)
  mountTrace(document)
}
if (typeof module !== 'undefined') module.exports = {bit, scan, position, reverseTrace}
