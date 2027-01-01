'use strict'

// Multiplicities are exact even where adjacent binomial coefficients exceed 2^53.
function choose(n, k) {
  if (k < 0 || k > n) return 0n
  let result = 1n
  for (let i = 1; i <= Math.min(k, n-k); i++) result = result * BigInt(n+1-i) / BigInt(i)
  return result
}

function sectorCounts(n, r) {
  const d = BigInt(n-2*r+1)
  const m = choose(n, r) - choose(n, r-1)
  const a = choose(n-2, r-1) - choose(n-2, r-2)
  const deficit = m > 4n*a ? m-4n*a : 0n
  const blocks = 4n*a <= m-a ? a : (m-a)/4n
  const fixed = a-blocks
  const idle5 = m-a-4n*blocks

  // EncounterCyclePacking.six. Try a full packing before releasing a cycle.
  let cycles = m/6n
  if (6n*a <= m) cycles = a
  else if ((a-cycles)/4n > cycles || 6n*cycles + 2n*((a-cycles)%4n) > m)
    cycles = m < 12n ? 0n : cycles-1n
  const dense = cycles === 0n ? 0n : (a-cycles)/4n
  const sparse = cycles-dense
  const pairs = a-cycles-4n*dense
  const idle6 = m-6n*cycles-2n*pairs
  return {r, d, m, a, deficit, blocks, fixed, idle5, dense, sparse, pairs, idle6}
}

function compare(n) {
  const sectors = Array.from({length: Math.floor(n/2)+1}, (_, r) => sectorCounts(n, r))
  const mass = weight => sectors.reduce((sum, s) => sum + s.d * weight(s), 0n)
  const N = 2n ** BigInt(n)
  const D = mass(s => s.deficit)
  const E = mass(s => s.idle5)
  const P = mass(s => s.fixed)
  const B = mass(s => 2n*s.pairs + s.idle6)
  const T = mass(s => 2n*s.pairs)

  // One common denominator for the disk bound and both order tests.
  const denominator = 4n*N*N
  const numerators = [4n*N*D-D*D, 4n*N*E, 4n*(N*(B+T)-2n*B*T)]
  const rates = numerators.map(x => Number(x)/Number(denominator))
  return {n, sectors, N, D, E, P, B, T, denominator, numerators, rates}
}

function percent(x) {
  return (100*x).toLocaleString('en-US', {maximumSignificantDigits: 4}) + '%'
}

function verdict({numerators: [four, five, six]}) {
  const first = five === six ? 'The two constructions tie.' :
    (five < six ? 'Five' : 'Six') + ' visits give the smaller error here.'
  if (five < four && six < four) return first + ' Both beat the four-visit bound.'
  if (five < four || six < four) return first + ' Only that construction beats the four-visit bound.'
  return first + ' Neither clears the four-visit bound.'
}

function experiment() {
  const get = id => document.getElementById(id)
  const show = (id, text) => { get(id).textContent = text }
  const count = x => x.toLocaleString('en-US')
  const spins = get('spins')
  const sector = get('sector')
  const examples = document.querySelectorAll('.sizes button')
  const plot = get('plot')
  const left = 74, right = 22, top = 18, bottom = 32
  const min = Number(spins.min), max = Number(spins.max)
  const data = Array.from({length: max-min+1}, (_, i) => compare(i+min))
  let selected, width, height
  const x = n => left + (n-min)/(max-min) * (width-left-right)
  const y = p => top - Math.log10(p)/10 * (height-top-bottom)
  const styles = ['four', 'five', 'six']

  function draw(group, tag, attrs, text) {
    const node = document.createElementNS(plot.namespaceURI, tag)
    for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v)
    if (text) node.textContent = text
    group.append(node)
  }

  function mark() {
    const cursor = get('cursor')
    cursor.replaceChildren()
    const cx = x(selected.n)
    draw(cursor, 'line', {x1:cx, x2:cx, y1:top, y2:height-bottom})
    selected.rates.forEach((p, i) =>
      draw(cursor, 'circle', {cx, cy:y(p), r:5, class:styles[i]}))
  }

  function chart() {
    width = plot.clientWidth
    height = plot.clientHeight
    const lines = get('lines')
    lines.replaceChildren()
    for (let i=0; i<=10; i++) {
      const p = 10 ** -i, h = y(p)
      draw(lines, 'line', {x1:left, x2:width-right, y1:h, y2:h})
      if (i%2 === 0) {
        const label = ['100%', '1%', '0.01%', '0.0001%', '10⁻⁶%', '10⁻⁸%'][i/2]
        draw(lines, 'text', {x:left-10, y:h+4, 'text-anchor':'end'}, label)
      }
    }
    for (const n of [4, 20, 40, 60, 80, 100]) {
      draw(lines, 'text', {x:x(n), y:height-8, 'text-anchor':'middle'}, String(n))
    }
    styles.forEach((style, i) => draw(lines, 'polyline', {
      class:style, points:data.map(d => x(d.n)+','+y(d.rates[i])).join(' ')
    }))
    mark()
  }

  function row(id, label, pattern, amount) {
    const tr = document.createElement('tr')
    const th = document.createElement('th')
    th.scope = 'row'
    th.textContent = label
    const dots = document.createElement('td')
    dots.className = 'pattern'
    for (const ready of pattern) {
      const dot = document.createElement('span')
      dot.textContent = ready === '1' ? '●' : '○'
      dot.setAttribute('aria-hidden','true')
      dots.append(dot)
    }
    const spoken = document.createElement('span')
    spoken.className = 'spoken'
    spoken.textContent = Array.from(pattern, c => c === '1' ? 'Ready' : 'Miss').join(', ')
    dots.append(spoken)
    const number = document.createElement('td')
    number.textContent = count(amount)
    tr.append(th, dots, number)
    get(id).append(tr)
  }

  function inspect() {
    const s = selected.sectors[Number(sector.value)]
    show('chosen', (selected.n-2*s.r)/2)
    show('population', 'At ' + selected.n + ' spins, the J = ' + (selected.n-2*s.r)/2 + ' sector has ' + count(s.m) +
      ' multiplicity label' + (s.m === 1n ? '' : 's') + ', with ' + count(s.a) + ' ready. Each label counts ' +
      count(s.d) + ' time' + (s.d === 1n ? '' : 's') + ' in the totals, once per magnetic level.')
    get('rows5').replaceChildren()
    row('rows5', '5-cycle', '10000', s.blocks)
    row('rows5', 'Fixed ready', '11111', s.fixed)
    row('rows5', 'Fixed miss', '00000', s.idle5)
    get('rows6').replaceChildren()
    row('rows6', '6-cycle', '100000', s.sparse)
    row('rows6', '6-cycle', '011111', s.dense)
    row('rows6', '2-cycle', '101010', s.pairs)
    row('rows6', 'Fixed miss', '000000', s.idle6)
    show('contribution', 'Counting magnetic levels, this sector contributes ' +
      count(s.d*s.idle5) + ' wrong-phase states at five visits and ' +
      count(s.d*(2n*s.pairs+s.idle6)) + ' at six. Each two-cycle contributes two labels.')
  }

  function update() {
    selected = data[Number(spins.value)-min]
    const {n, sectors, rates, N, D, E, P, B, T} = selected
    for (const button of examples) button.setAttribute('aria-pressed', String(Number(button.textContent) === n))
    show('size', n)
    show('n', n)
    styles.forEach((style,i) => show(style, percent(rates[i])))
    show('verdict', verdict(selected))
    const totals = get('totals')
    totals.replaceChildren()
    for (const [label, amount] of [
      ['N · All states', N], ['D · Four-visit deficit', D], ['E · Five visits, wrong phase', E],
      ['Five visits, always ready', P], ['Six visits, always ready', 0n],
      ['B · Six visits, wrong phase', B], ['T · Of B, states on two-cycles', T]
    ]) {
      const term = document.createElement('dt'), value = document.createElement('dd')
      term.textContent = label
      value.textContent = count(amount)
      totals.append(term,value)
    }
    sector.replaceChildren()
    for (const s of sectors) {
      const option = document.createElement('option')
      option.value = String(s.r)
      option.textContent = String((n-2*s.r)/2)
      sector.append(option)
    }
    // Start on the sector with the most ready labels.
    sector.value = String(sectors.reduce((u,v) => u.a >= v.a ? u : v).r)
    inspect()
    if (width) mark()
  }

  function pick(n) {
    spins.value = String(n)
    update()
  }
  for (const button of examples) button.addEventListener('click', () => pick(Number(button.textContent)))
  plot.addEventListener('click', event => {
    const fraction = (event.clientX-plot.getBoundingClientRect().left-left)/(width-left-right)
    pick(Math.max(min,Math.min(max,Math.round(min+fraction*(max-min)))))
  })
  spins.addEventListener('input', update)
  sector.addEventListener('change', inspect)
  get('board').hidden = get('inspect').hidden = false
  update()
  chart()
  window.addEventListener('resize', chart)
}

if (typeof module !== 'undefined') module.exports = {compare, percent, verdict}
if (typeof document !== 'undefined') experiment()
