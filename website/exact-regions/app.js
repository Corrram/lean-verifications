// The explorer of the exact regions: a matrix of all pairs, the region of one pair, and the
// copula that belongs to a point on its boundary. The formulas and symbols are part of the page,
// see page.mjs; the copulas are computed in worker.js.
import {COEFFICIENTS, range} from './engine.js';
import {REGIONS, fibre, outline, regionOf} from './regions.js';

const $ = id => document.getElementById(id);
const SVG = 'http://www.w3.org/2000/svg';
const svg = (name, attributes = {}, ...children) => {
  const e = document.createElementNS(SVG, name);
  for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v);
  e.append(...children);
  return e;
};
const html = (name, attributes = {}, ...children) => {
  const e = document.createElement(name);
  for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v);
  e.append(...children);
  return e;
};
const number = (x, digits = 3) => { const s = x.toFixed(digits); return (Number(s) === 0 ? s.replace('-', '') : s).replace('-', '−'); };
const clamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x));

// ------------------------------------------------------------------ symbols and names
const entry = key => $('coefficient-' + key);
const nameOf = key => entry(key).dataset.name;
const capital = s => s[0].toUpperCase() + s.slice(1);
/** The symbol of a coefficient, as it is typeset on the page. */
const symbol = key => entry(key).querySelector('.katex').cloneNode(true);
const value = key => { const e = html('span', {class: 'er-of'}); e.append(symbol(key), '(', html('i', {}, 'C'), ')'); return e; };
/** The same symbols for the drawings: letter, index, font. */
const LETTERS = {beta: ['β'], rho: ['ρ'], tau: ['τ'], phi: ['ϕ'], gamma: ['γ'], nu: ['ν'], eta: ['η'], rhoN: ['ρ', 'N'], arach: ['a', '', 'Fraktur'], con: ['c', '', 'Fraktur'],
  xi: ['ξ'], omega: ['ω'], zeta: ['ζ', '1'], A: ['A', '', 'Caligraphic'], chi: ['χ'], rhoup: ['ρ', '↑'], xiplus: ['ξ', '+'], sigma: ['σ'], kappa: ['κ'], R: ['R'],
  L: ['L', '', 'Caligraphic'], H: ['H', '', 'Caligraphic'], S: ['Δ', 'S', 'Main']};
const letter = (key, attributes) => {
  const [text, index, font = 'Math'] = LETTERS[key], e = svg('text', {class: `er-letter er-${font.toLowerCase()}`, ...attributes}, text);
  if (index) e.append(svg('tspan', {class: 'er-index', dy: '0.28em'}, index));
  return e;
};

// ------------------------------------------------------------------ the state
const state = {x: 'kappa', y: 'rho', arc: 0, t: 0.55};
let view = null;                                          // the region in the orientation of the page
let copula = null;                                        // the last answer of the worker
let playing = 0;

const oriented = flip => ([x, y]) => flip ? [y, x] : [x, y];
/** Everything about the region of x and y that does not depend on the point on the boundary. */
function look(x, y) {
  const r = regionOf(x, y);
  if (!r) return {x, y, r: null, arcs: []};
  const flip = r.x !== x, turn = oriented(flip);
  const words = s => !flip ? s : s.replace('upper', 'right').replace('lower', 'left').replace('above', 'right of').replace('below', 'left of');
  const arcs = r.arcs.map(a => ({
    label: words(a.label), attained: a.attained, note: a.note, known: !!a.copula, at: t => turn(a.point(t)),
    points: Array.from({length: 241}, (_, i) => turn(a.point(i / 240))),
  }));
  return {x, y, r, flip, arcs, path: outline(r, 900).map(turn), alone: r.point ? turn(r.point) : null};
}
function choose(x, y, arc = 0, t = 0.55) {
  if (x === y || !COEFFICIENTS.includes(x) || !COEFFICIENTS.includes(y)) return;
  stop();
  view = look(x, y);
  Object.assign(state, {x, y, arc: clamp(arc, 0, Math.max(0, view.arcs.length - 1)), t: clamp(t, 0, 1)});
  if (!view.r) copula = null;
  drawSelects(); drawSelection(); drawPlot(); drawArcs(); drawFormula(); move();
}
/** Called whenever the point on the boundary has changed. */
function move(arc = state.arc, t = state.t) {
  if (arc !== state.arc) { state.arc = arc; }
  state.t = t;
  drawPoint(); remember();
  if (view.r) ask(false); else drawCopula();
}
let remembered = 0, started = false;                      // the address stays as it is until something is chosen
function remember() {
  clearTimeout(remembered);
  if (!started) return;
  remembered = setTimeout(() => history.replaceState(null, '', `#${state.x}-${state.y}` + (view.r ? `/${state.arc}/${+state.t.toFixed(3)}` : '')), 250);
}
function recall() {
  const m = /^#([A-Za-z]+)-([A-Za-z]+)(?:\/(\d+)\/([\d.]+))?$/.exec(location.hash);
  if (!m || !COEFFICIENTS.includes(m[1]) || !COEFFICIENTS.includes(m[2]) || m[1] === m[2]) return false;
  choose(m[1], m[2], m[3] ? Number(m[3]) : 0, m[4] ? Number(m[4]) : 0.55);
  return true;
}

// ------------------------------------------------------------------ the worker
const worker = new Worker(new URL('./worker.js', import.meta.url), {type: 'module'});
let busy = false, wanted = null, later = 0;
function ask(fine) {
  clearTimeout(later);
  wanted = {id: view.r.id, arc: state.arc, t: state.t, fine};
  send();
}
function send() {
  if (busy || !wanted) return;
  busy = true;
  worker.postMessage(wanted);
  wanted = null;
}
worker.onmessage = ({data}) => {
  busy = false;
  if (view.r?.id === data.id && data.arc === state.arc) {
    copula = data;
    drawCopula();
    // a quick answer first, and an accurate one as soon as the point rests
    if (!wanted && !data.fine && !data.missing) later = setTimeout(() => ask(true), playing ? 1e6 : 140);
  }
  send();
};
worker.onerror = () => { busy = false; copula = {missing: 'error'}; drawCopula(); };

// ------------------------------------------------------------------ 1. the matrix of all pairs
const CELL = 24, EDGE = 30, COUNT = COEFFICIENTS.length, SIDE = EDGE + COUNT * CELL + 2;
const dots = [], tip = $('er-tip');
let mark, hover, columns, rows;
function drawMatrix() {
  const root = svg('svg', {viewBox: `0 0 ${SIDE} ${SIDE}`, role: 'img', 'aria-label': 'Overview of all pairs of the 23 coefficients. The two menus above offer the same choice.'});
  const cells = svg('g'), shapes = svg('g'), marks = svg('g', {class: 'er-dots'});
  columns = svg('g'); rows = svg('g');
  COEFFICIENTS.forEach((c, i) => {
    columns.append(letter(c, {x: EDGE + (i + 0.5) * CELL, y: 19}));
    rows.append(letter(c, {x: 14, y: EDGE + (i + 0.5) * CELL + 5}));
    cells.append(svg('rect', {class: 'er-diagonal', x: EDGE + i * CELL, y: EDGE + i * CELL, width: CELL, height: CELL}));
  });
  const grid = [];
  for (let i = 0; i <= COUNT; i++) grid.push(`M${EDGE} ${EDGE + i * CELL}h${COUNT * CELL}M${EDGE + i * CELL} ${EDGE}v${COUNT * CELL}`);
  cells.append(svg('path', {class: 'er-grid', d: grid.join('')}));
  for (const r of REGIONS) {
    const path = outline(r, 60);
    for (const flip of [false, true]) {
      const [x, y] = flip ? [r.y, r.x] : [r.x, r.y], left = EDGE + COEFFICIENTS.indexOf(x) * CELL + 3, top = EDGE + COEFFICIENTS.indexOf(y) * CELL + 3, size = CELL - 6;
      const [x0, x1] = range(x), [y0, y1] = range(y), place = ([a, b]) => [left + (a - x0) / (x1 - x0) * size, top + (y1 - b) / (y1 - y0) * size];
      shapes.append(svg('path', {class: r.theorem ? 'er-new' : 'er-known', d: 'M' + path.map(p => place(oriented(flip)(p)).map(z => z.toFixed(1)).join(' ')).join('L') + 'Z'}));
      const dot = svg('circle', {r: 2.6, visibility: 'hidden'});
      marks.append(dot);
      dots.push({x, y, dot, place});
    }
  }
  hover = svg('rect', {class: 'er-hover', width: CELL, height: CELL, visibility: 'hidden'});
  mark = svg('rect', {class: 'er-mark', width: CELL, height: CELL});
  root.append(cells, columns, rows, shapes, hover, mark, marks);
  $('er-matrix').append(root);
  const cell = event => {
    const box = root.getBoundingClientRect(), scale = SIDE / box.width;
    const i = Math.floor(((event.clientX - box.left) * scale - EDGE) / CELL), j = Math.floor(((event.clientY - box.top) * scale - EDGE) / CELL);
    return i >= 0 && j >= 0 && i < COUNT && j < COUNT && i !== j ? [i, j] : null;
  };
  root.addEventListener('pointermove', event => {
    const at = event.pointerType === 'touch' ? null : cell(event);
    hover.setAttribute('visibility', at ? 'visible' : 'hidden');
    root.style.cursor = at ? 'pointer' : 'default';
    if (!at) { tip.hidden = true; return; }
    const [x, y] = at.map(i => COEFFICIENTS[i]), r = regionOf(x, y);
    hover.setAttribute('x', EDGE + at[0] * CELL); hover.setAttribute('y', EDGE + at[1] * CELL);
    tip.replaceChildren(html('strong', {}, nameOf(x), ' and ', nameOf(y)), html('span', {}, r ? r.theorem ? `new, Theorem 4.${r.theorem}` : 'known from the literature' : 'left open'));
    showTip(event);
  });
  root.addEventListener('pointerleave', () => { hover.setAttribute('visibility', 'hidden'); tip.hidden = true; });
  root.addEventListener('click', event => { const at = cell(event); if (at) choose(...at.map(i => COEFFICIENTS[i])); });
}
/** The tooltip next to the pointer, inside of the explorer. */
function showTip(event) {
  tip.hidden = false;
  const box = $('explorer').getBoundingClientRect(), x = event.clientX - box.left, y = event.clientY - box.top;
  tip.style.left = clamp(x + 14, 4, box.width - tip.offsetWidth - 4) + 'px';
  tip.style.top = (y + 18) + 'px';
}
function drawSelection() {
  const i = COEFFICIENTS.indexOf(state.x), j = COEFFICIENTS.indexOf(state.y);
  mark.setAttribute('x', EDGE + i * CELL); mark.setAttribute('y', EDGE + j * CELL);
  [...columns.children].forEach((e, k) => e.classList.toggle('er-active', k === i));
  [...rows.children].forEach((e, k) => e.classList.toggle('er-active', k === j));
}
function drawSelects() {
  const fill = (select, chosen, other) => {
    const groups = {new: [], known: [], open: []};
    for (const c of COEFFICIENTS) if (c !== other) { const r = regionOf(c, other); groups[r ? r.theorem ? 'new' : 'known' : 'open'].push(c); }
    const label = {new: 'New regions', known: 'Known regions', open: 'Left open'};
    select.replaceChildren(...Object.entries(groups).filter(([, g]) => g.length).map(([k, g]) => html('optgroup', {label: label[k]}, ...g.map(c => html('option', {value: c}, capital(nameOf(c)))))));
    select.value = chosen;
  };
  const all = COEFFICIENTS.map(c => html('option', {value: c}, capital(nameOf(c))));
  $('er-x').replaceChildren(...all); $('er-x').value = state.x;
  fill($('er-y'), state.y, state.x);
}

// ------------------------------------------------------------------ 2. the region and its boundary
const SIZE = 360, BOX = {left: 38, right: 14, top: 26, bottom: 34};
const ticks = c => c === 'phi' ? [-0.5, 0, 0.5, 1] : c === 'arach' ? [-0.875, 0, 0.5, 1] : range(c)[0] < 0 ? [-1, -0.5, 0, 0.5, 1] : [0, 0.25, 0.5, 0.75, 1];
const tickText = v => ({'-0.875': '−⅞', '-0.5': '−½', '0.5': '½', '0.25': '¼', '0.75': '¾'}[v] ?? String(v).replace('-', '−'));
let place, back, fibreMarks, handle, ghost, selected, plotRoot;
function drawPlot() {
  const {x, y, r, arcs, path, alone} = view, [x0, x1] = range(x), [y0, y1] = range(y), w = SIZE - BOX.left - BOX.right, h = SIZE - BOX.top - BOX.bottom, pad = 7;
  place = ([a, b]) => [BOX.left + pad + (a - x0) / (x1 - x0) * (w - 2 * pad), BOX.top + pad + (y1 - b) / (y1 - y0) * (h - 2 * pad)];
  back = ([a, b]) => [x0 + (a - BOX.left - pad) / (w - 2 * pad) * (x1 - x0), y1 - (b - BOX.top - pad) / (h - 2 * pad) * (y1 - y0)];
  const line = points => 'M' + points.filter(p => p.every(Number.isFinite)).map(p => place(p).map(z => z.toFixed(2)).join(' ')).join('L');
  const root = svg('svg', {viewBox: `0 0 ${SIZE} ${SIZE}`, role: 'img', 'aria-label': `Exact region of ${nameOf(x)} and ${nameOf(y)}`});
  root.append(svg('rect', {class: 'er-frame', x: BOX.left, y: BOX.top, width: w, height: h}));
  for (const v of ticks(x)) { const [a] = place([v, y0]); root.append(svg('path', {class: v ? 'er-tick' : 'er-tick er-zero', d: `M${a} ${BOX.top}v${h}`}), svg('text', {class: 'er-number', x: a, y: SIZE - 19, 'text-anchor': 'middle'}, tickText(v))); }
  for (const v of ticks(y)) { const [, b] = place([x0, v]); root.append(svg('path', {class: v ? 'er-tick' : 'er-tick er-zero', d: `M${BOX.left} ${b}h${w}`}), svg('text', {class: 'er-number', x: BOX.left - 6, y: b + 4, 'text-anchor': 'end'}, tickText(v))); }
  root.append(letter(x, {x: SIZE - BOX.right - 6, y: SIZE - 3}), letter(y, {x: BOX.left - 14, y: 15}));
  if (r) {
    root.append(svg('path', {class: 'er-area' + (r.theorem ? '' : ' er-area-known'), d: line(path) + 'Z'}));
    fibreMarks = svg('path', {class: 'er-fibre'});
    selected = svg('path', {class: 'er-selected'});
    root.append(fibreMarks);
    for (const a of arcs) root.append(svg('path', {class: a.attained ? 'er-boundary' : 'er-boundary er-unattained', d: line(a.points)}));
    root.append(selected);
    if (alone) { const [a, b] = place(alone); root.append(svg('circle', {class: 'er-alone', cx: a, cy: b, r: 3.4})); }
    ghost = svg('circle', {class: 'er-ghost', r: 4.5, visibility: 'hidden'});
    handle = svg('g', {class: 'er-handle'}, svg('circle', {class: 'er-grip', r: 20}), svg('circle', {class: 'er-knob', r: 7}));
    root.append(ghost, handle);
    root.addEventListener('pointerdown', event => {
      if (event.button || (event.pointerType === 'touch' && !handle.contains(event.target))) return;
      event.preventDefault();
      root.setPointerCapture(event.pointerId);
      root.dataset.dragging = 'yes'; tip.hidden = true;
      stop(); follow(event);
    });
    root.addEventListener('pointermove', event => { if (root.dataset.dragging) follow(event); else if (event.pointerType !== 'touch') explain(event); });
    for (const name of ['pointerup', 'pointercancel']) root.addEventListener(name, () => { delete root.dataset.dragging; });
    root.addEventListener('pointerleave', () => { tip.hidden = true; });
    root.addEventListener('click', event => { if (event.pointerType === 'touch') { stop(); follow(event); } });
  } else root.append(svg('text', {class: 'er-open', x: BOX.left + w / 2, y: BOX.top + h / 2, 'text-anchor': 'middle'}, 'left open'));
  plotRoot = root;
  $('er-plot').replaceChildren(root);
}
const pointer = event => { const box = plotRoot.getBoundingClientRect(); return [(event.clientX - box.left) * SIZE / box.width, (event.clientY - box.top) * SIZE / box.height]; };
/** The distance of p from the segment from a to b, and the position of the closest point on it. */
function distance([px, py], [ax, ay], [bx, by]) {
  const dx = bx - ax, dy = by - ay, q = dx * dx + dy * dy, s = q > 0 ? clamp(((px - ax) * dx + (py - ay) * dy) / q, 0, 1) : 0;
  return [Math.hypot(px - ax - s * dx, py - ay - s * dy), s];
}
/** Moves to the boundary point next to the pointer. */
function follow(event) {
  const p = pointer(event);
  let best = [Infinity, 0, 0];
  view.arcs.forEach((a, k) => {
    const points = a.points.map(place), bonus = k === state.arc ? 1.5 : 0;       // no jumps between arcs that touch
    for (let i = 1; i < points.length; i++) {
      const [d, s] = distance(p, points[i - 1], points[i]);
      if (d - bonus < best[0]) best = [d - bonus, k, (i - 1 + s) / (points.length - 1)];
    }
  });
  if (best[1] !== state.arc) { state.arc = best[1]; drawArcs(); }
  move(best[1], best[2]);
}
/** Whether a copula with the two values under the pointer exists. */
function explain(event) {
  const [a, b] = back(pointer(event)), {x, y, path} = view, [x0, x1] = range(x), [y0, y1] = range(y);
  if (a < x0 || a > x1 || b < y0 || b > y1) { tip.hidden = true; return; }
  const inside = fibre(path, a).some(([lo, hi]) => b >= lo && b <= hi);
  const line = html('strong'); line.append(symbol(x), ` = ${number(a, 2)}, `, symbol(y), ` = ${number(b, 2)}`);
  tip.replaceChildren(line, html('span', {}, inside ? 'possible: some copula has these two values' : 'impossible for every copula'));
  showTip(event);
}
function drawArcs() {
  const box = $('er-arcs');
  if (box.childElementCount !== view.arcs.length || box.dataset.id !== state.x + state.y) {
    box.dataset.id = state.x + state.y;
    box.replaceChildren(...view.arcs.map((a, k) => {
      const b = html('button', {type: 'button', role: 'radio'}, a.label);
      if (!a.attained) b.append(html('small', {}, ' not attained'));
      b.addEventListener('click', () => { stop(); state.arc = k; drawArcs(); move(k, 0.55); });
      return b;
    }));
  }
  [...box.children].forEach((b, k) => { b.setAttribute('aria-checked', k === state.arc); b.tabIndex = k === state.arc ? 0 : -1; });
  $('er-moving').hidden = !view.r;
}
$('er-arcs').addEventListener('keydown', event => {
  const step = {ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1}[event.key];
  if (!step) return;
  event.preventDefault();
  const next = (state.arc + step + view.arcs.length) % view.arcs.length;
  state.arc = next; drawArcs(); move(next, 0.55); $('er-arcs').children[next].focus();
});
/** The possible values of the second coefficient for the value a of the first one, as text. */
function section(a) {
  const {path, arcs, alone, x, y} = view, xs = path.map(p => p[0]), lowest = Math.min(...xs), highest = Math.max(...xs);
  if (alone && Math.abs(a - alone[0]) < 1e-9) return {intervals: [[alone[1], alone[1]]], text: number(alone[1])};
  const intervals = fibre(path, clamp(a, lowest + 1e-6, highest - 1e-6));
  const [x0, x1] = range(x), [y0, y1] = range(y), unit = ([p, q]) => [(p - x0) / (x1 - x0), (q - y0) / (y1 - y0)];
  const near = (b, attained) => arcs.some(c => c.attained === attained && c.points.some((p, i) => i > 0 && distance(unit([a, b]), unit(c.points[i - 1]), unit(p))[0] < 0.004));
  const isOpen = b => near(b, false) && !near(b, true);
  const text = intervals.map(([lo, hi]) => hi - lo < 5e-4 ? `{${number((lo + hi) / 2)}}` : (isOpen(lo) ? '(' : '[') + number(lo) + ', ' + number(hi) + (isOpen(hi) ? ')' : ']')).join(' ∪ ');
  return {intervals, text};
}
function drawPoint() {
  const box = $('er-bounds');
  if (!view.r) {
    box.replaceChildren('The article gives no formula for the region of ', symbol(state.x), ' and ', symbol(state.y), '. All pairs with a formula have a shape in the overview.');
    return;
  }
  const a = view.arcs[state.arc], p = a.at(state.t), [px, py] = place(p), {intervals, text} = section(p[0]);
  handle.setAttribute('transform', `translate(${px} ${py})`);
  handle.classList.toggle('er-hollow', !a.attained);
  selected.setAttribute('d', 'M' + a.points.map(q => place(q).map(z => z.toFixed(2)).join(' ')).join('L'));
  selected.classList.toggle('er-unattained', !a.attained);
  fibreMarks.setAttribute('d', intervals.map(([lo, hi]) => { const [u, v] = place([p[0], lo]), [, z] = place([p[0], hi]); return `M${u} ${v}V${z}M${u - 4} ${v}h8M${u - 4} ${z}h8`; }).join(''));
  const slider = $('er-t');
  slider.value = state.t;
  slider.setAttribute('aria-valuetext', `${nameOf(state.x)} ${number(p[0])}, ${nameOf(state.y)} ${number(p[1])}`);
  const single = intervals.length === 1 && intervals[0][1] - intervals[0][0] < 5e-4;
  box.replaceChildren('If ', value(state.x), ` = ${number(p[0])}, then the possible values of `, value(state.y), single ? ' are only ' : ' are exactly those in ', html('b', {}, single ? number(intervals[0][0]) : text), '.');
}
$('er-t').addEventListener('input', event => { stop(); move(state.arc, Number(event.target.value)); });
function stop() { cancelAnimationFrame(playing); playing = 0; $('er-play').setAttribute('aria-pressed', 'false'); if (copula && !copula.fine && !copula.missing && view?.r) { clearTimeout(later); later = setTimeout(() => ask(true), 140); } }
$('er-play').addEventListener('click', () => {
  if (playing) { stop(); return; }
  $('er-play').setAttribute('aria-pressed', 'true');
  let last = performance.now();
  if (state.t > 0.999) state.t = 0;
  const step = now => {
    const t = state.t + (now - last) / 9000;
    last = now;
    if (t < 1) move(state.arc, t);
    else { const next = (state.arc + 1) % view.arcs.length; state.arc = next; drawArcs(); move(next, 0); }
    playing = requestAnimationFrame(step);
  };
  playing = requestAnimationFrame(step);
});

// ------------------------------------------------------------------ 3. the copula
const STOPS = [[0, 255, 255, 255], [0.29, 214, 230, 239], [0.5, 166, 202, 220], [0.75, 94, 157, 190], [0.94, 36, 104, 140], [1, 16, 63, 89]];
const COLORS = Array.from({length: 256}, (_, i) => {
  const t = i / 255, k = Math.max(1, STOPS.findIndex(s => s[0] >= t)), [a, ...from] = STOPS[k - 1], [b, ...to] = STOPS[k], s = (t - a) / (b - a);
  return from.map((x, j) => Math.round(x + s * (to[j] - x)));
});
const shade = density => 1 - 2 ** -density;               // 0, 1/2, 3/4, 1 for the densities 0, 1, 2, and infinity
const canvas = $('er-picture'), tile = document.createElement('canvas');
let mode = 'density';
function drawCopula() {
  drawPicture(); drawValues();
  const a = view.arcs[state.arc], box = $('er-name'), note = $('er-note');
  $('explorer').classList.toggle('er-without', !view.arcs.some(b => b.known));
  const reason = !view.r ? 'This region is left open, so there is no boundary to choose a copula from.' : !copula ? '' : {small: 'Close to this point, the copula consists of so many small pieces that they cannot be drawn.', unknown: '', error: 'This copula could not be computed.'}[copula.missing] ?? '';
  if (copula && !copula.missing) {
    const name = copula.name ?? (view.r.theorem ? `the extremal copula from the proof of Theorem 4.${view.r.theorem}` : 'the extremal copula from the reference');
    box.replaceChildren(html('strong', {}, 'Copula: '), name + '.');
  } else box.replaceChildren(reason);
  note.textContent = a?.note ?? '';
}
function drawPicture() {
  const size = Math.round(canvas.clientWidth * Math.min(2, window.devicePixelRatio || 1));
  if (!size) return;
  if (canvas.width !== size) canvas.width = canvas.height = size;
  const g = canvas.getContext('2d');
  g.setTransform(1, 0, 0, 1, 0, 0);
  g.clearRect(0, 0, size, size);
  $('er-copula').classList.toggle('er-empty', !copula || !!copula.missing);
  if (!copula || copula.missing) return;
  g.fillStyle = '#fff'; g.fillRect(0, 0, size, size);
  const {n, density, curves, points} = copula;
  if (mode === 'density') {
    tile.width = tile.height = n;
    const context = tile.getContext('2d'), pixels = context.createImageData(n, n);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      const c = COLORS[Math.round(255 * shade(density[i * n + j]))], k = 4 * ((n - 1 - j) * n + i);
      pixels.data[k] = c[0]; pixels.data[k + 1] = c[1]; pixels.data[k + 2] = c[2]; pixels.data[k + 3] = 255;
    }
    context.putImageData(pixels, 0, 0);
    g.imageSmoothingEnabled = true;
    g.drawImage(tile, 0, 0, size, size);
    g.lineWidth = Math.max(1.6, size / 170); g.lineCap = 'round';
    for (let k = 0; k < curves.length; k += 5) {
      g.strokeStyle = `rgba(23,46,61,${(0.22 + 0.78 * Math.min(1, curves[k + 4])).toFixed(3)})`;
      g.beginPath(); g.moveTo(curves[k] * size, (1 - curves[k + 1]) * size); g.lineTo(curves[k + 2] * size, (1 - curves[k + 3]) * size); g.stroke();
    }
  } else {
    g.fillStyle = 'rgba(23,93,128,.62)';
    const radius = Math.max(1.3, size / 230);
    for (let k = 0; k < points.length; k += 2) { g.beginPath(); g.arc(points[k] * size, (1 - points[k + 1]) * size, radius, 0, 7); g.fill(); }
  }
}
canvas.addEventListener('pointermove', event => {
  if (!copula || copula.missing || event.pointerType === 'touch') return;
  const box = canvas.getBoundingClientRect(), u = clamp((event.clientX - box.left) / box.width, 0, 1), v = clamp(1 - (event.clientY - box.top) / box.height, 0, 1), {n, cdf, density} = copula;
  const c = cdf[Math.round(u * n) * (n + 1) + Math.round(v * n)], d = density[Math.min(n - 1, Math.floor(u * n)) * n + Math.min(n - 1, Math.floor(v * n))];
  tip.replaceChildren(html('strong', {}, `u = ${number(u, 2)}, v = ${number(v, 2)}`), html('span', {}, `C(u, v) ≈ ${number(c, 3)}, and uv = ${number(u * v, 3)}`), html('span', {}, `density ≈ ${number(d, 2)}`));
  showTip(event);
});
canvas.addEventListener('pointerleave', () => { tip.hidden = true; });
for (const button of document.querySelectorAll('[data-mode]')) button.addEventListener('click', () => {
  mode = button.dataset.mode;
  for (const b of document.querySelectorAll('[data-mode]')) b.setAttribute('aria-pressed', b === button);
  $('er-scale').hidden = mode !== 'density';
  drawPicture();
});
new ResizeObserver(drawPicture).observe(canvas);

// ------------------------------------------------------------------ the 23 values
const items = {};
function buildValues() {
  for (const c of COEFFICIENTS) {
    const [lo, hi] = range(c), zero = -lo / (hi - lo) * 100, dot = html('i', {class: 'er-dot'}), text = html('span', {class: 'er-value'});
    const track = html('span', {class: 'er-track', 'aria-hidden': 'true'}, html('i', {class: 'er-origin', style: `left:${zero}%`}), dot);
    const label = html('span', {class: 'er-symbol'}); label.append(symbol(c));
    const item = html('div', {class: 'er-item', title: nameOf(c)}, label, text, track);
    dot.hidden = true;
    items[c] = {item, text, dot, lo, hi};
    $('er-values').append(item);
  }
}
function drawValues() {
  const shown = copula && !copula.missing, a = view.arcs[state.arc], exact = {};
  if (shown && a.attained) { const p = a.at(copula.t); exact[state.x] = p[0]; exact[state.y] = p[1]; }
  const values = shown ? {...copula.values, ...exact} : null;
  for (const c of COEFFICIENTS) {
    const {item, text, dot, lo, hi} = items[c];
    item.classList.toggle('er-chosen', c === state.x || c === state.y);
    text.textContent = values ? c in exact ? number(exact[c]) : number(values[c], 2) : '–';
    dot.hidden = !values;
    if (values) dot.style.left = (values[c] - lo) / (hi - lo) * 100 + '%';
  }
  for (const {x, y, dot, place: at} of dots) {
    dot.setAttribute('visibility', values ? 'visible' : 'hidden');
    if (values) { const [cx, cy] = at([values[x], values[y]]); dot.setAttribute('cx', cx.toFixed(1)); dot.setAttribute('cy', cy.toFixed(1)); }
  }
  // the copula that is shown lies close to a boundary point that is not attained
  if (view.r) {
    const off = shown && !a.attained;
    ghost.setAttribute('visibility', off ? 'visible' : 'hidden');
    if (off) { const [cx, cy] = place([values[state.x], values[state.y]]); ghost.setAttribute('cx', cx); ghost.setAttribute('cy', cy); }
  }
}

// ------------------------------------------------------------------ the formula
function drawFormula() {
  const {r, x, y} = view, title = $('er-title'), box = $('er-formula');
  const heading = html('span'), names = html('span', {class: 'er-names'}, `${capital(nameOf(x))} and ${nameOf(y)}`);
  heading.append('Exact region of ', symbol(x), ' and ', symbol(y));
  title.replaceChildren(heading, names);
  if (!r) { box.replaceChildren(html('p', {class: 'er-source'}, 'This region is left open: the article gives no formula for it.'), definitions([x, y])); return; }
  const row = document.querySelector(`[data-pairs~="${r.pair.join('-')}"]`), parts = [];
  if (r.theorem) {
    const p = html('p', {class: 'er-source'}, html('a', {href: `#theorem-4-${r.theorem}`}, `Theorem 4.${r.theorem}`), ` (${row.closest('[data-theorem]').dataset.theorem}). New, and verified in Lean.`);
    parts.push(p, row.querySelector('.er-display').cloneNode(true));
    const uses = row.dataset.uses.split('|').filter(Boolean);
    if (row.dataset.in) {
      const other = document.querySelector(`[data-pairs~="${row.dataset.in}"]`);
      parts.push(html('p', {class: 'er-with'}, 'with the region'), other.querySelector('.er-display').cloneNode(true));
      uses.push(...other.dataset.uses.split('|').filter(Boolean));
    }
    if (uses.length) {
      const list = html('div', {class: 'er-functions'});
      for (const f of uses) list.append(document.querySelector(`[data-function="${CSS.escape(f)}"]`).cloneNode(true));
      parts.push(html('p', {class: 'er-with'}, 'with'), list);
    }
  } else {
    const cells = row.children, p = html('p', {class: 'er-source'}, 'Known from the literature: ');
    p.append(...[...cells[2].cloneNode(true).childNodes]);
    const bounds = html('div', {class: 'er-known-bounds'});
    bounds.append(...[...cells[1].cloneNode(true).childNodes]);
    parts.push(p, bounds);
  }
  box.replaceChildren(...parts, definitions(r.pair));
}
function definitions(keys) {
  const list = html('div', {class: 'er-definitions'});
  for (const key of keys) { const e = entry(key).cloneNode(true); e.removeAttribute('id'); list.append(e); }
  return list;
}

// ------------------------------------------------------------------ start
$('er-x').addEventListener('change', event => {
  const x = event.target.value, y = x === state.y ? state.x : state.y;
  choose(x, regionOf(x, y) ? y : COEFFICIENTS.find(c => c !== x && regionOf(x, c)));
});
$('er-y').addEventListener('change', event => choose(state.x, event.target.value));
$('er-swap').addEventListener('click', () => choose(state.y, state.x, state.arc, state.t));
window.addEventListener('hashchange', () => { if (recall()) $('explorer').scrollIntoView({block: 'start'}); });
$('explorer').hidden = false;
drawMatrix(); buildValues();
if (!recall()) {
  choose(state.x, state.y, state.arc, state.t);
  // the explorer has pushed down the place in the list of formulas that the address points to
  if (location.hash.length > 1) document.getElementById(decodeURIComponent(location.hash.slice(1)))?.scrollIntoView({behavior: 'instant'});
}
started = true;
document.fonts?.ready.then(drawPicture);
