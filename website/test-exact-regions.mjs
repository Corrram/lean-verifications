import test from 'node:test';
import assert from 'node:assert/strict';
import { COEFFICIENTS, coefficients, discretize, range } from './exact-regions/engine.js';
import { REGIONS, fibre, outline, regionOf } from './exact-regions/regions.js';
import { data, renderExactRegions } from './exact-regions/page.mjs';

const pairs = new Map([...data.theorems.flatMap(t => t.rows.flatMap(r => r.pairs.map(p => [p, Number(t.number.split('.')[1])]))), ...data.known.map(k => [k.pair, undefined])]);
/** The distance of a point from a region, measured on its outline. */
function outside(path, x, y) {
  let inside = false, best = Infinity;
  for (let i = 0, j = path.length - 1; i < path.length; j = i++) {
    const [a, b] = path[i], [c, d] = path[j], length = (c - a) ** 2 + (d - b) ** 2;
    if ((b > y) !== (d > y) && x < (c - a) * (y - b) / (d - b) + a) inside = !inside;
    const t = length ? Math.min(1, Math.max(0, ((x - a) * (c - a) + (y - b) * (d - b)) / length)) : 0;
    best = Math.min(best, Math.hypot(x - a - t * (c - a), y - b - t * (d - b)));
  }
  return inside ? 0 : best;
}

test('the explorer and the list of formulas contain the same regions', () => {
  assert.equal(pairs.size, 102);
  assert.equal(REGIONS.length, pairs.size);
  assert.deepEqual(data.coefficients.map(c => c.key).sort(), [...COEFFICIENTS].sort());
  for (const [pair, theorem] of pairs) {
    const region = regionOf(...pair.split('-'));
    assert.ok(region, pair);
    assert.equal(region.theorem, theorem, pair);
    assert.equal(region.pair.join('-'), pair);
  }
});

test('the page has every formula that the explorer copies', () => {
  const { body, description } = renderExactRegions(path => '/' + path);
  assert.match(description, /^The 102 pairs/);
  const listed = [...body.matchAll(/data-pairs="([^"]*)"/g)].flatMap(m => m[1].split(' '));
  assert.deepEqual([...listed].sort(), [...pairs.keys()].sort());
  const functions = new Set([...body.matchAll(/data-function="([^"]*)"/g)].map(m => m[1]));
  for (const [, uses] of body.matchAll(/data-uses="([^"]*)"/g)) for (const f of uses.split('|').filter(Boolean)) assert.ok(functions.has(f), f);
  for (const c of COEFFICIENTS) assert.ok(body.includes(`id="coefficient-${c}"`), c);
  for (const [, id] of body.matchAll(/href="#([^"]+)"/g)) assert.ok(pairs.has(id) || body.includes(`id="${id}"`), id);
});

test('the boundary of every region lies on its outline and in the range of the coefficients', () => {
  for (const r of REGIONS) {
    const path = outline(r, 600), [x0, x1] = range(r.x), [y0, y1] = range(r.y);
    for (const a of r.arcs) for (let i = 0; i <= 20; i++) {
      const [x, y] = a.point(i / 20), where = `${r.id}, ${a.label}, ${i / 20}`;
      assert.ok(x > x0 - 1e-9 && x < x1 + 1e-9 && y > y0 - 1e-9 && y < y1 + 1e-9, where);
      assert.ok(fibre(path, Math.min(x1 - 1e-6, Math.max(x0 + 1e-6, x))).some(([lo, hi]) => y > lo - 0.02 && y < hi + 0.02), where);
    }
  }
});

test('the copulas have uniform margins, lie on the boundary, and respect all other regions', () => {
  const paths = REGIONS.map(r => [r, outline(r, 240)]);
  for (const r of REGIONS) for (const a of r.arcs) for (const t of a.copula ? [0.35, 0.8] : []) {
    const C = a.copula(t), where = `${r.id}, ${a.label}, ${t}`;
    if (!C) continue;                                     // pieces that are too small for a picture
    assert.ok(C.name, where + ': no description');
    const n = 96, grid = discretize(C, n, 4 * n, 2), values = coefficients(C, n, 4 * n, 2, grid);
    for (let j = 0; j <= n; j++) assert.ok(Math.abs(grid.c[4 * n * (n + 1) + j] - j / n) < 0.012, `${where}: margin at ${j / n}`);
    const [x, y] = a.point(t);
    if (a.attained) assert.ok(Math.abs(values[r.x] - x) < 0.04 && Math.abs(values[r.y] - y) < 0.04, `${where}: ${values[r.x]}, ${values[r.y]} instead of ${x}, ${y}`);
    for (const [q, path] of paths) assert.ok(outside(path, values[q.x], values[q.y]) < 0.02, `${where}: impossible values for ${q.id}`);
  }
});
