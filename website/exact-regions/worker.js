// Computes the copulas on the boundaries and their coefficients, away from the thread of the page.
import {coefficients, curves, discretize, image, sample} from './engine.js';
import {REGIONS} from './regions.js';

const byId = new Map(REGIONS.map(r => [r.id, r]));
/** The same sequence every time, so that the points of the sample move with the copula. */
const uniform = seed => () => (seed = seed * 48271 % 2147483647) / 2147483647;

onmessage = ({data: {id, arc, t, fine}}) => {
  const answer = {id, arc, t, fine};
  try {
    const C = byId.get(id).arcs[arc].copula?.(t);
    if (!C) { postMessage({...answer, missing: C === null ? 'small' : 'unknown'}); return; }
    const [n, m, points, rows] = fine ? [256, 1024, 4, 1536] : [128, 256, 1, 768];
    const grid = discretize(C, n, m, points), cdf = new Float32Array((n + 1) ** 2);
    for (let i = 0; i <= n; i++) for (let j = 0; j <= n; j++) cdf[i * (n + 1) + j] = grid.c[i * m / n * (n + 1) + j];
    Object.assign(answer, {
      n, cdf, name: C.name, values: coefficients(C, n, m, points, grid), density: image(grid), curves: curves(C, rows),
      points: Float32Array.from(sample(C, 1000, uniform(2026)).flat()),
    });
    postMessage(answer, [cdf.buffer, answer.density.buffer, answer.curves.buffer, answer.points.buffer]);
  } catch (error) {
    postMessage({...answer, missing: 'error', message: String(error)});
  }
};
