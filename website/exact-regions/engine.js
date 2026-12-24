// Copulas on a grid and their coefficients.
//
// A copula is given by the conditional distributions of V given U = u:
//
//   C.k(u) = {a: [[place, mass], ...], f: v => mass, s: v => mass}
//
// with the atoms a, the distribution function f of the absolutely continuous part, and the
// distribution function s of a singular part without atoms; a part may be missing. The
// distribution function of V given U = u is then h(u, v) = f(v) + s(v) + sum of the masses
// with a place of at most v. Two properties are optional: C.T is the copula of (V, U), and
// C.R is the maximal correlation, if it is known exactly.

export const COEFFICIENTS = [
  'beta', 'rho', 'tau', 'phi', 'gamma', 'nu', 'eta', 'rhoN', 'arach', 'con',
  'xi', 'omega', 'zeta', 'A', 'chi', 'rhoup', 'xiplus', 'sigma', 'kappa', 'R', 'L', 'H', 'S',
];
const RANGES = {phi: [-0.5, 1], arach: [-0.875, 1]};
const SIGNED = new Set(['beta', 'rho', 'tau', 'phi', 'gamma', 'nu', 'eta', 'rhoN', 'arach', 'con']);
/** The range of a coefficient. */
export const range = c => RANGES[c] ?? (SIGNED.has(c) ? [-1, 1] : [0, 1]);

/** The standard normal quantile function (Acklam's approximation and one step of Halley). */
export function quantile(p) {
  if (p <= 0) return -Infinity;
  if (p >= 1) return Infinity;
  if (p > 0.5) return -quantile(1 - p);
  let x;
  if (p < 0.02425) {
    const q = Math.sqrt(-2 * Math.log(p));
    x = (((((-7.784894002430293e-3 * q - 3.223964580411365e-1) * q - 2.400758277161838) * q - 2.549732539343734) * q + 4.374664141464968) * q + 2.938163982698783) /
      ((((7.784695709041462e-3 * q + 3.224671290700398e-1) * q + 2.445134137142996) * q + 3.754408661907416) * q + 1);
  } else {
    const q = p - 0.5, r = q * q;
    x = (((((-3.969683028665376e1 * r + 2.209460984245205e2) * r - 2.759285104469687e2) * r + 1.383577518672690e2) * r - 3.066479806614716e1) * r + 2.506628277459239) * q /
      (((((-5.447609879822406e1 * r + 1.615858368580409e2) * r - 1.556989798598866e2) * r + 6.680131188771972e1) * r - 1.328068155288572e1) * r + 1);
  }
  const e = normal(x) - p, u = e * Math.sqrt(2 * Math.PI) * Math.exp(x * x / 2);
  return x - u / (1 + x * u / 2);
}

/** The standard normal distribution function. */
export function normal(x) {
  if (x > 0) return 1 - normal(-x);
  if (x < -38) return 0;
  const z = -x;
  if (z < 3) {                                          // series
    let t = z, s = z;
    for (let k = 1; k < 100 && t > 1e-18 * s; k++) { t *= z * z / (2 * k + 1); s += t; }
    return Math.max(0, 0.5 - s * Math.exp(-z * z / 2) / Math.sqrt(2 * Math.PI));
  }
  let c = 0;                                            // continued fraction
  for (let k = 60; k > 0; k--) c = k / (z + c);
  return Math.exp(-z * z / 2) / Math.sqrt(2 * Math.PI) / (z + c);
}
const pdf = x => Number.isFinite(x) ? Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI) : 0;

/** The calibration of the Hellinger correlation, 2/b^2 sqrt(b^4 + sqrt(4 - 3b^4) - 2), in a form without cancellation. */
export const G = b => 2 * Math.sqrt(Math.max(0, 1 - 3 / (2 + Math.sqrt(4 - 3 * b ** 4))));

/**
 * The copula C on a grid with n columns and m rows; n is even and divides m. For a point u in each
 * of the m intervals, h holds the values h(u, j/n), and density the mass of the absolutely
 * continuous part in the cells, divided by their area; mist does so for the singular part without
 * atoms, if there is one. The values of C at the nodes, in c, are computed from `fine` points in
 * each interval.
 */
export function discretize(C, n, m = n, fine = 1) {
  const N = n + 1, h = new Float64Array(m * N), density = new Float64Array(m * n), c = new Float64Array((m + 1) * N);
  let singular = 0, mist = null;
  for (let i = 0; i < m; i++) {
    const row = i * N, sum = row + N;
    for (let j = 0; j < N; j++) c[sum + j] = c[row + j];
    for (let q = 0; q < fine; q++) {
      // the places of the points in their intervals vary, so that the errors for fine shuffles do not add up
      const {a, f, s} = C.k((i + (q + (0.5 + (i * fine + q) * 0.6180339887498949) % 1) / fine) / m), weight = 1 / (m * fine), main = q === fine >> 1;
      if (f) {
        let last = 0;
        for (let j = 0; j <= n; j++) {
          const x = f(j / n);
          c[sum + j] += weight * x;
          if (!main) continue;
          h[row + j] += x;
          if (j) density[i * n + j - 1] = Math.max(0, (x - last) * n);
          last = x;
        }
      }
      if (s) {
        if (main) singular += s(1) / m;
        mist ??= new Float64Array(m * n);
        let last = 0;
        for (let j = 0; j <= n; j++) {
          const x = s(j / n);
          c[sum + j] += weight * x;
          if (!main) continue;
          h[row + j] += x;
          if (j) mist[i * n + j - 1] = (x - last) * n;
          last = x;
        }
      }
      if (a) for (const [v, w] of a) {
        if (!(w > 0)) continue;
        if (main) singular += w / m;
        for (let j = Math.min(n, Math.max(1, Math.ceil(v * n - 1e-9))); j <= n; j++) { c[sum + j] += weight * w; if (main) h[row + j] += w; }
      }
    }
  }
  return {n, m, h, c, density, mist, singular};
}

/** The density of the part without atoms on n x n squares; the entry i * n + j belongs to u = i/n and v = j/n. */
export function image({n, m, density, mist}) {
  const out = new Float32Array(n * n), step = m / n;
  for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) out[Math.floor(i / step) * n + j] += (density[i * n + j] + (mist ? mist[i * n + j] : 0)) / step;
  return out;
}

/**
 * The curves that carry the atoms, as line segments: u, v, u', v', and the mean mass of the atom,
 * one after the other. Curves that are steeper than `steep` are found from the transposed copula.
 */
export function curves(C, m = 1536, steep = 40) {
  const out = [];
  follow(C, m, steep, (u, v, x, y, w) => out.push(u, v, x, y, w));
  if (C.T) follow(C.T, m, 1 / steep, (v, u, y, x, w) => out.push(u, v, x, y, Math.min(1, w * (y - v) / Math.max(1e-9, Math.abs(x - u)))));
  return new Float32Array(out);
}
function follow(C, m, steep, add) {
  const rows = [], most = steep / m, tolerance = 5e-4;
  for (let i = 0; i < m; i++) rows.push((C.k((i + 0.5) / m).a ?? []).filter(([, w]) => w > 1e-6));
  const change = (i, r) => i < 0 || i + 1 >= m || rows[i].length !== rows[i + 1].length ? Infinity : Math.abs(rows[i + 1][r][0] - rows[i][r][0]);
  const count = rows.reduce((x, a) => Math.max(x, a.length), 0);
  for (let r = 0; r < count; r++) {
    let from = -1, lo = 0, hi = 0, mass = 0;             // the segment from the row `from` on, the slopes that it may have, and its mass
    const close = i => { if (i > from) add((from + 0.5) / m, rows[from][r][0], (i + 0.5) / m, rows[i][r][0], mass / (i + 1 - from)); };
    const start = i => { from = i; lo = -Infinity; hi = Infinity; mass = rows[i][r][1]; };
    for (let i = 0; i < m; i++) {
      if (r >= rows[i].length) { from = -1; continue; }
      if (from < 0) start(i);
      const d = change(i, r);
      // a jump is larger than the changes next to it
      if (d > most || d > 0.003 + 1.5 * Math.min(change(i - 1, r), change(i + 1, r))) { close(i); from = -1; continue; }
      for (;;) {
        const [v, w] = rows[from][r], [z, x] = rows[i + 1][r], run = i + 1 - from;
        lo = Math.max(lo, (z - tolerance - v) / run); hi = Math.min(hi, (z + tolerance - v) / run);
        if (from === i || ((z - v) / run >= lo && (z - v) / run <= hi && Math.abs(x - w) <= 0.04)) { mass += x; break; }
        close(i); start(i);
      }
    }
  }
}

/** The 23 coefficients of C, computed on such a grid. The error is of the order 1/n. */
export function coefficients(C, n = 256, m = 4 * n, fine = 4, grid = discretize(C, n, m, fine)) {
  const N = n + 1, {h, c, density, singular} = grid, cells = m * n, step = m / n, r = {};
  const node = (i, j) => c[i * N + j];
  r.beta = 4 * node(m / 2, n / 2) - 1;
  let sum = 0, early = 0, turned = 0, folded = 0, sigma = 0, kappa = 0, diagonal = 0.5, other = 0;
  for (let i = 1; i < m; i++) {
    const u = i / m, row = i * N;
    for (let j = 1; j < n; j++) {
      const v = j / n, x = c[row + j], d = Math.abs(x - u * v);
      sum += x; early += (1 - u) * x; turned += (1 - v) * x; folded += (1 - 2 * u) * (1 - 2 * v) * x;
      sigma += d; if (d > kappa) kappa = d;
    }
    // the upper and the right edge, on which C(u, 1) = u and C(1, v) = v, have half the weight
    sum += u / 2; early += (1 - u) * u / 2; folded -= (1 - 2 * u) * u / 2;
  }
  for (let j = 1; j < n; j++) {
    const v = j / n;
    sum += v / 2; turned += (1 - v) * v / 2; folded -= (1 - 2 * v) * v / 2;
    diagonal += node(j * step, j); other += node(j * step, n - j);
  }
  r.rho = 12 * (sum + 0.25) / cells - 3;
  r.nu = 24 * early / cells - 2;
  r.eta = (r.nu + 24 * turned / cells - 2) / 2;
  r.arach = 180 * (folded + 0.25) / cells - 5;
  r.con = 4 * (r.rho - r.nu);
  r.sigma = 12 * sigma / cells;
  r.kappa = 4 * kappa;
  r.phi = 6 * diagonal / n - 2;
  r.gamma = 4 * (diagonal + other) / n - 2;

  let tau = 0, xi = 0, zeta = 0, A = 0, chi = 0, rhoN = 0;
  const scores = k => Float64Array.from({length: k}, (_, i) => k * (pdf(quantile(i / k)) - pdf(quantile((i + 1) / k))));
  const zu = scores(m), zv = scores(n);
  for (let i = 0; i < m; i++) {
    const row = i * N;
    let s2 = 0, s1 = 0, sa = 0, mean = 0, score = 0, first = 0, last = 0;
    for (let j = 1; j < n; j++) {
      const v = j / n, d = h[row + j] - v, d2 = d * d;
      s2 += d2; s1 += Math.abs(d); mean += d;
      last = d2 / (v * (1 - v)); sa += last;
      if (j === 1) first = last;
    }
    for (let j = 0; j < n; j++) {
      const w = h[row + j + 1] - h[row + j];
      if (w === 0) continue;
      tau += w * (c[row + j] + c[row + j + 1] + c[row + N + j] + c[row + N + j + 1]);
      score += w * zv[j];
    }
    xi += s2; zeta += s1; A += sa + (first + last) / 2; chi += mean * mean / n; rhoN += score * zu[i];
  }
  r.tau = tau / m - 1;
  r.xi = 6 * xi / cells;
  r.zeta = 3 * zeta / cells;
  r.A = A / cells;
  r.chi = 12 * chi / cells;
  r.rhoN = rhoN / m;

  // the other direction: from the transposed copula, or from the derivative of C in v over two cells
  let back = 0;
  if (C.T) {
    const {h: t} = discretize(C.T, n, m);
    for (let i = 0; i < m; i++) for (let j = 1; j < n; j++) back += (t[i * N + j] - j / n) ** 2;
  } else for (let j = 0; j <= n; j++) {
    const lo = Math.max(0, j - 1), hi = Math.min(n, j + 1), w = n / (hi - lo), share = j && j < n ? 1 : 0.5;
    for (let i = 1; i < m; i++) {
      const d = w * (c[i * N + hi] - c[i * N + lo]) - i / m;
      back += share * d * d;
    }
  }
  r.omega = Math.sqrt(Math.max(0, (r.xi + 6 * back / cells) / 2));

  // sorted sections, and the least concave majorant of every section
  let up = 0, plus = 0;
  const column = new Float64Array(m), hull = new Int32Array(m + 1);
  for (let j = 1; j < n; j++) {
    for (let i = 0; i < m; i++) column[i] = h[i * N + j];
    column.sort();
    let s = 0;
    for (let i = 0; i < m; i++) s += (2 * i + 1 - m) * column[i];
    up += 2 * s / (m * m);
    let k = 0;
    hull[0] = 0;
    for (let i = 1; i <= m; i++) {
      while (k > 0) {
        const p = hull[k - 1], q = hull[k];
        if ((node(q, j) - node(p, j)) * (i - q) <= (node(i, j) - node(q, j)) * (q - p) + 1e-15) k--;
        else break;
      }
      hull[++k] = i;
    }
    const v = j / n;
    for (let i = 1; i <= k; i++) {
      const w = hull[i] - hull[i - 1], d = (node(hull[i], j) - node(hull[i - 1], j)) * m / w - v;
      plus += d * d * w;
    }
  }
  r.rhoup = 3 * up / n;
  r.xiplus = 6 * plus / cells;

  // the divergences; a singular part makes the mutual information infinite
  let information = 0, affinity = 0, common = 0;
  for (let k = 0; k < cells; k++) {
    const x = density[k];
    if (x <= 0) continue;
    information += x * Math.log(x); affinity += Math.sqrt(x); common += Math.min(1, x);
  }
  r.L = singular > 1e-9 ? 1 : Math.sqrt(Math.max(0, 1 - Math.exp(-2 * information / cells)));
  r.H = G(Math.min(1, affinity / cells));
  r.S = Math.max(0, 1 - common / cells);
  r.R = C.R ?? maximalCorrelation(grid);
  for (const key of Object.keys(r)) { const [lo, hi] = range(key); r[key] = Math.min(hi, Math.max(lo, r[key])); }
  return r;
}

/** The second singular value of the matrix of the cell masses, by power iteration. */
function maximalCorrelation({n, m, h}) {
  const N = n + 1, a = new Float64Array(m * n), root = new Float64Array(n);
  for (let j = 0; j < n; j++) {
    let s = 0;
    for (let i = 0; i < m; i++) s += h[i * N + j + 1] - h[i * N + j];
    root[j] = Math.sqrt(Math.max(0, s / m));
  }
  const scale = 1 / Math.sqrt(m);
  for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) if (root[j] > 1e-9) a[i * n + j] = scale * (h[i * N + j + 1] - h[i * N + j]) / root[j];
  let x = new Float64Array(n), seed = 7;
  for (let j = 0; j < n; j++) { seed = (seed * 16807) % 2147483647; const v = (j + 0.5) / n - 0.5; x[j] = root[j] * (v + 0.7 * v * v + 0.3 * (seed / 2147483647 - 0.5)); }
  const center = y => {
    let s = 0, q = 0;
    for (let j = 0; j < n; j++) s += y[j] * root[j];
    for (let j = 0; j < n; j++) { y[j] -= s * root[j]; q += y[j] * y[j]; }
    q = Math.sqrt(q);
    if (q > 0) for (let j = 0; j < n; j++) y[j] /= q;
    return q;
  };
  center(x);
  let value = 0;
  for (let round = 0; round < 60; round++) {
    const y = new Float64Array(n);
    for (let i = 0; i < m; i++) {
      let s = 0;
      const row = i * n;
      for (let j = 0; j < n; j++) s += a[row + j] * x[j];
      if (s !== 0) for (let j = 0; j < n; j++) y[j] += s * a[row + j];
    }
    const next = Math.sqrt(center(y));
    x = y;
    if (Math.abs(next - value) < 1e-5 * next) { value = next; break; }
    value = next;
  }
  return Math.min(1, value);
}

/** k points (u, v) with the distribution function C; `random` returns uniform numbers. */
export function sample(C, k, random = Math.random) {
  const points = [];
  for (let i = 0; i < k; i++) {
    const u = (i + random()) / k, {a = [], f, s} = C.k(u);
    let x = random(), v = null;
    for (const [place, w] of a) { if (x < w) { v = place; break; } x -= w; }
    if (v === null && (f || s)) {
      let lo = 0, hi = 1;
      for (let step = 0; step < 40; step++) { const mid = (lo + hi) / 2; if ((f?.(mid) ?? 0) + (s?.(mid) ?? 0) < x) lo = mid; else hi = mid; }
      v = (lo + hi) / 2;
    }
    if (v !== null) points.push([u, v]);
  }
  return points;
}
