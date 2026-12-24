// The 102 exact regions: their boundaries, as printed in the article, and copulas on them.
//
// region(x, y, {...}) describes the set of all pairs (x(C), y(C)):
//   over      the values of the first coefficient, or a function of a parameter on [0, 1]
//   lo, hi    the smallest and the largest value of the second coefficient there
//   gap       [lower end, upper end] of an open interval that is removed
//   arcs      the parts of the boundary, each with a point and, where it is known here, a
//             copula for every parameter in [0, 1]
//   theorem   the number of the theorem (new regions), or
//   source    the keys of the references (known regions)
import {G, quantile, range} from './engine.js';
import * as F from './families.js';

const {M, W, PI, mix, rf, sv, clamp, solve, named, num} = F;
const {sqrt, log, exp, sin, cos, abs, max, min, PI: pi, cbrt, SQRT1_2} = Math;
export const REGIONS = [];
const byPair = new Map();
/** The region of two coefficients, in either order. */
export const regionOf = (a, b) => byPair.get(a + ' ' + b) ?? byPair.get(b + ' ' + a);

// ------------------------------------------------------------------ boundary functions
export const N = r => r <= 0 ? 2 * r + 1 - 0.75 * (1 + r) ** (4 / 3) : 1 - 0.75 * (1 - r) ** (4 / 3);
export const x1 = b => b <= 1 ? b * b / 2 - b ** 3 / 5 : 1 - 1 / b + 3 / (10 * b * b);
export const y1 = b => b <= 1 ? b - 0.3 * b * b : 1 - 1 / (2 * b * b) + 1 / (5 * b ** 3);
export const x2 = b => b <= 1 ? 8 / 105 * b * b * (7 - 3 * b) : b > 1e4 ? 1 :
  8 / 15 * b * b - 8 / 35 * b ** 3 + (183 - 38 * b - 88 * b * b + 48 * b ** 3) / 210 * sqrt(1 - 1 / b) - log(sqrt(b) + sqrt(b - 1)) / (2 * b);
export const y2 = b => b <= 1 ? 4 / 105 * b * (28 - 9 * b) : b > 1e4 ? 1 :
  16 / 15 * b - 12 / 35 * b * b + (29 / (140 * b) + (125 - 188 * b + 72 * b * b) / 210) * sqrt(1 - 1 / b) - log(sqrt(b) + sqrt(b - 1)) / (4 * b * b);
const l = x => x > 0 ? x * log(x) : 0;
export const J = b => (l(1 + b) + l(1 - b)) / 2;
export const K = b => (1 + b) / 2 * l(1 + b) - (1 - b) / 2 * l(1 - b) - b;
const linfoot = information => sqrt(max(0, 1 - exp(-2 * information)));
const halfAffinity = b => G((sqrt(1 + b) + sqrt(1 - b)) / 2);
const Lambda = q => log((1 + sqrt(1 - q)) / sqrt(q));
export const Frho = q => q <= 0 ? 0 : 1 - (1 - 2.5 * q) * sqrt(1 - q) - 1.5 * q * q * Lambda(q);
export const Ftau = q => q <= 0 ? 0 : 1 - (1 - 1.5 * q) * sqrt(1 - q) - 0.5 * q * q * Lambda(q);
export const Fgamma = q => q + 2 / 3 * (1 - (1 - q) ** 1.5 - q ** 1.5);
const L0 = q => (1 - sqrt(1 - q) - 3 * (1 - q) + (1 - q) ** 1.5) / 2;
export const Lnu = q => q <= 12 * Math.SQRT2 - 16 ? (3 + 2 * Math.SQRT2) / 4 * q * q - 1 : L0(q);
export const Leta = q => { const w = sqrt(9 - 8 * q); return q <= (3 * sqrt(5) - 5) / 2 ? q / 32 * (9 + w) * sqrt(18 + 8 * q - 6 * w) - 1 : L0(q); };
export const Lgamma = q => 2 * sqrt(q) + q / 2 - 2;
export const Lphi = q => 3 * sqrt(q) - 0.75 * q - 2;
export const Aplus = q => q <= 0 ? 0 : 1 - (15 - 40 * (1 - q) + 57 * (1 - q) ** 2) * sqrt(1 - q) / 32 + 15 / 32 * q ** 3 * Lambda(q);
export const Aminus = q => q <= 0 ? 0 : -7 / 8 - (105 - 190 * (1 - q) + 57 * (1 - q) ** 2) * sqrt(1 - q) / 32 + 15 / 32 * q * q * (6 + q) * Lambda(q);
export const Fcon = q => {
  const s = sqrt(1 + 16 * q), r = sqrt(1 - q);
  return q <= 0.5 ? Frho(2 * q) : q <= 15 / 16 ? 1 - 27 / 512 * (1 + s) * (s - 3) ** 3 : 1 - 0.5 * (1 + r) * (1 - r) ** 3;
};
export const P = z => z <= 0.25 ? -z : z <= 0.75 ? -0.5 + (0.75 - z) ** 2 : -0.5;
const Gz = z => 2 / 3 * (z - P(z));
export const x3 = s => {
  const k = sqrt(1 - s * s), l1 = 0.75 * log((1 + s) / k), l2 = 0.75 * log(s * (1 + s) / (k * (1 - k)));
  return 0.5 - 0.75 * s + 1.75 * s ** 3 - 1.5 * s ** 5 + (0.5 - 1.25 * s * s + 1.5 * s ** 4) * k + l1 - s ** 4 * (3 - 2 * s * s) * l2;
};
export const y3 = s => {
  const k = sqrt(1 - s * s), l1 = 0.75 * log((1 + s) / k), l2 = 0.75 * log(s * (1 + s) / (k * (1 - k)));
  return 1 - 0.75 * s - 0.25 * s ** 3 + 2.25 * s ** 5 - 2.25 * s ** 7 - (1.5 * s ** 4 - 2.25 * s ** 6) * k + l1 - s ** 6 * (4 - 3 * s * s) * l2;
};
export const x4 = t => t <= 1 ? 1.5 * t * t - 0.8 * t ** 3 : 1 - 3 / (10 * t * t);
export const y4 = t => t <= 1 ? 1.5 * t - 0.6 * t * t : 1 - 1 / (10 * t ** 3);
const Q = t => 4 / 3 - 2 * sqrt(1 - t) + 2 / 3 * (1 - t) ** 1.5;
export const x5 = w => w < SQRT1_2 ? 1 + 4 * w ** 6 - 12 * w * w * sqrt(1 - w * w) * Q(w * w) : w <= 1 ? 6 - 8 * w + 3 * w * w - 1 / (2 * w * w) : 1 / (2 * w);
export const y5 = w => w < SQRT1_2 ? 1 + 2 * Q(w * w) / (w * w * sqrt(1 - w * w)) + 2 * log(1 - w * w) : w <= 1 ? 16 / (3 * w) - 5 - 1 / (6 * w ** 4) + 4 * log(w) : 1 / (6 * w * w);
export const theta = z => 4 * sin(Math.asin(sqrt(z)) / 3) ** 2;
const entropy = t => t > 0 ? t * (1 - log(t)) : 0;
export const X = n => abs(n) <= 0.8 ? 15 / 16 * n * n : 1 - 0.4 * (5 * (1 - abs(n))) ** 0.75;
const s0 = sin(0.5) / (sin(0.5) + cos(0.5));
export const tMax = (cos(0.5) / sin(0.5) - 1) / 3;
export const x7 = t => -5 / 4 - 27 / 4 * t - 57 / 8 * t * t + 0.75 * (2 + 3 * t) * (2 + 9 * t) * s0;
export const y7 = t => t * t * (27 / 4 + 19 / 2 * t - 9 * (2 + 3 * t) * s0);
const mu = p => (cos(p) - sin(p)) / (2 * (1 + p) * sin(p));
export const x8 = p => { const m = mu(p); return 7 / 4 + 6 * m - 3 * p * m - 3 * p * (2 + p) * m * m - 0.75 * (p / sin(p) ** 2 + cos(p) / sin(p)); };
export const y8 = p => { const m = mu(p); return m * m * (3 * p * p + 4 * p ** 3 * m - 6 + 6 * p * cos(p) / sin(p)); };
const delta = w => 1 - 2 * w * w + 2 * w * w * (1 - w * w) * log((1 - w * w) / (w * w));
export const x6 = w => w < SQRT1_2 ? 1 + 4 * w ** 6 - 16 * w * w * sqrt(1 - w * w) * Q(w * w) - 4 * w ** 6 * (1 - w * w) * delta(w) :
  w <= 1 ? 6 - 32 / 3 * w + 6 * w * w - 2 / 3 * w ** 4 - 1 / (3 * w * w) : 1 / (3 * w);
export const y6 = w => w < SQRT1_2 ? 1 + 4 * Q(w * w) / (3 * w * w * sqrt(1 - w * w)) + 2 * log(1 - w * w) - 2 / 3 * w * w * delta(w) :
  w <= 1 ? 32 / (9 * w) - 3 - 4 / 9 * w * w - 1 / (18 * w ** 4) + 4 * log(w) : 1 / (18 * w * w);
export const x9 = t => t / 2 * (1 - (1 / Math.tanh(t) - 1 / t) ** 2);
export const y9 = t => log(2 * t) - t - log(-Math.expm1(-2 * t)) + t / Math.tanh(t) - (t < 300 ? (t / Math.sinh(t)) ** 2 : 0);
export const Srho = d => 6 * d - 8 * d ** 1.5 + 3 * d * d;
export const Sphi = d => d <= 0.5 ? (2 * d) ** 1.5 - 3 * d : -0.5;
export const Sgamma = d => { const w = 2 - sqrt(max(0, 6 * d - 2)); return d <= 3 / 8 ? 4 * d - 4 * sqrt(6) / 3 * d ** 1.5 : 1 - 2 / 9 * w * w + 2 / 27 * w ** 3; };
export const SN = d => { if (d <= 0) return 0; const z = quantile(1 - d / 2); return d + sqrt(2 / pi) * z * exp(-z * z / 2); };
export const A1 = b => 0.25 - 60 * b ** 3 + 150 * b ** 4 - 96 * b ** 5;
export const A2 = b => 0.25 + 60 * b ** 3 * (1 - b) - 96 * (b ** 3 * (1 - b)) ** 1.25;

// ------------------------------------------------------------------ arcs
/** The whole range of a coefficient. */
const all = c => range(c);
const between = (a, b) => t => a + (b - a) * t;
/** A part of the boundary: point(t) and copula(t) for t in [0, 1]. */
const arc = (label, point, copula, more = {}) => ({label, point, copula, attained: true, ...more});
/** The graph of y over the first coefficient. */
const over = (label, [a, b], y, copula, more) => { const x = between(a, b); return arc(label, t => [x(t), y(x(t))], copula && (t => copula(x(t))), more); };
/** A vertical edge at x, on which the second coefficient has the value y. */
const edge = (label, x, [a, b], copula, more) => { const y = between(a, b); return arc(label, t => [x, y(t)], copula && (t => copula(y(t))), more); };
/** A curve with the parameter p. */
const curve = (label, p, point, copula, more) => arc(label, t => point(p(t)), copula && (t => copula(p(t))), more);
const open = note => ({attained: false, note});

function region(x, y, data) {
  const r = {x, y, id: `${x}-${y}`, pair: [x, y], ...data};
  if (byPair.has(`${x} ${y}`)) throw new Error('two regions of ' + r.id);
  REGIONS.push(r);
  byPair.set(`${x} ${y}`, r);
}
/** Copulas with blocks or pieces that are too small for the picture are left out. */
const visible = (size, C) => size < 1 / 160 ? null : C;
const pieces = (weights, build) => weights.length > 32 ? null : build(weights);
const affine = (y, y0, y1) => clamp((y - y0) / (y1 - y0));         // the weight of the second copula in a mixture
const line = (A, B, y0, y1) => y => { const t = affine(y, y0, y1); return mix([1 - t, A], [t, B]); };
const both = t => F.osum(0.5, F.Mt(t), F.Mt(t));                   // M_t on both halves
const apart = t => ({name: `on each of the squares [0, ½] × [½, 1] and [½, 1] × [0, ½]: ${F.Mt(t).name}`, k: u => { const A = F.Mt(t), upper = u < 0.5, k = A.k(upper ? 2 * u : 2 * u - 1), at = upper ? 0.5 : 0; // M_t from each half to the other one
  return {a: k.a?.map(([v, m]) => [at + v / 2, m]), f: k.f && (v => v <= at ? 0 : k.f(min(1, 2 * (v - at))))}; }});
const many = C => F.stack(Array(16).fill(1 / 16), () => C);        // sixteen copies above intervals of length 1/16
const manyT = F.stackT(Array(16).fill(1 / 16));
const few = (a = 1 / 32) => F.osum(a, PI, PI);                     // close to independence, with the maximal correlation one
// rank convexity as Blest's coefficient of a folded copula
const unfoldSv = C => named(C.name && `two mirror images of the following copula side by side, turned upside down: ${C.name}`, F.halfUnfold(sv(C)));
const reflected = arcs => arcs.map(a => ({...a, label: a.label.replace('upper', 'lower'), point: t => { const [x, y] = a.point(t); return [x, -y]; }, copula: a.copula && (t => rf(a.copula(t)))}));
const mirrored = arcs => arcs.map(a => ({...a, label: a.label + ' (left)', point: t => { const [x, y] = a.point(t); return [-x, y]; }, copula: a.copula && (t => rf(a.copula(t)))}));
const elsewhere = part => ({note: `This page has no copulas for this ${part}. They are constructed in the reference given below.`});
const zeroOnly = 'Not attained: only the independence copula has the value zero here. The copula shown is close to this point.';

// Theorem 4.1 ------------------------------------------------------------------ maximal correlation
const strong = {beta: 1, rho: 1, gamma: 1, rhoN: 1, tau: 1};
for (const c of ['beta', 'rho', 'gamma', 'rhoN', 'tau']) {
  const top = c === 'tau' ? r => r * (2 + r) / 3 : r => r;
  region('R', c, {
    theorem: 1, pair: [c, 'R'], over: [0, 1], lo: r => -top(r), hi: top,
    arcs: [
      over('largest value', [0, 1], top, F.Mt),
      edge('R = 1', 1, [-1, 1], m => F.cross((1 + m) / 2)),
      over('smallest value', [0, 1], r => -top(r), F.Wt),
    ],
  });
}
for (const c of ['chi', 'xiplus', 'xi', 'A']) {
  const zero = c === 'chi' || c === 'xiplus';
  const block = a => visible(1 - a, F.osum(a, PI, M));
  const topCopula = {
    chi: x => F.cross((1 + sqrt(x)) / 2),
    A: x => block(solve(a => a <= 0 ? -1 : a >= 1 ? 1 : x + (1 - a) / a * log(1 - a))),
  }[c] ?? (x => x > 0 || c === 'xi' ? block(sqrt(1 - x)) : W);
  region('R', c, {
    theorem: 1, pair: [c, 'R'], over: [0, 1], lo: () => 0, hi: r => r * r, point: !zero && [0, 0],
    arcs: [
      over('largest value', [0, 1], r => r * r, F.Mt),
      edge('R = 1', 1, [zero ? 0 : 0.002, 1], topCopula),
      zero ? over('value zero', [0, 1], () => 0, c === 'chi' ? r => mix([1 - r, PI], [r, F.cross(0.5)]) : F.Wt)
        : over('value zero', [0, 1], () => 0, r => mix([1 - r, PI], [r, few()]), open(zeroOnly)),
    ],
  });
}
for (const c of ['omega', 'kappa']) region('R', c, {
  theorem: 1, pair: [c, 'R'], over: [0, 1], lo: () => 0, hi: r => r, point: [0, 0],
  arcs: [
    over('largest value', [0, 1], r => r, F.Mt),
    edge('R = 1', 1, [0.002, 1], c === 'omega' ? x => visible(1 - sqrt(1 - x * x), F.osum(sqrt(1 - x * x), PI, M)) : x => visible((1 - sqrt(1 - x)) / 2, F.osum((1 - sqrt(1 - x)) / 2, PI, PI))),
    over('value zero', [0, 1], () => 0, r => mix([1 - r, PI], [r, few()]), open(zeroOnly)),
  ],
});
/** Pi on [0, a] and an independent or concentrated part on [a, 1], with the mutual information i. */
const informative = i => {
  if (i > log(2)) return F.osum(0.5, PI, F.band(max(1e-4, exp(2 * (log(2) - i)))));
  const a = solve(a => (a <= 0 ? 0 : -l(a) - l(1 - a)) - i, 0, 0.5);
  return visible(a, F.osum(a, PI, PI));
};
for (const c of ['L', 'H', 'S']) region('R', c, {
  theorem: 1, pair: [c, 'R'], over: [0, 1], lo: () => 0, hi: () => 1, point: [0, 0],
  arcs: [
    over('value one', [0, 1], () => 1, F.digits),
    edge('R = 1', 1, [0.01, 1], c === 'L' ? x => x >= 1 ? M : informative(-0.5 * log(1 - x * x))
      : c === 'S' ? x => visible(1 - sqrt(1 - x), F.osum(sqrt(1 - x), PI, M)) : x => (a => visible(1 - a, F.osum(a, PI, M)))(solve(b => x - G(b)) ** (2 / 3))),
    over('value zero', [0, 1], () => 0, r => mix([1 - r, PI], [r, few(1 / 64)]), open(zeroOnly)),
    edge('R = 0', 0, [0, 1], undefined, open('Not attained: the maximal correlation vanishes only for the independence copula. Copulas come arbitrarily close if every binary digit of V depends only weakly on the same digit of U.')),
  ],
});

// Theorem 4.2 ------------------------------------------------------------------ Blomqvist's beta
const center = b => (1 + b) / 4;
const local = {upper: b => F.upperAt(0.5, 0.5, center(b)), lower: b => F.lowerAt(0.5, 0.5, center(b))};
const nuBeta = b => 1 - 3 / 16 * (1 - b) ** 3;
const sides = (y, right, left = y => rf(right(y)), yLeft = y) => [edge('β = 1', 1, y, right), edge('β = −1', -1, yLeft, left)];
const betaDependence = {                                           // the smallest value, its copula, and the edges
  zeta: [b => 0.75 * b * b, F.tent, z => z < 0.75 + 1e-9 ? F.tent(1) : both(2 * z - 1)],
  rhoup: [b => 0.75 * b * b, F.tent, z => both(4 * z - 3)],
  chi: [b => 3 / 16 * max(0, (1 + abs(b)) ** 2 - 2) ** 2, F.betaChi, x => both(sqrt(max(0, 4 * x - 3)))],
  A: [b => K(abs(b)), F.tent, a => both(sqrt(max(0, (a + 1 - 2 * log(2)) / (2 - 2 * log(2)))))],
  L: [b => linfoot(J(abs(b))), F.quarters, x => x >= 1 ? M : F.osum(0.5, F.band(min(1, 2 * sqrt(1 - x * x))), F.band(min(1, 2 * sqrt(1 - x * x))))],
  H: [halfAffinity, F.quarters, x => both(1 - 2 * solve(b => x - G(b)) ** 2)],
  S: [b => abs(b) / 2, F.quarters, x => both(x)],
};
region('beta', 'nu', {
  theorem: 2, over: [-1, 1], lo: b => -nuBeta(-b), hi: nuBeta,
  arcs: [over('upper boundary', [-1, 1], nuBeta, local.upper), over('lower boundary', [-1, 1], b => -nuBeta(-b), local.lower),
    edge('β = 1', 1, [0.5, 1], line(local.lower(1), M, 0.5, 1)), edge('β = −1', -1, [-1, -0.5], line(W, local.upper(-1), -1, -0.5))],
});
for (const [c, [lo, copula, right]] of Object.entries(betaDependence)) region('beta', c, {
  theorem: 2, over: [-1, 1], lo, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], lo, copula), over('upper boundary', [-1, 1], () => 1, local.upper), ...sides([lo(1), 1], right)],
});
const plusBeta = b => 1 - 0.75 * (1 - log(2)) * (1 - b) ** 2, plusMin = 3 * log(2) - 2;
const apartPlus = x => apart((1 + sqrt(clamp(x / plusMin))) / 2);  // C(1/2, 1/2) = 0 and the monotone part x
region('beta', 'xiplus', {
  theorem: 2, over: [-1, 1], lo: b => max(b, 0) ** 3 / 2, hi: plusBeta,
  arcs: [over('upper boundary', [-1, 1], plusBeta, local.upper), over('lower boundary', [-1, 1], b => max(b, 0) ** 3 / 2, local.lower),
    edge('β = 1', 1, [0.5, 1], x => both(sqrt(max(0, 2 * x - 1)))), edge('β = −1', -1, [0, plusMin], apartPlus)],
});
region('beta', 'arach', {
  theorem: 2, over: [-1, 1], lo: () => -7 / 8, hi: () => 1,
  arcs: [over('upper boundary', [-1, 1], () => 1, b => F.cross((1 + b) / 2)), over('lower boundary', [-1, 1], () => -7 / 8, b => F.halves((1 + b) / 2)),
    ...sides([-7 / 8, 1], line(F.halves(1), M, -7 / 8, 1), line(F.halves(0), W, -7 / 8, 1))],
});
const foldBeta = b => b >= 0 ? F.fold(0.5, b / 2) : F.flip(F.fold(0.5, -b / 2));
region('beta', 'con', {
  theorem: 2, over: [-1, 1], lo: b => -1 + abs(b) ** 3 / 2, hi: b => 1 - abs(b) ** 3 / 2,
  arcs: [over('upper boundary', [-1, 1], b => 1 - abs(b) ** 3 / 2, foldBeta), over('lower boundary', [-1, 1], b => -1 + abs(b) ** 3 / 2, b => rf(foldBeta(-b))),
    ...sides([-0.5, 0.5], line(rf(foldBeta(-1)), foldBeta(1), -0.5, 0.5), line(rf(foldBeta(1)), foldBeta(-1), -0.5, 0.5))],
});

// Theorem 4.3 ------------------------------------------------------------------ uniform distance and concordance
const down = q => q <= 0 ? PI : q >= 1 ? W : named(`the smallest copula whose uniform distance to Π is at most ${num(q)}`, rf(F.ball(q)));
const point = (x, y, c) => F.lowerAt(x, y, c);                     // the smallest copula with a given value at a point
const inner = {
  beta: q => { const x = (1 - sqrt(1 - q)) / 2; return point(x, x, x); },
  rho: q => { const s = sqrt(q) / 2; return point(s, 1 - s, s); },
  nu: q => cornered(q, sqrt(q / (16 + 12 * Math.SQRT2))),
  eta: q => cornered(q, (3 - sqrt(9 - 8 * q)) / 4),
};
/** The smallest copula with the value T at (1 - c, T), where T - c = t and T + c = sqrt(t^2 + q). */
function cornered(q, best) {
  const t = min(best, sqrt(1 - q)), s = sqrt(t * t + q), T = (s + t) / 2, c = (s - t) / 2;
  return point(1 - c, T, T);
}
const lowerEnd = q => { const s = sqrt(q) / 2; return F.upperAt(1 - s, 1 - s, 1 - 2 * s); };
const signed = {                                                   // outer bound, inner bound, the values from which on there is a gap, inner copula
  beta: [q => q, q => 1 - 2 * sqrt(1 - q), 0.75, inner.beta],
  rho: [Frho, q => 1.5 * q ** 1.5 - 1, (2 / 3) ** (2 / 3), inner.rho],
  nu: [Frho, Lnu, 2 * (Math.SQRT2 - 1), inner.nu],
  gamma: [Fgamma, Lgamma, 12 - 8 * Math.SQRT2, inner.rho],
};
for (const [c, [outer, inside, start, copula]] of Object.entries(signed)) region('kappa', c, {
  theorem: 3, over: [0, 1], lo: q => -outer(q), hi: outer, gap: [q => -inside(q), inside], gapFrom: start, point: c !== 'beta' && [0, 0],
  arcs: [over('upper boundary', [0, 1], outer, F.ball), over('upper end of the gap', [start, 1], inside, copula),
    over('lower end of the gap', [start, 1], q => -inside(q), q => rf(copula(q))), over('lower boundary', [0, 1], q => -outer(q), down),
    ...inside(1) < 1 ? [edge('κ = 1, above the gap', 1, [inside(1), 1], line(copula(1), M, inside(1), 1)), edge('κ = 1, below the gap', 1, [-1, -inside(1)], line(W, rf(copula(1)), -1, -inside(1)))] : []],
});
const halfTau = m => { const C = F.cross((1 + m) / 2); return F.osum(0.5, C, C); };
region('kappa', 'tau', {
  theorem: 3, over: [0, 1], lo: q => -Ftau(q), hi: Ftau, point: [0, 0],
  arcs: [over('upper boundary', [0, 1], Ftau, F.ball), over('lower boundary', [0, 1], q => -Ftau(q), down),
    edge('κ = 1', 1, [-1, 1], t => t >= 0 ? halfTau(2 * t - 1) : rf(halfTau(-2 * t - 1)))],
});
const etaStart = solve(q => Leta(q) - 1 + 1.5 * q * q, 0.5, 1), phiStart = 12 - 8 * Math.SQRT2;
region('kappa', 'eta', {
  theorem: 3, over: [0, 1], lo: q => -Frho(q), hi: Frho, gap: [q => 1 - 1.5 * q * q, Leta], gapFrom: etaStart, point: [0, 0],
  arcs: [over('upper boundary', [0, 1], Frho, F.ball), over('upper end of the gap', [etaStart, 1], Leta, inner.eta),
    over('lower end of the gap', [etaStart, 1], q => 1 - 1.5 * q * q, lowerEnd), over('lower boundary', [0, 1], q => -Frho(q), down),
    edge('κ = 1, above the gap', 1, [0.5, 1], line(inner.eta(1), M, 0.5, 1)), edge('κ = 1, below the gap', 1, [-1, -0.5], line(W, lowerEnd(1), -1, -0.5))],
});
region('kappa', 'phi', {
  theorem: 3, over: [0, 1], lo: q => q ** 1.5 - 1.5 * q, hi: q => 1 - (1 - q) ** 1.5, gap: [q => 1 - 1.5 * q, Lphi], gapFrom: phiStart,
  arcs: [over('upper boundary', [0, 1], q => 1 - (1 - q) ** 1.5, F.ball), over('upper end of the gap', [phiStart, 1], Lphi, inner.rho),
    over('lower end of the gap', [phiStart, 1], q => 1 - 1.5 * q, lowerEnd), over('lower boundary', [0, 1], q => q ** 1.5 - 1.5 * q, down),
    edge('κ = 1', 1, [0.25, 1], line(inner.rho(1), M, 0.25, 1))],
});

// Theorem 4.4 ------------------------------------------------------------------ uniform distance and dependence
const scaled = c => ({                                             // a copula close to Pi in the uniform distance, with the value y
  L: y => y >= 1 ? many(M) : many(F.band(sqrt(1 - y * y))), H: y => mix([1 - (1 - solve(b => y - G(b)) ** 2), PI], [1 - solve(b => y - G(b)) ** 2, many(M)]),
  zeta: y => mix([1 - y, PI], [y, many(M)]), rhoup: y => mix([1 - y, PI], [y, many(M)]), S: y => mix([1 - y, PI], [y, many(M)]),
}[c] ?? (y => mix([1 - sqrt(y), PI], [sqrt(y), many(M)])));
const kappaDependence = {
  xi: [q => q ** 3 / 2, F.tent, x => both(sqrt(max(0, 2 * x - 1)))],
  zeta: [q => 0.75 * q * q, F.tent, betaDependence.zeta[2]],
  rhoup: [q => 0.75 * q * q, F.tent, betaDependence.rhoup[2]],
  chi: [q => 3 * max(q - 0.5, 0) ** 2, F.kappaChi, betaDependence.chi[2]],
  A: [K, F.tent, betaDependence.A[2]],
  L: [q => linfoot(J(q)), F.quarters, betaDependence.L[2]],
  H: [halfAffinity, F.quarters, betaDependence.H[2]],
  S: [q => q / 2, F.quarters, betaDependence.S[2]],
};
for (const [c, [lo, copula, right]] of Object.entries(kappaDependence)) region('kappa', c, {
  theorem: 4, over: [0, 1], lo, hi: () => 1, point: [0, 0],
  arcs: [over('lower boundary', [0, 1], lo, copula), over('upper boundary', [0.004, 1], () => 1, q => pieces(F.weightsMax(q), F.stackM)),
    edge('κ = 1', 1, [lo(1), 1], right), edge('κ = 0', 0, [0, 1], scaled(c), open(zeroOnly))],
});
const plusGap = solve(q => q ** 3 / 2 - 1 + 3 * (1 - log(2)) * q, 0.5, 1);
region('kappa', 'xiplus', {
  theorem: 4, over: [0, 1], lo: () => 0, hi: q => 1 - (1 - q) ** 1.5, gap: [q => 1 - 3 * (1 - log(2)) * q, q => q ** 3 / 2], gapFrom: plusGap,
  arcs: [over('upper boundary', [0, 1], q => 1 - (1 - q) ** 1.5, F.ball), over('upper end of the gap', [plusGap, 1], q => q ** 3 / 2, F.tent),
    over('lower end of the gap', [plusGap, 1], q => 1 - 3 * (1 - log(2)) * q, q => { const s = sqrt(q) / 2; return F.upperAt(s, s, 0); }),
    over('lower boundary', [0, 1], () => 0, down), edge('κ = 1, above the gap', 1, [0.5, 1], kappaDependence.xi[2]), edge('κ = 1, below the gap', 1, [0, plusMin], apartPlus)],
});

// Theorem 4.5 ------------------------------------------------------------------ uniform distance, arachnitude, rank convexity
region('kappa', 'arach', {
  theorem: 5, over: [0, 1], lo: q => Aminus(min(1, 4 * q)), hi: q => Aplus(min(1, 4 * q)), point: [0, 0],
  arcs: [over('upper boundary', [0, 1], q => Aplus(min(1, 4 * q)), q => q <= 0.25 ? F.unfold(F.ball(4 * q)) : F.cross(sqrt(q))),
    over('lower boundary', [0, 1], q => Aminus(min(1, 4 * q)), q => q <= 0.25 ? F.unfold(down(4 * q)) : F.halves((1 + q) / 2)),
    edge('κ = 1', 1, [-7 / 8, 1], line(F.halves(1), M, -7 / 8, 1))],
});
const foldKappa = q => {
  if (q <= 0.5) return F.halfUnfold(F.ball(2 * q));
  const y = q <= 15 / 16 ? (1 + sqrt(1 + 16 * q)) / 8 : (1 + sqrt(1 - q)) / 2;
  return F.fold(y, q / (2 * y) + y - 1);
};
region('kappa', 'con', {
  theorem: 5, over: [0, 1], lo: q => -Fcon(q), hi: Fcon, point: [0, 0],
  arcs: [over('upper boundary', [0, 1], Fcon, foldKappa), over('lower boundary', [0, 1], q => -Fcon(q), q => rf(foldKappa(q))),
    edge('κ = 1', 1, [-0.5, 0.5], line(sv(F.fold(0.5, 0.5)), F.fold(0.5, 0.5), -0.5, 0.5))],
});

// Theorem 4.6 ------------------------------------------------------------------ Trutschnig's coefficient and concordance
const shuffles = {                                                 // the shuffle S_s with a given value
  rho: r => F.Ss(cbrt((1 - r) / 2)), nu: n => F.Ss(((1 - n) / 2) ** 0.25), phi: p => F.Ss(sqrt(2 / 3 * (1 - p))),
  gamma: g => F.Ss(g >= 0.75 ? sqrt(1 - g) : (2 + sqrt(4 - 5 * g)) / 5), xiplus: x => F.Ss(sqrt(1 - x)),
};
const two = z => 2 * z - z * z;
const functional = 'complete dependence';
region('zeta', 'rho', {
  theorem: 6, over: [0, 1], lo: z => -two(z), hi: two,
  arcs: [over('upper boundary', [0, 1], two, F.Gt), over('lower boundary', [0, 1], z => -two(z), z => rf(F.Gt(z))), edge(functional, 1, [-1, 1], shuffles.rho)],
});
region('zeta', 'sigma', {
  theorem: 6, over: [0, 1], lo: () => 0, hi: two, point: [0, 0],
  arcs: [over('upper boundary', [0, 1], two, F.Gt), over('value zero', [0, 1], () => 0, z => many(F.Gt(z)), open(zeroOnly)),
    edge(functional, 1, [0.004, 1], y => pieces(F.weights(2, y), F.stackM))],
});
region('zeta', 'phi', {
  theorem: 6, over: [0, 1], lo: P, hi: z => z,
  arcs: [over('upper boundary', [0, 1], z => z, F.Gt), over('lower boundary', [0, 1], P, F.zetaPhi), edge(functional, 1, [-0.5, 1], shuffles.phi)],
});
region('zeta', 'gamma', {
  theorem: 6, over: [0, 1], lo: z => -Gz(z), hi: Gz,
  arcs: [over('upper boundary', [0, 1], Gz, F.zetaGamma), over('lower boundary', [0, 1], z => -Gz(z), z => rf(F.zetaGamma(z))), edge(functional, 1, [-1, 1], shuffles.gamma)],
});
region('zeta', 'xiplus', {
  theorem: 6, over: [0, 1], lo: () => 0, hi: z => z,
  arcs: [over('upper boundary', [0, 1], z => z, F.Gt), over('lower boundary', [0, 1], () => 0, F.Wt), edge(functional, 1, [0, 1], shuffles.xiplus)],
});

// Theorem 4.7 ------------------------------------------------------------------ Trutschnig's coefficient, Blest's coefficient, rank convexity
const fromZero = t => 1 - 1e-4 - (1 - 2e-4) * t;                    // s from 1 to 0: from (0, 0) to (1, 1)
for (const [c, map] of [['nu', C => C], ['con', unfoldSv]]) {
  const up = curve('upper boundary', fromZero, s => [x3(s), y3(s)], s => map(F.zetaNu(s)));
  region('zeta', c, {
    theorem: 7, over: t => x3(fromZero(t)), lo: t => -y3(fromZero(t)), hi: t => y3(fromZero(t)), corners: [[0, 0, 0], [1, -1, 1]],
    arcs: [up, ...reflected([up]), edge(functional, 1, [-1, 1], n => map(shuffles.nu(n)))],
  });
}

// Theorem 4.8 ------------------------------------------------------------------ Trutschnig's and Chatterjee's coefficients
const ray = t => t < 0.5 ? 2 * t : 1 / max(1e-4, 2 - 2 * t);        // [0, 1] onto [0, infinity]
region('xi', 'zeta', {
  theorem: 8, over: t => x4(ray(t)), lo: t => x4(ray(t)), hi: t => y4(ray(t)), corners: [[1, 1, 1]],
  arcs: [over('lower boundary', [0, 1], x => x, F.Gt), curve('upper boundary', ray, t => [x4(t), y4(t)], t => t < 1e-3 ? PI : F.xiZeta(t))],
});
region('zeta', 'omega', {
  theorem: 8, over: t => y4(ray(t)), lo: t => sqrt(x4(ray(t)) / 2), hi: t => sqrt((1 + y4(ray(t))) / 2), corners: [[1, SQRT1_2, 1]], point: [0, 0],
  arcs: [
    curve('lower boundary', ray, t => [y4(t), sqrt(x4(t) / 2)], t => t < 1e-3 ? PI : many(F.xiZeta(t)), open('Not attained, but approached by stacks of many copies of an extremal copula. The copula shown has sixteen copies.')),
    over('upper boundary', [0, 1], z => sqrt((1 + z) / 2), undefined, open('Not attained, but approached by copulas for which U is a function of V.')),
    edge(functional, 1, [0.7075, 1], w => pieces(F.weights(3, 2 * w * w - 1), F.stackM)),
  ],
});

// Theorem 4.9 ------------------------------------------------------------------ Trutschnig's coefficient and integrated R^2
const wide = t => t < 0.5 ? 1 / max(1e-3, 2 * t) : 1 - 0.98 * (2 * t - 1);  // w from infinity to 0.02: from (0, 0) to (1, 1)
region('zeta', 'A', {
  theorem: 9, over: t => x5(wide(t)), lo: t => y5(wide(t)), hi: t => entropy(theta(clamp(x5(wide(t))))), corners: [[0, 0, 0], [1, 1, 1]],
  arcs: [curve('lower boundary', wide, w => [x5(w), y5(w)], F.zetaA),
    curve('upper boundary', t => t, t => [t * (3 - t) ** 2 / 4, entropy(t)], t => t <= 0 ? PI : F.zetaAUpper(t))],
});

// Theorem 4.10 ----------------------------------------------------------------- Chatterjee's rank correlation
const steep = t => t < 0.5 ? 2 * t : 1 / max(1e-3, 2 - 2 * t);      // the slope b from 0 to infinity
region('xi', 'omega', {
  theorem: 10, over: [0, 1], lo: x => sqrt(x / 2), hi: x => sqrt((1 + x) / 2), point: [0, 0],
  arcs: [over('upper boundary', [0.001, 1], x => sqrt((1 + x) / 2), x => pieces(F.weights(3, x), F.stackT)),
    over('lower boundary', [0, 1], x => sqrt(x / 2), x => many(F.Mt(sqrt(x))), open('Not attained, but approached by stacks of many copies of a copula. The copula shown has sixteen copies.')),
    edge(functional, 1, [0.7075, 1], w => pieces(F.weights(3, 2 * w * w - 1), F.stackM)),
    edge('ξ = 0', 0, [0, SQRT1_2], undefined, open('Not attained: Chatterjee’s rank correlation vanishes only for the independence copula.'))],
});
region('xi', 'sigma', {
  theorem: 10, over: t => x1(steep(t)), lo: () => 0, hi: t => y1(steep(t)), corners: [[1, 0, 1]], point: [0, 0],
  arcs: [curve('upper boundary', steep, b => [x1(b), y1(b)], b => b <= 0 ? PI : F.xiRho(b)),
    over('value zero', [0, 1], () => 0, x => many(F.Mt(sqrt(x))), open(zeroOnly)), edge(functional, 1, [0.004, 1], y => pieces(F.weights(2, y), F.stackM))],
});
region('xi', 'xiplus', {
  theorem: 10, over: [0, 1], lo: () => 0, hi: x => x,
  arcs: [over('upper boundary', [0, 1], x => x, x => F.Mt(sqrt(x))), over('lower boundary', [0, 1], () => 0, x => F.Wt(sqrt(x))), edge(functional, 1, [0, 1], shuffles.xiplus)],
});
const xiNuArc = map => curve('upper boundary', steep, b => [x2(b), y2(b)], b => b <= 0 ? PI : map(F.xiNu(b)));
region('xi', 'con', {
  theorem: 10, over: t => x2(steep(t)), lo: t => -y2(steep(t)), hi: t => y2(steep(t)), corners: [[1, -1, 1]],
  arcs: [xiNuArc(unfoldSv), ...reflected([xiNuArc(unfoldSv)]), edge(functional, 1, [-1, 1], n => unfoldSv(shuffles.nu(n)))],
});

// Theorem 4.11 ----------------------------------------------------------------- copula correlation ratio
region('rho', 'chi', {
  theorem: 11, over: [-1, 1], lo: r => r * r, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], r => r * r, r => r >= 0 ? F.Mt(r) : F.Wt(-r)), over('upper boundary', [-1, 1], () => 1, shuffles.rho)],
});
for (const [c, map] of [['nu', C => C], ['con', unfoldSv]]) region(c, 'chi', {
  theorem: 11, over: [-1, 1], lo: X, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], X, n => map(F.nuChi(n))), over('upper boundary', [-1, 1], () => 1, n => map(shuffles.nu(n)))],
});
region('arach', 'chi', {
  theorem: 11, over: [-7 / 8, 1], lo: () => 0, hi: () => 1,
  arcs: [over('upper boundary', [-7 / 8, 1], () => 1, a => F.Zs(solve(s => 60 * (1 - s) ** 2 * s ** 3 - 1 + a, 0, 0.5))),
    over('lower boundary', [-7 / 8, 1], () => 0, a => F.unfold(line(W, M, -7 / 8, 1)(a))),
    edge('arachnitude one', 1, [0, 1], x => F.cross((1 + sqrt(x)) / 2)), edge('smallest arachnitude', -7 / 8, [0, 1], x => F.halves((1 + sqrt(x)) / 2))],
});
const leftA = t => (1 - 2 * s0 + t * (1 - 3 * s0)) / 2;
region('phi', 'chi', {
  theorem: 11, hi: () => 1,
  over: t => t < 0.35 ? x8(0.5 * max(t, 1e-5) / 0.35) : t < 0.5 ? x7(tMax * (0.5 - t) / 0.15) : t < 0.65 ? between(x7(0), 0.25)((t - 0.5) / 0.15) : 1 - 3 * ((1 - t) / 0.7) ** 2,
  lo: t => t < 0.35 ? y8(0.5 * max(t, 1e-5) / 0.35) : t < 0.5 ? y7(tMax * (0.5 - t) / 0.15) : t < 0.65 ? 0 : (1 - 2 * (1 - t) / 0.7) ** 2 * (1 + 4 * (1 - t) / 0.7),
  arcs: [
    curve('curve of x₈ and y₈', between(0.002, 0.5), p => [x8(p), y8(p)], p => F.phiChiLeft(mu(p), p, p * mu(p))),
    curve('curve of x₇ and y₇', between(tMax, 0), t => [x7(t), y7(t)], t => F.phiChiLeft(t, 0.5, leftA(t))),
    over('χ = 0', [x7(0), 0.25], () => 0, line(F.phiChiLeft(0, 0.5, leftA(0)), F.cross(0.5), x7(0), 0.25)),
    curve('algebraic arc', between(0.5, 0), a => [1 - 3 * a * a, (1 - 2 * a) ** 2 * (1 + 4 * a)], F.phiChiRight),
    over('upper boundary', [-0.5, 1], () => 1, shuffles.phi),
    edge('φ = −½', -0.5, [0.75, 1], x => { const t = sqrt(max(0, 4 * x - 3)); return mix([1 - t, F.quarters(-1)], [t, W]); }),
  ],
});

// Theorem 4.12 ----------------------------------------------------------------- integrated R^2
const rhoAArc = curve('lower boundary', wide, w => [x6(w), y6(w)], F.rhoA);
region('sigma', 'A', {
  theorem: 12, over: t => x6(wide(t)), lo: t => y6(wide(t)), hi: () => 1, corners: [[0, 0, 1], [1, 1, 1]], point: [0, 0],
  arcs: [rhoAArc, over('upper boundary', [0.004, 1], () => 1, y => pieces(F.weights(2, y), F.stackM)),
    edge('σ = 0', 0, [0, 1], a => many(F.Mt(sqrt(a))), open(zeroOnly))],
});
region('rho', 'A', {
  theorem: 12, over: t => t < 0.5 ? -x6(wide(1 - 2 * t)) : x6(wide(2 * t - 1)), lo: t => t < 0.5 ? y6(wide(1 - 2 * t)) : y6(wide(2 * t - 1)), hi: () => 1, corners: [[-1, 1, 1], [1, 1, 1]],
  arcs: [rhoAArc, ...mirrored([rhoAArc]), over('upper boundary', [-1, 1], () => 1, shuffles.rho)],
});

// Theorem 4.13 ----------------------------------------------------------------- divergence coefficients
const tight = t => 1 - t;                                            // the affinity b from 1 to 0
region('S', 'H', {
  theorem: 13, over: [0, 1], lo: d => G(sqrt(1 - d * d)), hi: d => G(1 - d),
  arcs: [over('lower boundary', [0, 1], d => G(sqrt(1 - d * d)), d => d >= 1 ? M : F.circular([[(1 - d) / 2, (1 + d) / (1 - d)], [(1 + d) / 2, (1 - d) / (1 + d)]])),
    over('upper boundary', [0, 1], d => G(1 - d), d => F.circular([[1 - d, 1], [d, 0]], d))],
});
region('H', 'L', {
  theorem: 13, over: t => G(tight(t)), lo: t => sqrt(1 - tight(t) ** 4), hi: () => 1, corners: [[1, 1, 1]], point: [0, 0],
  arcs: [curve('lower boundary', tight, b => [G(b), sqrt(1 - b ** 4)], b => b < 1e-3 ? M : F.band(b * b)),
    curve('upper boundary', between(0.999, 0), b => [G(b), 1], b => mix([b * b, PI], [1 - b * b, M]))],
});
const heavy = t => t < 0.5 ? max(1e-3, 6 * t) : 3 / max(1e-3, 2 - 2 * t);
region('S', 'L', {
  theorem: 13, over: t => x9(heavy(t)), lo: t => linfoot(y9(heavy(t))), hi: () => 1, corners: [[0, 0, 1], [1, 1, 1]], point: [0, 0],
  arcs: [curve('lower boundary', heavy, t => [x9(t), linfoot(y9(t))], t => { const d = x9(t), q = 1 / (2 * t) - 1 / Math.expm1(2 * t); return F.circular([[q, (q + d) / q], [1 - q, max(0, 1 - q - d) / (1 - q)]]); }),
    over('upper boundary', [0.002, 1], () => 1, d => mix([1 - d, PI], [d, M]))],
});

// Theorem 4.14 ----------------------------------------------------------------- Silvey's coefficient and normal scores
const singular = 'singular copulas';
for (const [c, top, copula] of [['rho', Srho, F.silveyRho], ['gamma', Sgamma, F.silveyGamma], ['rhoN', SN, F.silveyNormal]]) region('S', c, {
  theorem: 14, over: [0, 1], lo: d => -top(d), hi: top, point: c === 'rhoN' && [0, 0],
  arcs: [over('upper boundary', [0, 1], top, d => d <= 0 ? PI : copula(d)), over('lower boundary', [0, 1], d => -top(d), d => d <= 0 ? PI : rf(copula(d))), edge(singular, 1, [-1, 1], m => F.cross((1 + m) / 2))],
});
for (const [c, low, right] of [['sigma', many(M), F.stackM], ['rhoup', manyT, F.stackT]]) region('S', c, {
  theorem: 14, over: [0, 1], lo: () => 0, hi: Srho, point: [0, 0],
  arcs: [over('upper boundary', [0, 1], Srho, F.silveyRho), over('value zero', [0, 1], () => 0, d => mix([1 - d, PI], [d, low]), open(zeroOnly)),
    edge(singular, 1, [0.004, 1], y => pieces(F.weights(2, y), right))],
});
region('S', 'phi', {
  theorem: 14, over: [0, 1], lo: Sphi, hi: d => 3 * d - 2 * d ** 1.5,
  arcs: [over('upper boundary', [0, 1], d => 3 * d - 2 * d ** 1.5, F.silveyRho), over('lower boundary', [0, 1], Sphi, F.silveyPhi), edge(singular, 1, [-0.5, 1], p => F.cross((1 + 2 * p) / 3))],
});
region('rhoN', 'L', {
  theorem: 14, over: [-1, 1], lo: abs, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], abs, r => r >= 1 ? M : r <= -1 ? W : F.gaussian(r)), over('upper boundary', [-1, 1], () => 1, r => F.cross((1 + r) / 2))],
});

// Theorem 4.15 ----------------------------------------------------------------- rearranged Spearman coefficient
region('rho', 'rhoup', {
  theorem: 15, over: [-1, 1], lo: abs, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], abs, r => r >= 0 ? F.Mt(r) : F.Wt(-r)), over('upper boundary', [-1, 1], () => 1, shuffles.rho)],
});
const blocks = t => pieces(F.weights(2, max(t, 0.002)), F.stackT);
region('tau', 'rhoup', {
  theorem: 15, over: [-1, 1], lo: abs, hi: () => 1,
  arcs: [over('lower boundary', [-1, 1], abs, t => t === 0 ? PI : t > 0 ? blocks(t) : (C => C && rf(C))(blocks(-t))), over('upper boundary', [-1, 1], () => 1, t => F.Ss(sqrt((1 - t) / 2)))],
});
const upNu = y => 1 - (1 - y) ** (4 / 3), start = y => F.osum(1 - cbrt(1 - y), M, PI);
for (const [c, map] of [['nu', C => C], ['con', unfoldSv]]) region('rhoup', c, {
  theorem: 15, pair: [c, 'rhoup'], over: [0, 1], lo: y => -upNu(y), hi: upNu,
  arcs: [over('largest value', [0, 1], upNu, y => map(start(y))), over('smallest value', [0, 1], y => -upNu(y), y => rf(map(start(y)))), edge(functional, 1, [-1, 1], n => map(shuffles.nu(n)))],
});
region('sigma', 'rhoup', {
  theorem: 15, over: [0, 1], lo: x => x, hi: () => 1, point: [0, 0],
  arcs: [over('lower boundary', [0, 1], x => x, F.Mt), over('upper boundary', [0.004, 1], () => 1, y => pieces(F.weights(2, y), F.stackM)),
    edge('σ = 0', 0, [0, 1], y => many(F.Mt(y)), open(zeroOnly))],
});

// Theorem 4.16 ----------------------------------------------------------------- rank convexity
const wing = r => 4 * (1 - abs(r)) - 3 * (1 - abs(r)) ** (4 / 3);
region('rho', 'con', {
  theorem: 16, over: [-1, 1], lo: r => -wing(r), hi: wing,
  arcs: [over('upper boundary', [-1, 1], wing, r => sv(F.rhoNu(r))), over('lower boundary', [-1, 1], r => -wing(r), F.rhoNu)],
});
region('nu', 'con', {
  theorem: 16, loop: t => { const r = 1 - 4 * abs(t - 0.5), n = t < 0.5 ? N(r) : 2 * r - N(r); return [n, 4 * (r - n)]; },
  arcs: [curve('upper boundary', between(-1, 1), r => [2 * r - N(r), 4 * (N(r) - r)], r => sv(F.rhoNu(r))), curve('lower boundary', between(-1, 1), r => [N(r), 4 * (r - N(r))], F.rhoNu)],
});
const wings = t => { const s = t < 0.5 ? -1 : 1, b = 0.5 - abs(0.5 - (t < 0.5 ? t : 1 - t)); return [s, b]; };
const conAt = b => 1 - 16 * b ** 3 * (1 - b);
const wingArc = (label, a, copula) => curve(label, between(0, 0.5), b => [conAt(b), a(b)], copula);
region('con', 'arach', {
  theorem: 16, over: t => { const [s, b] = wings(t); return s * conAt(b); }, lo: t => A1(wings(t)[1]), hi: t => A2(wings(t)[1]),
  arcs: [wingArc('upper boundary', A2, F.conArachUpper), wingArc('lower boundary', A1, F.conArachLower),
    ...mirrored([wingArc('upper boundary', A2, F.conArachUpper), wingArc('lower boundary', A1, F.conArachLower)])],
});

// ------------------------------------------------------------------ the known regions of Table 2
const localArcs = (lo, hi, right, left) => [over('upper boundary', [-1, 1], hi, local.upper), over('lower boundary', [-1, 1], lo, local.lower),
  ...right ? [edge('β = 1', 1, [lo(1), 1], line(local.lower(1), M, lo(1), 1))] : [], ...left ? [edge('β = −1', -1, [lo(-1), hi(-1)], line(W, local.upper(-1), lo(-1), hi(-1)))] : []];
const known = (x, y, source, lo, hi, arcs = []) => region(x, y, {source, over: [-1, 1], lo, hi, arcs});
known('beta', 'rho', ['nelsen2001bounds', 'kokolbukovsek2019relation'], b => -nuBeta(-b), nuBeta, localArcs(b => -nuBeta(-b), nuBeta, true, true));
known('beta', 'eta', ['rockel2026eta'], b => -nuBeta(-b), nuBeta, localArcs(b => -nuBeta(-b), nuBeta, true, true));
const tauBeta = b => 1 - (1 - b) ** 2 / 4, gammaBeta = b => 1 - 3 / 8 * (1 - b) ** 2, phiBeta = b => -0.5 + 3 / 16 * (1 + b) ** 2;
known('beta', 'tau', ['kokolbukovsek2019relation'], b => -tauBeta(-b), tauBeta, localArcs(b => -tauBeta(-b), tauBeta));
known('beta', 'gamma', ['kokolbukovsek2021spearman'], b => -gammaBeta(-b), gammaBeta, localArcs(b => -gammaBeta(-b), gammaBeta, true, true));
known('beta', 'phi', ['kokolbukovsek2021spearman'], phiBeta, gammaBeta, localArcs(phiBeta, gammaBeta, true));
known('beta', 'xi', ['orenday2026xibeta'], b => abs(b) ** 3 / 2, () => 1,
  [over('lower boundary', [-1, 1], b => abs(b) ** 3 / 2, F.tent), over('upper boundary', [-1, 1], () => 1, local.upper), ...sides([0.5, 1], kappaDependence.xi[2])]);
/** Spearman's rho of the ordinal sum of copies of W for which Kendall's tau is t. */
const tauRho = t => t >= 1 ? 1 : 1 - 2 * F.weights(2, max(1e-4, (1 - t) / 2)).reduce((x, p) => x + p ** 3, 0);
const nested = t => {
  const p = F.weights(2, max(0.004, (1 - t) / 2));
  return p.length < 2 ? W : named(`ordinal sum of ${p.length} copies of W`, F.graph(u => { let a = 0, j = 0; while (j < p.length - 1 && u >= a + p[j]) a += p[j++]; return 2 * a + p[j] - u; }));
};
known('tau', 'rho', ['schreyer2017exact'], t => -tauRho(-t), tauRho,
  [over('upper boundary', [-1, 1], tauRho, t => t > 0.98 ? M : nested(t)), over('lower boundary', [-1, 1], t => -tauRho(-t), t => t < -0.98 ? W : rf(nested(-t)))]);
const footrule = [-0.5, 1], shift = F.core(1, F.halfShift), width = p => sqrt(clamp((1 + 2 * p) / 3));
const slide = d => F.swaps(d, [0]), pairOfSwaps = d => F.swaps(d, [0, 0.5]);
region('phi', 'tau', {source: ['kokolbukovsek2023exact'], over: footrule, lo: p => (4 * p - 1) / 3, hi: p => (2 * p + 1) / 3,
  arcs: [over('upper boundary', footrule, p => (2 * p + 1) / 3, p => slide(sqrt((1 - p) / 6))), over('lower boundary', footrule, p => (4 * p - 1) / 3, p => F.core(width(p))),
    edge('φ = −½', -0.5, [-1, 0], t => F.core(sqrt(1 + t), F.halfShift))]});
const tauGamma = g => min((2 * g + 1) / 3, 2 * g + 1), tauGammaCopula = g => g <= -0.5 ? F.core(sqrt(2 * (1 + g)), F.halfShift) : (d => F.swaps(d, [0.5 - d]))(sqrt((1 - g) / 6));
known('gamma', 'tau', ['kokolbukovsek2023exact'], g => -tauGamma(-g), tauGamma,
  [over('upper boundary', [-1, 1], tauGamma, tauGammaCopula), over('lower boundary', [-1, 1], g => -tauGamma(-g), g => rf(tauGammaCopula(-g)))]);
const gammaPhi = p => min((8 * p + 1) / 6, (2 * p + 1) / 3);
region('phi', 'gamma', {source: ['kokolbukovsek2022exact'], over: footrule, lo: p => (4 * p - 1) / 3, hi: gammaPhi,
  arcs: [over('upper boundary', footrule, gammaPhi, p => p >= 0.25 ? pairOfSwaps(sqrt((1 - p) / 12)) : line(shift, pairOfSwaps(0.25), -0.5, 0.25)(p)),
    over('lower boundary', footrule, p => (4 * p - 1) / 3, p => F.core(width(p))), edge('φ = −½', -0.5, [-1, -0.5], line(W, shift, -1, -0.5))]});
const rhoPhi = p => {
  if (p >= 1) return 1;
  const m = (1 - p) / 3, n = Math.floor(1 / (2 * m) + 1e-12), [a, b] = [1 / (2 * n + 2), 1 / (2 * n)], k = m - a < b - m ? a : b;
  return 1 - 6 * k * (2 * m - k) - 4 * abs(m - k) ** 1.5 / sqrt(n * (n + 1));
};
region('phi', 'rho', {source: ['kokolbukovsek2024exact', 'ansari2026rhofootrule'], over: footrule, lo: p => 2 * width(p) ** 3 - 1, hi: rhoPhi,
  arcs: [over('upper boundary', footrule, rhoPhi, undefined, elsewhere('arc')), over('lower boundary', footrule, p => 2 * width(p) ** 3 - 1, p => F.core(width(p))),
    edge('φ = −½', -0.5, [-1, -0.5], line(W, shift, -1, -0.5))]});
/** The largest value of rho for a given gamma, as a curve with the slope parameter t >= 1 (Ansari, Rockel, Steinmassl 2026). */
const largeRho = t => {
  const s = 1 / t, n = Math.floor(t + 1e-12), L = 1 / (2 * n), R = 1 / (2 * (n + 1)), k = s >= L + R ? L : R, d = s - 2 * k, p = 1 - 2 * n * (n + 1) * abs(d);
  const m = k + n * (n + 1) * d * abs(d), q = k * (2 * m - k) + 2 / 3 * n * (n + 1) * abs(d) ** 3, c = (k * k - s * k - k * p * d) / 2;
  const alpha = (1 + sqrt(1 + 2 * t * t * c)) / 2, u = 1 / (t + alpha), a = alpha * u, z = t * u;
  return [1 - 2 * a * a - z * z * m, 1 - 2 * a ** 3 - 1.5 * z ** 3 * q];
};
const dMax = (12 - 2 * sqrt(3)) / 33, slope = t => 1 / max(1 - t, 1e-4), negative = ([x, y]) => [-x, -y];
const cornerSwaps = d => d <= 0 ? W : named(`V = 1 − U on [${num(d)}, ${num(1 - d)}], and the halves of the two outer intervals are exchanged`, F.involution(u => u < d ? (u < d / 2 ? u + d / 2 : u - d / 2) : u > 1 - d ? (u < 1 - d / 2 ? u + d / 2 : u - d / 2) : 1 - u));
const elementary = d => [-1 + 8 * d - 10 * d * d, -1 + 12 * d - 24 * d * d + 13 * d ** 3];
region('gamma', 'rho', {source: ['ansari2026rhogamma'],
  loop: t => { const s = t < 0.5 ? 2 * t : 2 * t - 1, p = s < 0.4 ? elementary(dMax * s / 0.4) : largeRho(slope((s - 0.4) / 0.6)); return t < 0.5 ? p : negative(p); },
  arcs: [curve('upper boundary, elementary arc', between(0, dMax), elementary, cornerSwaps),
    curve('upper boundary, algebraic pieces', slope, largeRho, undefined, elsewhere('arc')),
    curve('lower boundary, elementary arc', between(0, dMax), d => negative(elementary(d)), d => rf(cornerSwaps(d))),
    curve('lower boundary, algebraic pieces', slope, t => negative(largeRho(t)), undefined, elsewhere('arc'))]});
known('rho', 'nu', ['rockel2026rankweighting'], r => 2 * r - N(r), N, [over('upper boundary', [-1, 1], N, F.rhoNu), over('lower boundary', [-1, 1], r => 2 * r - N(r), r => sv(F.rhoNu(r)))]);
const etaRho = r => (1 - r) ** (4 / 3) / cbrt(2);
known('rho', 'eta', ['rockel2026eta'], r => 2 * r - 1 + etaRho(r), r => 1 - etaRho(r),
  [over('upper boundary', [-1, 1], r => 1 - etaRho(r), shuffles.rho), over('lower boundary', [-1, 1], r => 2 * r - 1 + etaRho(r), r => sv(shuffles.rho(r)))]);
const lowEta = w => -1 + w ** 3 * (2 * w * w - 9 * w + 8) / (8 * (1 - w) ** 2), spread = w => w ** 3 * (6 * w * w - 15 * w + 8) / (8 * (1 - w) ** 2);
const etaNu = t => t < 0.35 ? [lowEta(t / 0.7), spread(t / 0.7)] : (e => [e, 1 + e - (1 + e) ** (4 / 3) / cbrt(2)])(-0.75 + 1.75 * (t - 0.35) / 0.65);
region('eta', 'nu', {source: ['rockel2026rankweighting'], over: t => etaNu(t)[0], lo: t => etaNu(t)[0] - etaNu(t)[1], hi: t => etaNu(t)[0] + etaNu(t)[1],
  arcs: [arc('upper boundary', t => { const [e, d] = etaNu(t); return [e, e + d]; }, undefined, elsewhere('arc')),
    arc('lower boundary', t => { const [e, d] = etaNu(t); return [e, e - d]; }, undefined, elsewhere('arc'))]});

/** The largest value of rho for the arachnitude 45v - 5, as three arcs (v, rho) (Anzilli and Durante 2026). */
const quartic = (b, c) => 6 * c ** 4 - 20 * c ** 3 + 18 * c * c - 6 * c + 1 - 8 * b * c ** 3 + 36 * b * c * c - 24 * b * c + 4 * b - 6 * b * b * c * c - 18 * b * b * c + 6 * b * b + 12 * b ** 3 * c + 4 * b ** 3 - 5 * b ** 4;
const volume = (b, c) => 19 / 240 + b ** 5 / 24 - b ** 4 / 24 - b ** 3 / 12 - b * b / 12 - b / 24 + 2 / 3 * b * b * c ** 3 - b * b * c * c / 2 - 0.75 * b * c ** 4 + 4 / 3 * b * c ** 3 - b * c * c / 2
  + c ** 5 / 5 - 9 / 16 * c ** 4 + c ** 3 / 2 - c * c / 8 - c * c / 4 * (c - 1 - 2 * b) ** 2 * log(c);
const rhoOf = (b, c) => b ** 3 / 2 - 1.5 * b * b - 1.5 * b + 3 * b * c * c - 2 * c ** 3 + 3 * c * c - 0.5 + 3 * c * (c - 1 - 2 * b) * log(c);
const cOf = b => solve(c => -quartic(b, c), 0.5 + b, 1), singularArc = (b, c) => [45 * volume(b, c) - 5, rhoOf(b, c)];
const shuffleArc = s => [1 - 60 * (1 - s) ** 2 * s ** 3, 1 - 4 * s ** 3];
const arachRho = t => t < 0.3 ? singularArc(0, 1 - (1 - cOf(0)) * t / 0.3) : t < 0.6 ? (b => singularArc(b, cOf(b)))(0.2 * (t - 0.3) / 0.3) : shuffleArc(0.4 * (1 - t) / 0.4);
const arachArcs = [curve('upper boundary, singular copulas', between(0, 0.6), arachRho, undefined, elsewhere('arc')), curve('upper boundary, shuffles', between(0.4, 0), shuffleArc, F.Zs)];
region('arach', 'rho', {source: ['anzilli2026exact'], over: t => arachRho(t)[0], lo: t => -arachRho(t)[1], hi: t => arachRho(t)[1],
  arcs: [...arachArcs, ...reflected(arachArcs), edge('smallest arachnitude', -7 / 8, [-0.5, 0.5], undefined, elsewhere('edge'))]});

/** The boundary curves for xi and the symmetrized Blest coefficient (Rockel 2026): the coordinates for the parameter c, or for p with c = c(p) < c_0. */
const S3 = sqrt(3), kXi = 559 / 1728 - 157 * S3 / 648 - 8 / 81 * log(4 - 2 * S3) + log(1 + 2 / S3) / 48, kEta = -565 / 6912 + 157 * S3 / 2592 + 2 / 81 * log(4 - 2 * S3) - log(1 + 2 / S3) / 192;
const {atan} = Math, upperC = 1 + 2 / S3, lowerC = 1 + sqrt(2 / 3);
const etaCurves = {
  upperSmall(P) {
    const Q = 3 * P ** 4 + 6 * P * P - 1, c = 144 * P ** 6 / Q ** 2, LP = log(P), LQ = log(P * P + 1), AT = atan(1 / P);
    return [c, 4 * (108 * P ** 8 + 277 * P ** 6 + 360 * P ** 4 - 144 * P ** 2 + 12) / (3 * Q ** 2) * LP - 8 * (27 * P ** 8 + 76 * P ** 6 + 90 * P ** 4 - 36 * P ** 2 + 3) / (3 * Q ** 2) * LQ
      + 2 * (3 * P ** 4 - 12 * P ** 3 + 6 * P ** 2 - 1) * (3 * P ** 4 + 12 * P ** 3 + 6 * P ** 2 - 1) / (3 * P ** 3 * Q) * AT
      - (810 * P ** 10 - 26460 * P ** 8 - 41460 * P ** 6 + 7068 * P ** 4 + 346 * P ** 2 - 21) / (90 * P ** 2 * Q ** 2) + 6 * kXi * c,
    -7440 * P ** 12 / Q ** 4 * LP + 3072 * P ** 12 / Q ** 4 * LQ - 48 * P ** 3 * (9 * P ** 8 + 84 * P ** 6 + 30 * P ** 4 - 12 * P ** 2 + 1) / Q ** 3 * AT
      + (405 * P ** 16 + 9720 * P ** 14 + 81540 * P ** 12 + 103800 * P ** 10 - 8574 * P ** 8 - 17048 * P ** 6 + 5178 * P ** 4 - 600 * P ** 2 + 25) / (5 * Q ** 4) - 6 * kEta * c * c];
  },
  upperLarge(c) {
    const w = sqrt(c);
    return [c, (2760 * c ** 4 - 1080 * c ** 3 - 1921 * c * c + 1) / (405 * c * c * (c * c - 1)) - 8 * (c - 1) / w * atan(1 / w) + 16 * c / 27 * log((c + 1) / (c - 1)) - 8 * log((c + 1) / c),
      (420 * c ** 4 + 1440 * c ** 3 - c * c - 1980 * c + 1) / (405 * c * (c * c - 1)) - 4 * w * (c + 3) / 3 * atan(1 / w) + 4 * c * c / 27 * log((c + 1) / (c - 1))];
  },
  lowerSmall(p) {
    const T = 3 * p ** 4 + 1, c = 36 * p ** 6 / T ** 2, Lm = log(p - 1), Lq = log(p + 1), LQ = log(p * p + 1), AT = atan(1 / p);
    return [c, -8 * log(p) - (p - 1) ** 4 * (3 * p * p + 2 * p + 1) ** 2 * (3 * p ** 4 - 16 * p ** 3 + 1) / (12 * p ** 3 * T ** 2) * Lm
      + (p + 1) ** 4 * (3 * p * p - 2 * p + 1) ** 2 * (3 * p ** 4 + 16 * p ** 3 + 1) / (12 * p ** 3 * T ** 2) * Lq + 2 * (27 * p ** 8 - 32 * p ** 6 + 18 * p ** 4 + 3) / (3 * T ** 2) * LQ
      + (3 * p ** 4 - 12 * p ** 3 + 1) * (3 * p ** 4 + 12 * p ** 3 + 1) / (6 * p ** 3 * T) * AT - 2 * (405 * p ** 8 - 420 * p ** 6 + 54 * p ** 4 + 220 * p * p - 27) / (45 * p * p * T ** 2),
    -3 * p ** 3 * (p - 1) ** 4 * (3 * p * p + 2 * p + 1) ** 2 * (3 * p ** 4 + 8 * p ** 3 + 1) / (2 * T ** 4) * Lm + 3 * p ** 3 * (p + 1) ** 4 * (3 * p * p - 2 * p + 1) ** 2 * (3 * p ** 4 - 8 * p ** 3 + 1) / (2 * T ** 4) * Lq
      + 192 * p ** 12 / T ** 4 * LQ + 3 * p ** 3 * (3 * p * p + 1) * (3 * p ** 6 + 15 * p ** 4 - 3 * p * p + 1) / T ** 3 * AT
      - (405 * p ** 16 + 810 * p ** 14 - 270 * p ** 12 + 2100 * p ** 10 + 108 * p ** 8 - 110 * p ** 6 + 126 * p ** 4 + 15) / (5 * T ** 4)];
  },
  lowerLarge(c) {
    const w = sqrt(c);
    return [c, (480 * w ** 8 - 1890 * w ** 6 + 1381 * w ** 4 - 1) / (405 * w ** 4 * (w ** 4 - 1)) - (4 * w * w - 1) / w * atan(1 / w) + (2 * w + 3) ** 2 * (8 * w + 3) / (54 * w) * log(w + 1)
      + (2 * w - 3) ** 2 * (8 * w - 3) / (54 * w) * log(w - 1) - 2 * (8 * w * w - 27) / 27 * log(w * w + 1) - 8 * log(w),
    -(120 * w ** 8 + 225 * w ** 6 + 811 * w ** 4 - 1170 * w * w - 1) / (405 * w * w * (w ** 4 - 1)) + w * (4 * w * w + 3) / 6 * atan(1 / w) - w * (2 * w + 3) ** 2 * (4 * w - 3) / 108 * log(w + 1)
      - w * (2 * w - 3) ** 2 * (4 * w + 3) / 108 * log(w - 1) + 4 * w ** 4 / 27 * log(w * w + 1)];
  },
};
/** [c, xi, eta] on the upper or the lower curve, from (0, 0) for t = 0 to (1, 1) or (1, -1) for t = 1. */
const etaCurve = (up, t) => {
  const c0 = up ? upperC : lowerC;
  if (t < 0.004) return [Infinity, 0, 0];
  if (t > 0.996) return [0, 1, up ? 1 : -1];
  return t < 0.5 ? etaCurves[up ? 'upperLarge' : 'lowerLarge'](c0 / (2 * t)) : etaCurves[up ? 'upperSmall' : 'lowerSmall'](sqrt(c0) / (2 - 2 * t));
};
const etaArc = up => arc(up ? 'upper boundary' : 'lower boundary', t => etaCurve(up, t).slice(1), t => { const [c] = etaCurve(up, t); return c === Infinity ? PI : c === 0 ? (up ? M : W) : (up ? F.xiEtaUpper : F.xiEtaLower)(c); });
region('xi', 'eta', {source: ['rockel2026eta'], loop: t => t < 0.5 ? etaCurve(true, 2 * t).slice(1) : etaCurve(false, 2 - 2 * t).slice(1),
  arcs: [etaArc(true), etaArc(false), edge(functional, 1, [-1, 1], e => F.Ss(((1 - e) / 2) ** 0.25))]});
region('zeta', 'rhoup', {source: ['siburg2026spectral'], over: [0, 1], lo: z => z, hi: two, arcs: [over('upper boundary', [0, 1], two, F.Gt), over('lower boundary', [0, 1], z => z, F.Mt)]});
const xiRhoArc = curve('upper boundary', steep, b => [x1(b), y1(b)], b => b <= 0 ? PI : F.xiRho(b));
region('xi', 'rho', {source: ['ansari2026exact'], over: t => x1(steep(t)), lo: t => -y1(steep(t)), hi: t => y1(steep(t)), corners: [[1, -1, 1]],
  arcs: [xiRhoArc, ...reflected([xiRhoArc]), edge(functional, 1, [-1, 1], shuffles.rho)]});
region('xi', 'nu', {source: ['rockel2026xiblest'], over: t => x2(steep(t)), lo: t => -y2(steep(t)), hi: t => y2(steep(t)), corners: [[1, -1, 1]],
  arcs: [xiNuArc(C => C), ...reflected([xiNuArc(C => C)]), edge(functional, 1, [-1, 1], shuffles.nu)]});

/** The closed outline of a region, as [x, y] points, with the ends of a gap as a notch from the right. */
export function outline(r, n = 240) {
  if (r.loop) return Array.from({length: n}, (_, i) => r.loop(i / n));
  const at = Array.isArray(r.over) ? between(...r.over) : null, xs = [], lo = [], hi = [];
  const push = (x, a, b) => { if ([x, a, b].every(Number.isFinite)) { xs.push(x); lo.push(a); hi.push(b); } };
  const corners = r.corners ?? [];
  for (const [x, a, b] of corners) if (x <= Math.min(0, range(r.x)[0])) push(x, a, b);
  for (let i = 0; i <= n; i++) {
    // more points close to the ends, where the boundaries are steep
    const t = i / n, s = t * t * (3 - 2 * t);
    if (at) push(at(s), r.lo(at(s)), r.hi(at(s))); else push(r.over(t), r.lo(t), r.hi(t));
  }
  for (const [x, a, b] of corners) if (x > Math.min(0, range(r.x)[0])) push(x, a, b);
  const path = xs.map((x, i) => [x, lo[i]]);
  if (r.gap) {
    const g = Array.from({length: 81}, (_, i) => 1 + (r.gapFrom - 1) * i / 80);
    path.push(...g.map(q => [q, r.gap[0](q)]), ...g.reverse().map(q => [q, r.gap[1](q)]));
  }
  return [...path, ...xs.map((x, i) => [x, hi[i]]).reverse()];
}

/** The values of the second coordinate that the outline allows at x, as a list of intervals. */
export function fibre(path, x, axis = 0) {
  const ys = [];
  for (let i = 0; i < path.length; i++) {
    const p = path[i], q = path[(i + 1) % path.length], a = p[axis], b = q[axis];
    if (a === b) continue;
    if ((a <= x && x < b) || (b <= x && x < a)) ys.push(p[1 - axis] + (x - a) / (b - a) * (q[1 - axis] - p[1 - axis]));
  }
  ys.sort((s, t) => s - t);
  const out = [];
  for (let i = 0; i + 1 < ys.length; i += 2) out.push([ys[i], ys[i + 1]]);
  return out;
}
