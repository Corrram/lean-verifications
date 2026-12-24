// The copulas on the boundaries of the regions, as in the proofs of the online appendix.
//
// Every copula is an object {k: u => {a, f, s}} with the conditional distribution of V given
// U = u: the atoms `a` = [[place, mass], ...], the distribution function `f` of the absolutely
// continuous part, and the distribution function `s` of a singular part without atoms. A part
// that does not occur may be missing. The transposed copula T and the maximal correlation R
// are given where they are known, which makes the numbers on the page more accurate. The name
// describes the copula in words; it is missing if there is no short description.
import {quantile, normal} from './engine.js';

export const clamp = (x, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, x));
/** The zero of a nondecreasing function on [lo, hi]. */
export function solve(g, lo = 0, hi = 1, steps = 60) {
  for (let i = 0; i < steps; i++) { const mid = (lo + hi) / 2; if (g(mid) < 0) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}
/** A function of v that is computed once for every v. */
const cached = g => { const seen = new Map(); return v => { let x = seen.get(v); if (x === undefined) seen.set(v, x = g(v)); return x; }; };

/** The copula C with a description in words. */
export const named = (name, C) => ({...C, name, turned: undefined});
export const num = x => String(+x.toFixed(Math.abs(x) < 0.095 || (x > 0.995 && x < 1) ? 3 : 2)).replace('-', '−');
const listed = parts => parts.every(([, C]) => C.short) ? 'mixture of ' + parts.map(([w, C]) => `${Math.round(100 * w)} % ${C.short}`).join(' and ')
  : `mixture with the weights ${parts.map(([w]) => num(w)).join(' and ')} of the copulas ${parts.map(([, C], i) => `(${i + 1}) ${C.short ?? C.name}`).join(' and ')}`;

// ------------------------------------------------------------------ conditional distributions
const scale = ({a, f, s}, w) => ({a: a?.map(([v, m]) => [v, w * m]), f: f && (v => w * f(v)), s: s && (v => w * s(v))});
const back = g => g && (v => g(1) - g(1 - v));
const reflect = ({a, f, s}) => ({a: a?.map(([v, m]) => [1 - v, m]), f: back(f), s: back(s)});
function squeeze({a, f, s}, lo, hi) {                   // V is replaced by lo + (hi - lo) V
  const inner = g => g && (v => v <= lo ? 0 : g(Math.min(1, (v - lo) / (hi - lo))));
  return {a: a?.map(([v, m]) => [lo + (hi - lo) * v, m]), f: inner(f), s: inner(s)};
}
const sum = gs => gs.length ? gs.length === 1 ? gs[0] : v => gs.reduce((x, g) => x + g(v), 0) : undefined;
const add = parts => ({a: parts.flatMap(p => p.a ?? []), f: sum(parts.map(p => p.f).filter(Boolean)), s: sum(parts.map(p => p.s).filter(Boolean))});

// ------------------------------------------------------------------ operations on copulas
const raw = {
  rf: C => ({k: u => reflect(C.k(u)), R: C.R}), flip: C => ({k: u => C.k(1 - u), R: C.R}), sv: C => ({k: u => reflect(C.k(1 - u)), R: C.R}),
  mix: parts => ({k: u => add(parts.map(([w, C]) => scale(C.k(u), w)))}),
  osum: (a, A, B) => ({k: u => u < a ? squeeze(A.k(u / a), 0, a) : squeeze(B.k((u - a) / (1 - a)), a, 1), R: 1}),
};
/** C together with the transposed copula, if there is one. */
const paired = (C, T) => { if (T) { C.T = T; T.T = C; } return C; };
export const symmetric = C => { C.T = C; return C; };
/** The mixture of the copulas C with the weights w: mix([w, C], ...). */
export const mix = (...parts) => {
  const used = parts.filter(([w]) => w > 1e-12), rest = used.filter(([, C]) => C !== PI);
  if (used.length === 1) return used[0][1];
  const C = paired(raw.mix(used), used.every(([, D]) => D.T) && raw.mix(used.map(([w, D]) => [w, D.T])));
  if (used.every(([, D]) => D.name)) C.name = listed(used);
  if (rest.length === 1 && rest[0][1].R !== undefined) { C.R = rest[0][0] * rest[0][1].R; if (C.T) C.T.R = C.R; }     // the other part is the independence copula
  return C;
};
/** The copulas of (U, 1 - V), of (1 - U, V), and of (1 - U, 1 - V). */
const turn = (C, du, dv, D) => {
  if (!C.name) return D;
  const [name, u, v] = C.turned ?? [C.short ?? C.name, false, false];
  D.turned = [name, u !== du, v !== dv];
  D.name = (u !== du ? v !== dv ? 'rotated by 180°: ' : 'reflected at u = ½: ' : v !== dv ? 'reflected at v = ½: ' : '') + name;
  return D;
};
export const rf = C => C === M ? W : C === W ? M : C === PI ? C : turn(C, false, true, paired(raw.rf(C), C.T && raw.flip(C.T)));
export const flip = C => C === M ? W : C === W ? M : C === PI ? C : turn(C, true, false, paired(raw.flip(C), C.T && raw.rf(C.T)));
export const sv = C => C === M || C === W || C === PI ? C : turn(C, true, true, paired(raw.sv(C), C.T && raw.sv(C.T)));
/** The ordinal sum of A on [0, a] and B on [a, 1]. */
export const osum = (a, A, B) => {
  if (a <= 0 || a >= 1) return a <= 0 ? B : A;
  const C = paired(raw.osum(a, A, B), A.T && B.T && raw.osum(a, A.T, B.T)), [x, y] = [A, B].map(D => D.short ?? D.name);
  if (x && y) C.name = x === y && a === 0.5 ? `on each of the squares [0, ½]² and [½, 1]²: ${x}` : `ordinal sum of ${x} on [0, ${num(a)}]² and ${y} on [${num(a)}, 1]²`;
  return C;
};
/** The law of (p_1 + ... + p_{J-1} + p_J U_J, V_J), where (U_j, V_j) has the copula A(j) and P(J = j) = p_j. */
export const stack = (p, A) => {
  if (p.length < 2) return A(0);
  let start = 0;
  const at = p.map(w => (start += w) - w), B = p.map((_, j) => A(j));
  const C = {k: u => {
    let j = 0;
    while (j < p.length - 1 && u >= at[j + 1]) j++;
    return B[j].k(clamp((u - at[j]) / p[j]));
  }};
  paired(C, B.every(D => D.T) && {k: v => add(B.map((D, j) => scale(squeeze(D.T.k(v), at[j], at[j] + p[j]), p[j])))});
  if (B.every(D => D === B[0]) && B[0].R !== undefined) { C.R = B[0].R; if (C.T) C.T.R = C.R; }
  if (B.every(D => D === B[0]) && B[0].name) C.name = `stack of ${p.length} copies of ${B[0].short ? '' : 'the following copula, '}above ${p.every(w => Math.abs(w - p[0]) < 1e-9) ? `intervals of the length 1/${p.length}` : 'neighbouring intervals'}${B[0].short ? '' : ': ' + B[0].name}`.replace('copies of above', `copies of ${B[0].short} above`);
  if (C.T && C.name) C.T.name = C.name + ', with exchanged variables';
  return C;
};
/** The stack of copies of M, and its transpose. */
export const stackM = p => stack(p, () => M);
export const stackT = p => stackM(p).T;
/** The copula of (U, V) for which |2U - 1| and |2V - 1| have the copula C and the signs are independent. */
export const unfold = C => ({name: C.name && `four mirror images of the following copula, one in each quadrant: ${C.name}`, k: u => { const k = C.k(Math.abs(2 * u - 1)); return add([scale(squeeze(reflect(k), 0, 0.5), 0.5), scale(squeeze(k, 0.5, 1), 0.5)]); }});
/** The copula of (U, V) for which |2U - 1| and V have the copula C. */
export const halfUnfold = C => ({name: C.name && `two mirror images of the following copula side by side: ${C.name}`, k: u => C.k(Math.abs(2 * u - 1))});

// ------------------------------------------------------------------ basic copulas and shuffles
/** The copula of (U, g(U)). */
export const graph = g => ({k: u => ({a: [[g(u), 1]]}), R: 1});
export const PI = symmetric({k: () => ({f: v => v}), R: 0, short: 'Π', name: 'the independence copula Π'});
/** The copula of (U, g(U)) for a function g with g(g(u)) = u. */
export const involution = g => symmetric(graph(g));
export const M = symmetric({...graph(u => u), short: 'M', name: 'the comonotonicity copula M, that is, V = U'});
export const W = symmetric({...graph(u => 1 - u), short: 'W', name: 'the countermonotonicity copula W, that is, V = 1 − U'});
export const Mt = t => mix([1 - t, PI], [t, M]), Wt = t => mix([1 - t, PI], [t, W]);
/** V = U on [0, 1 - s], and [1 - s, 1] is reversed. */
export const Ss = s => s < 1e-9 ? M : s > 1 - 1e-9 ? W : named(`V = U on [0, ${num(1 - s)}], and the interval [${num(1 - s)}, 1] is reversed`, involution(u => u < 1 - s ? u : 2 - s - u));
/** The intervals [0, s] and [1 - s, 1] are reversed. */
export const Zs = s => s < 1e-9 ? M : named(`the intervals [0, ${num(s)}] and [${num(1 - s)}, 1] are reversed, and V = U between them`, involution(u => u < s ? s - u : u > 1 - s ? 2 - s - u : u));
/** The half shift. */
export const halfShift = u => u < 0.5 ? u + 0.5 : u - 0.5;
/** The interval of the length w around 1/2 is mapped by g, given on [0, 1], and the rest is reversed. */
export const core = (w, g = u => u) => w < 1e-9 ? W : named(w > 1 - 1e-9 ? (g === halfShift ? 'the halves of the unit interval are exchanged' : M.name) : `V = 1 − U outside of the central interval of the length ${num(w)}, ${g === halfShift ? 'and the halves of this interval are exchanged' : 'and V = U inside'}`,
  involution(u => { const a = (1 - w) / 2; return u >= a && u <= 1 - a ? a + w * g((u - a) / w) : 1 - u; }));
/** The exchange of the intervals [s, s + d] and [s + d, s + 2d] for every start s. */
export const swaps = (d, starts) => d < 1e-9 ? M : named(`V = U, except that ${starts.length > 1 ? 'two pairs of neighbouring intervals' : 'two neighbouring intervals'} of the length ${num(d)} are exchanged`,
  involution(u => { for (const s of starts) if (u >= s && u < s + 2 * d) return u < s + d ? u + d : u - d; return u; }));
/** The largest and the smallest copula with the value c at (x, y). */
const corner = (x, y, c) => graph(u => u <= c ? u : u <= x ? u + y - c : u <= x + y - c ? u - x + c : u);
const at = (x, y, c) => `with the value ${num(c)} at (${num(x)}, ${num(y)})`;
export const upperAt = (x, y, c) => c > Math.min(x, y) - 1e-9 ? M : named(`the largest copula ${at(x, y, c)}`, paired(corner(x, y, c), corner(y, x, c)));
export const lowerAt = (x, y, c) => c < Math.max(x + y - 1, 0) + 1e-9 ? W : named(`the smallest copula ${at(x, y, c)}`, rf(upperAt(x, 1 - y, x - c)));
/** |2V - 1| = |2U - 1|, with V = U with probability p; and |2V - 1| = 1 - |2U - 1|, where the halves are kept with probability p. */
export const cross = p => p > 1 - 1e-9 ? M : p < 1e-9 ? W : ({...symmetric(mix([p, M], [1 - p, W])), R: 1, name: `V = U with probability ${num(p)}, and V = 1 − U otherwise`});
const turned = involution(u => u < 0.5 ? 0.5 - u : 1.5 - u), shifted = involution(u => u < 0.5 ? u + 0.5 : u - 0.5);
export const halves = p => ({...mix([p, turned], [1 - p, shifted]), R: 1, name: p > 1 - 1e-9 ? 'each half of the unit interval is reversed' : p < 1e-9 ? 'the halves of the unit interval are exchanged'
  : `each half of the unit interval is reversed with probability ${num(p)}, and the halves are exchanged otherwise`});
/** V as a function of |2U - 1|, with a prescribed value at (1/2, y). */
export const fold = (y, a) => named(a < 1e-9 ? 'V = |2U − 1|' : `V = |2U − 1|, except that the values between ${num(y - a)} and ${num(y + a)} are split into a lower half for U < ½ and an upper half for U > ½`, graph(u => {
  const s = Math.abs(1 - 2 * u);
  return s > y - a && s < y + a ? (s + y + (u < 0.5 ? -a : a)) / 2 : s;
}));
/** The shuffles with the largest value of Blest's coefficient for Spearman's rho = r. */
export const rhoNu = r => {
  const c = r >= 0 ? 1 - Math.cbrt(1 - r) / 2 : Math.cbrt(1 + r) / 2;
  if (c > 1 - 1e-9) return M;
  if (c < 1e-9) return W;
  return c >= 0.5 ? named(`${c > 0.5 ? `V = U on [0, ${num(2 * c - 1)}], and then ` : ''}V rises to one and falls again with the slopes 2 and −2`, graph(u => u <= 2 * c - 1 ? u : 1 - 2 * Math.abs(u - c)))
    : named(`V rises to one and falls again with the slopes 2 and −2 on [0, ${num(2 * c)}], and then V = 1 − U`, graph(u => u < 2 * c ? 1 - 2 * Math.abs(u - c) : 1 - u));
};

// ------------------------------------------------------------------ the uniform distance and Blomqvist's beta
/** The largest copula in the ball of radius q for the uniform distance. */
export const ball = q => {
  const edge = (1 - Math.sqrt(1 - q)) / 2;
  if (q <= 0 || q >= 1) return q <= 0 ? PI : M;
  return symmetric({name: `the largest copula whose uniform distance to Π is at most ${num(q)}`, k: u => {
    if (u <= edge || u >= 1 - edge) return {a: [[u, 1]]};
    const lo = q / (4 * (1 - u)), hi = 1 - q / (4 * u);
    return {a: [[lo, lo], [hi, 1 - hi]], f: v => clamp(v, lo, hi) - lo};
  }});
};
/** Tent copulas: density 2 or 0 next to the center, and 1 elsewhere. */
export const tent = q => q === 0 ? PI : ({name: `density 2 or 0 for |v − ½| < ${num(Math.abs(q) / 2)}, and 1 elsewhere`, k: u => { const e = u < 0.5 ? 1 : -1; return {f: v => v + Math.sign(q) * e * Math.max(0, Math.abs(q) / 2 - Math.abs(v - 0.5))}; }});
/** Density 1 + b on [0, 1/2]^2 and [1/2, 1]^2, and 1 - b elsewhere. */
export const quarters = b => b === 0 ? PI : symmetric({name: `density ${num(1 + b)} on the squares [0, ½]² and [½, 1]², and ${num(1 - b)} on the other two`, R: Math.abs(b), k: u => { const e = u < 0.5 ? b : -b; return {f: v => v < 0.5 ? (1 + e) * v : (1 + e) / 2 + (1 - e) * (v - 0.5)}; }});
/** V is uniform on S for U < 1/2 and uniform on the complement for U > 1/2; S is a union of intervals of total length 1/2. */
const conditioned = S => ({name: 'V is uniform on two intervals for U < ½, and on the remaining ones for U > ½', k: u => {
  const inside = v => S.reduce((x, [lo, hi]) => x + clamp(v, lo, hi) - lo, 0);
  return {f: u < 0.5 ? v => 2 * inside(v) : v => 2 * (v - inside(v))};
}});
/** The smallest correlation ratio for Blomqvist's beta = b. */
export const betaChi = b => {
  if (b < 0) return rf(betaChi(-b));
  const c = (1 + b) / 4, S = s => [[s * (0.5 - c), s * (0.5 - c) + c], [0.5 + s * c, 1 - c + s * c]];
  const mean = s => S(s).reduce((x, [lo, hi]) => x + hi * hi - lo * lo, 0);      // twice the integral of v over S
  return conditioned(S(mean(1) <= 0.5 ? 1 : solve(s => mean(s) - 0.5)));
};
/** The smallest correlation ratio for the uniform distance q. */
export const kappaChi = q => q < 0.5 ? mix([1 - 2 * q, PI], [2 * q, kappaChi(0.5)]) : conditioned([[0, q / 2], [(1 + q) / 2, 1]]);

// ------------------------------------------------------------------ Trutschnig's coefficient
/** The copula min{u, v, uv + x(v)}. */
export const least = x => ({name: 'C(u, v) = min{u, v, uv + x(v)} for a suitable function x', k: u => {
  let lo = solve(v => (1 - u) * v - x(v)), hi = solve(v => x(v) - u * (1 - v));
  if (lo < 1e-12) lo = 0;
  if (hi > 1 - 1e-12) hi = 1;
  if (lo > hi) lo = hi = u;
  return {a: [[lo, lo], [hi, 1 - hi]], f: v => clamp(v, lo, hi) - lo};
}});
/** The largest values of rho, footrule, sigma, and rearranged rho for Trutschnig's coefficient t. */
export const Gt = t => t <= 0 ? PI : t >= 1 ? M : paired({name: `C(u, v) = min{u, v, uv + ${num(t)} v(1 − v)}`, k: u => {
  const lo = Math.max(0, 1 - (1 - u) / t), hi = Math.min(1, u / t);
  return {a: [[lo, lo], [hi, 1 - hi]], f: v => clamp(v, lo, hi) - lo};
}}, {k: v => {
  const lo = t * v, hi = 1 - t + t * v;
  return {a: [[lo, t * (1 - v)], [hi, t * v]], f: u => clamp(u, lo, hi) - lo};
}});
const linearly = way => `the conditional probability of V ≤ v given U = u is ${way} and piecewise linear in u`;
const twice = 'for every v, the conditional probability of V ≤ v given U takes only two values';
/** A copula given by h(u, v) for v <= 1/2, and by 1 - h(1 - u, 1 - v) for v > 1/2; `atoms` gives the places and masses of the jumps. */
const centered = (h, atoms) => ({k: u => {
  const a = atoms?.(u) ?? [];
  return {a, f: v => (v <= 0.5 ? h(u, v) : 1 - h(1 - u, 1 - v)) - a.reduce((x, [place, m]) => place <= v ? x + m : x, 0)};
}});
/** The smallest footrule for Trutschnig's coefficient z. */
export const zetaPhi = z => {
  if (z <= 0.25) return mix([1 - 4 * z, PI], [4 * z, named(linearly('increasing'), centered((s, v) => s < v ? s : v + (v / (1 - v)) ** 2 * (s - v)))]);
  if (z >= 0.75) return mix([2 - 2 * z, quarters(-1)], [2 * z - 1, W]);
  const a = 0.75 - z, g = s => clamp(0.5 + (s - 0.5) / (2 * a));
  const c = v => { const e = 0.5 - v; return v <= 0.5 - a ? 1 - 2 * a + 2 * a * v : 4 * a * (0.5 - e) * ((1 - a) / 2 - a * e) / (a - a * a - e * e); };
  const h = (s, v) => s <= 0.5 ? Math.min(v, g(s)) : s < 1 - v ? v : v + (g(s) - 0.5) * c(v);
  return named(linearly('increasing') + ', and a part of the mass lies on V = 1 − U', centered(h, u => [[1 - u, Math.abs(g(u) - 0.5) * c(Math.min(u, 1 - u))]]));
};
/** The largest value of Gini's gamma for Trutschnig's coefficient z. */
export const zetaGamma = z => {
  if (z >= 0.75) return mix([2 - 2 * z, quarters(1)], [2 * z - 1, M]);
  if (z > 0.25) return rf(zetaPhi(z));
  const c = 4 * z;
  return named(linearly('decreasing'), centered((s, v) => s < v ? v + c * (v - s) : s <= 1 - v ? v : v - c * (s - 1 + v)));
};
/** The largest value of Blest's coefficient for Trutschnig's coefficient x_3(s). */
export const zetaNu = s => { const k2 = 1 - s * s; return least(v => k2 * v * (1 - v) / (v + Math.sqrt(s * s * v * v + k2 * (1 - v) ** 2))); };
/** The copulas with xi = x_4(t) and zeta_1 = y_4(t). */
export const xiZeta = t => {
  const e = t <= 1 ? t / 2 : 1 / (2 * t);
  const h = (u, v) => v < e ? (2 * t * u * u < v ? Math.sqrt(2 * t * v) : 0) : t <= 1 ? v + (u < 0.5 ? t / 2 : -t / 2) : u < v ? 1 : 0;
  const atoms = u => {
    const s = Math.min(u, 1 - u), at = 2 * t * s * s, a = at < e ? [[at, 2 * t * s]] : t > 1 ? [[s, 1]] : [];
    return u < 0.5 ? a : a.map(([v, m]) => [1 - v, m]);
  };
  const back = v => {
    if (v > 0.5) return reflect(back(1 - v));
    if (v >= e) return t <= 1 ? {f: u => u} : {a: [[v, 1]]};
    const s = Math.sqrt(v / (2 * t));
    return {a: [[s, 0.5]], f: u => Math.min(u, s) / (2 * s)};
  };
  return paired(named(twice, centered(h, atoms)), {k: back});
};
/** The smallest integrated R^2 for Trutschnig's coefficient x_5(w). */
export const zetaA = w => {
  const a = w < Math.SQRT1_2 ? 1 / (4 * w ** 4 * (1 - w * w)) : w <= 1 ? 1 / (w * w) : 1 / w;
  const high = v => a * (1 - v) <= 1 ? v + a * v * (1 - v) : Math.min(1, 2 * v * Math.sqrt(a * (1 - v)));
  const low = v => a * (1 - v) <= 1 ? v - a * v * (1 - v) : 0;
  const p = v => v > 0 ? (v - low(v)) / (high(v) - low(v)) : 1 / (2 * Math.sqrt(a));
  const h = (u, v) => u <= p(v) ? high(v) : low(v);
  const atoms = u => {
    const s = Math.min(u, 1 - u);
    if (a <= 1 || s <= 1 / (2 * Math.sqrt(a))) return [];
    const at = solve(v => p(v) - s, 0, Math.min(0.5, 1 - 1 / a)), m = high(at) - low(at);
    return [[u < 0.5 ? at : 1 - at, m]];
  };
  return named(twice, centered(h, atoms));
};
/** The largest integrated R^2 for Trutschnig's coefficient z; theta = theta(z). */
export const zetaAUpper = theta => least(v => { const e = Math.min(v, 1 - v); return (1 - e) * Math.min(e, theta / 2); });

// ------------------------------------------------------------------ truncated affine conditional distribution functions
/** h(u, v) = b(s_v - u), truncated to [0, 1]: the largest values of rho and sigma for xi = x_1(b). */
export const xiRho = b => {
  const area = x => x <= 0 ? 0 : x <= 1 / b ? b * x * x / 2 : x - 1 / (2 * b);
  const place = cached(v => solve(s => area(s) - area(s - 1) - v, 0, 1 + 1 / b));
  return {name: `the conditional probability of V ≤ v given U = u is linear in u with the slope −${num(b)}, truncated to [0, 1]`, k: u => ({f: v => v <= 0 ? 0 : v >= 1 ? 1 : clamp(b * (place(v) - u))})};
};
const quadratic = 'the conditional probability of V ≤ v given U = u is quadratic in u, truncated to [0, 1]';
/** h(u, v) = b((1 - u)^2 - q_v), truncated: the largest value of Blest's coefficient for xi = x_2(b). */
export const xiNu = b => {
  const area = q => {
    const from = Math.sqrt(clamp(q)), to = Math.sqrt(clamp(q + 1 / b));
    return b * ((to ** 3 - from ** 3) / 3 - q * (to - from)) + 1 - to;
  };
  const place = cached(v => -solve(q => area(-q) - v, -1, 1 / b));
  return {name: quadratic, k: u => ({f: v => v <= 0 ? 0 : v >= 1 ? 1 : clamp(b * ((1 - u) ** 2 - place(v)))})};
};
/** Truncated affine functions of (1 - u + 1 - v)^2: the extremal values of the symmetrized Blest coefficient for a given xi. */
export const xiEtaUpper = c => {
  const area = (z, B) => {
    const lo = clamp(Math.sqrt(Math.max(0, B * B - c)), z, 1 + z), hi = clamp(B, z, 1 + z);
    return lo - z + (B * B * (hi - lo) - (hi ** 3 - lo ** 3) / 3) / c;
  };
  const place = cached(z => solve(B => area(z, B) - z, z, 2 + z + Math.sqrt(c)));
  return named(quadratic, sv({k: x => ({f: z => z <= 0 ? 0 : z >= 1 ? 1 : clamp((place(z) ** 2 - (x + z) ** 2) / c)})}));
};
export const xiEtaLower = c => {
  const area = (z, L) => {
    const lo = clamp(Math.sqrt(Math.max(0, L)), z, 1 + z), hi = clamp(Math.sqrt(Math.max(0, L + c)), z, 1 + z);
    return ((hi ** 3 - lo ** 3) / 3 - L * (hi - lo)) / c + 1 + z - hi;
  };
  const place = cached(z => -solve(l => area(z, -l) - z, -(1 + z) * (1 + z) - 1, c + 1));
  return named(quadratic, sv({k: x => ({f: z => z <= 0 ? 0 : z >= 1 ? 1 : clamp(((x + z) ** 2 - place(z)) / c)})}));
};
/** The smallest integrated R^2 for Spearman's rho = x_6(w). */
export const rhoA = w => {
  const s = w < Math.SQRT1_2 ? 1 / (2 * w ** 4 * (1 - w * w)) : w <= 1 ? 2 / (w * w) : 2 / w;
  return named('for every v, the conditional probability of V ≤ v given U = u is linear in u, truncated to [0, 1]', centered((u, v) => {
    const b = s * v * (1 - v);
    return v <= 0 ? 0 : b <= 2 * v ? v + b * (0.5 - u) : b <= 1 / (2 * v) ? Math.max(0, Math.sqrt(2 * b * v) - b * u) : clamp(0.5 + b * (v - u));
  }));
};

// ------------------------------------------------------------------ the copula correlation ratio
/** The smallest correlation ratio for Blest's coefficient n: V has one of two values, whose mean is the regression function. */
export const nuChi = n => {
  if (n < 0) return rf(nuChi(-n));
  if (n > 0.8) return osum(1 - (5 * (1 - n)) ** 0.25, M, nuChi(0.8));
  const l = 15 * n / 16, g = u => 0.5 + l * (1 / 3 - (1 - u) ** 2);
  const area = u => l * (2 / 3 * u - 2 / 3 * (1 - (1 - u) ** 3)) + (u - u * u) / 2;  // the integral of 2g(s) - s - 1/2 over [0, u]
  return {name: 'V takes one of two values for every U, and their mean is a quadratic function of U', k: u => {
    const d = Math.sqrt(0.25 + 2 * area(u)), e = (2 * g(u) - u - 0.5) / d;
    return {a: [[(u + 0.5 - d) / 2, (1 - e) / 2], [(u + 0.5 + d) / 2, (1 + e) / 2]]};
  }};
};
/** V = U with probability p(U) and V = 1 - U otherwise: the smallest correlation ratio for a footrule of 1 - 3a^2. */
export const phiChiRight = a => symmetric({name: 'V = U or V = 1 − U, with a probability that depends on U', k: u => { const s = Math.min(u, 1 - u), p = a >= 0.5 ? 0.5 : Math.min(1, (1 - a - s) / (1 - 2 * s)); return {a: [[u, p], [1 - u, 1 - p]]}; }});
/** The smallest correlation ratio for the footrule on the two curves (x_7, y_7), with psi = 1/2, and (x_8, y_8). */
export const phiChiLeft = (t, psi, a) => {
  const r = (0.5 - a + t * psi) / Math.sin(psi), c = t * psi / (2 * a);
  const outer = v => { const x = clamp(v, 0.5 - a, 0.5 + a) - 0.5; return (x + a) / 2 + c * (Math.abs(x) - a); };
  return {name: 'V takes one of two values for the central values of U, and has a density for the outer ones', k: u => {
    if (u <= a) return {f: v => outer(v) / a};
    if (u >= 1 - a) return {f: v => (clamp(v, 0.5 - a, 0.5 + a) - 0.5 + a - outer(v)) / a};
    const angle = -solve(x => 0.5 + r * Math.sin(x) - t * x - u, -psi, psi);
    const d = r * Math.cos(angle) - t, e = r * Math.sin(angle) / d;
    return {a: [[(u + 0.5 - d) / 2, (1 - e) / 2], [(u + 0.5 + d) / 2, (1 + e) / 2]]};
  }};
};

// ------------------------------------------------------------------ divergences
/** V = U + Z modulo 1, where Z has the density d_1, d_2, ... on consecutive intervals of the lengths l_1, l_2, ..., and an atom at zero. */
export const circular = (pieces, atom = 0) => paired(shiftedBy(pieces, atom), shiftedBy([...pieces].reverse(), atom));
const shiftedBy = (pieces, atom) => {
  const G = z => { let x = 0, start = 0; for (const [length, d] of pieces) { x += d * (clamp(z, start, start + length) - start); start += length; } return x; };
  const total = G(1), F = z => { const m = Math.floor(z); return m * total + G(z - m); };
  return {name: 'V = U + Z modulo one, where Z is independent of U', k: u => ({a: atom > 0 ? [[u, atom]] : [], f: v => F(v - u) - F(-u)})};
};
/** A band of width d with independent parts on both halves. */
export const band = d => d >= 1 ? PI : named(`V = U + Z modulo one, where Z is independent of U and uniform on [0, ${num(d)}]`, circular([[d, 1 / d], [1 - d, 0]]));
/** The mass of the uniform distribution on a symmetric set D is moved to the diagonal; D(u) lists the intervals {v : (u, v) in D}. */
export const moved = (D, set) => symmetric({name: `the mass of Π ${set} is moved to the diagonal`, k: u => {
  const S = D(u), size = S.reduce((x, [lo, hi]) => x + hi - lo, 0);
  return {a: [[u, size]], f: v => v - S.reduce((x, [lo, hi]) => x + clamp(v, lo, hi) - lo, 0)};
}});
/** The largest values of rho, footrule, sigma, and rearranged rho for Silvey's coefficient d. */
export const silveyRho = d => { const e = 1 - Math.sqrt(d); return moved(u => [[0, Math.max(0, u - e)], [Math.min(1, u + e), 1]], `at the points with |u − v| > ${num(e)}`); };
/** The largest value of Gini's gamma for Silvey's coefficient d. */
export const silveyGamma = d => {
  const z = d <= 3 / 8 ? 4 - Math.sqrt(24 * d) : 4 / 3 - 2 / 3 * Math.sqrt(Math.max(0, 6 * d - 2));
  return moved(u => {
    const g = v => 2 * (Math.abs(u - 0.5) + Math.abs(v - 0.5) - Math.abs(u + v - 1) + Math.abs(u - v)) - z;
    const knots = [0, u, 1 - u, 0.5, 1].sort((x, y) => x - y), S = [];
    for (let i = 1; i < knots.length; i++) {            // the function is affine between the knots
      const [lo, hi] = [knots[i - 1], knots[i]], [x, y] = [g(lo), g(hi)];
      if (hi - lo < 1e-14 || (x < 0 && y < 0)) continue;
      const zero = lo + (hi - lo) * x / (x - y);
      S.push(x >= 0 && y >= 0 ? [lo, hi] : x >= 0 ? [lo, zero] : [zero, hi]);
    }
    return S;
  }, 'on a symmetric set that is bounded by line segments');
};
/** The largest normal-scores correlation for Silvey's coefficient d. */
export const silveyNormal = d => { const c = Math.SQRT2 * quantile(1 - d / 2); return moved(u => { const z = quantile(u); return [[0, normal(z - c)], [normal(z + c), 1]]; }, `at the points whose normal scores differ by more than ${num(c)}`); };
/** The smallest footrule for Silvey's coefficient d. */
export const silveyPhi = d => {
  if (d > 0.5) return mix([1 - d, quarters(-1)], [d, W]);
  const b = Math.sqrt(d / 2);
  if (d <= 0) return PI;
  return symmetric({name: `the mass of Π on two corner squares with the side length ${num(b)} is moved to the antidiagonal`, k: u => {
    const [lo, hi] = u < b ? [0, b] : u > 1 - b ? [1 - b, 1] : [0, 0];
    return {a: [[1 - u, hi - lo]], f: v => v - (clamp(v, lo, hi) - lo)};
  }});
};
/** The Gaussian copula. */
export const gaussian = r => { const c = Math.sqrt(1 - r * r), z = cached(quantile); return symmetric({name: `the Gaussian copula with the correlation ${num(r)}`, R: Math.abs(r), k: u => { const x = z(u); return {f: v => normal((z(v) - r * x) / c)}; }}); };
/** Every binary digit of V equals the one of U with probability (1 + r)/2, independently: singular, with the maximal correlation r. */
export const digits = (r, depth = 14) => symmetric({name: `every binary digit of V equals the one of U with probability ${num((1 + r) / 2)}, independently of the others`, R: r, k: u => ({s: v => {
  if (v >= 1) return 1;
  let x = 0, weight = 1, a = u, b = v;
  for (let j = 0; j < depth; j++) {
    a *= 2; b *= 2;
    const i = a >= 1, k = b >= 1;
    if (i) a--;
    if (k) { b--; x += weight * (i ? 1 - r : 1 + r) / 2; }
    weight *= (i === k ? 1 + r : 1 - r) / 2;
  }
  return x;
}})});

// ------------------------------------------------------------------ rank convexity and arachnitude
const twoValues = 'V takes one or two values, which depend only on |2U − 1|';
/** Given s = |2U - 1|, the largest and the smallest arachnitude for the rank convexity 1 - 16b^3(1 - b). */
export const conArachUpper = b => { const m = (b ** 3 * (1 - b)) ** 0.25; return {name: twoValues, k: u => { const s = Math.abs(2 * u - 1); return {a: s < 2 * m ? [[m - s / 2, 0.5], [m + s / 2, 0.5]] : [[s, 1]]}; }}; };
export const conArachLower = b => ({name: twoValues, k: u => { const s = Math.abs(2 * u - 1); return {a: s <= 1 - 2 * b ? [[s, 1]] : [[1 - b - (1 - s) / 2, 0.5], [1 - b + (1 - s) / 2, 0.5]]}; }});

/** The weights (w, ..., w, 1 - (n-1)w) with the sum x of their j-th powers. */
export function weights(j, x) {
  if (x >= 1) return [1];
  let n = 2;
  while (n ** (1 - j) > x) n++;
  const total = w => (n - 1) * w ** j + Math.max(0, 1 - (n - 1) * w) ** j;
  const w = solve(w => total(w) - x, 1 / n, 1 / (n - 1));
  return [...Array(n - 1).fill(w), Math.max(0, 1 - (n - 1) * w)].filter(p => p > 1e-9);
}
/** Weights with the largest entry q. */
export function weightsMax(q) {
  const n = Math.floor(1 / q + 1e-9), rest = 1 - n * q;
  return rest > 1e-9 ? [...Array(n).fill(q), rest] : Array(n).fill(q);
}
