// The page of the exact regions: the frame of the explorer, and below it all formulas, for
// reading, printing, and searching without JavaScript. The explorer copies its formulas and
// symbols from there. The formulas come from data.json, which is written from the LaTeX source
// of the article by its script make_page_data.py.
import fs from 'node:fs';
import katex from 'katex';

/** The address of the article, for example https://arxiv.org/abs/2601.00000, once it is online. */
export const ARTICLE = null;

export const data = JSON.parse(fs.readFileSync(new URL('./data.json', import.meta.url), 'utf8'));
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
const tex = (s, displayMode = false) => katex.renderToString(s, {displayMode, macros: {...data.macros}, throwOnError: true, strict: 'error', trust: false});
/** Text with formulas between dollar signs. */
const text = s => s.split('$').map((part, i) => i % 2 ? tex(part) : esc(part.replace(/'/g, '’'))).join('');
const plain = s => s.replace(/'/g, '’').replace('$R^2$', 'R²').replace('$\\xi$', 'ξ');

const MEANING = {
  beta: 'Compares the probabilities that $U$ and $V$ lie on the same side and on different sides of their medians.',
  rho: 'The correlation of $U$ and $V$.',
  tau: 'The probability of concordance minus the probability of discordance of two independent copies of $(U,V)$.',
  phi: 'A function of the expected distance between $U$ and $V$.',
  gamma: 'Combines the expected distances between $U$ and $V$ and between $U$ and $1-V$.',
  nu: 'A version of Spearman’s rho that gives more weight to small values of $U$.',
  eta: 'The mean of Blest’s coefficients of $(U,V)$ and of $(V,U)$.',
  rhoN: 'The correlation of the normal scores $\\PhiN^{-1}(U)$ and $\\PhiN^{-1}(V)$.',
  arach: 'The correlation of $(2U-1)^2$ and $(2V-1)^2$. It is large if extreme values of $U$ occur together with extreme values of $V$.',
  con: 'Up to a constant factor, the correlation of $(2U-1)^2$ and $V$. It is large if extreme values of $U$ occur together with large values of $V$.',
  xi: 'The normalized mean squared difference between the conditional distribution functions and those under independence.',
  omega: 'Combines the values of $\\xi$ for $(U,V)$ and for $(V,U)$.',
  zeta: 'The normalized mean absolute difference between the conditional distribution functions and those under independence.',
  A: 'The proportion of the variance of the indicator of $\\{V\\le v\\}$ that is explained by $U$, averaged over $v$.',
  chi: 'The proportion of the variance of $V$ that is explained by $U$.',
  sigma: 'The normalized mean distance between $C$ and the independence copula.',
  kappa: 'The normalized largest distance between $C$ and the independence copula.',
  R: 'The largest correlation of a function of $U$ and a function of $V$.',
  L: 'A function of the mutual information of $U$ and $V$.',
  H: 'A calibrated version of the Hellinger distance to independence.',
  S: 'The total variation distance to independence.',
  rhoup: 'Spearman’s rho of the stochastically increasing rearrangement of $C$.',
  xiplus: 'The part of $\\xi$ that comes from increasing dependence.',
};
/** The letters for the values in the table of the known regions, as in the article. */
const VALUES = {beta: 'b', rho: 'r', tau: 't', gamma: 'g', phi: 'p', nu: 'n', eta: 'e', arach: 'a', xi: 'x', zeta: 'z', rhoup: 'y'};
const coefficient = Object.fromEntries(data.coefficients.map(c => [c.key, c]));
const symbol = key => tex(coefficient[key].tex);
const functions = Object.fromEntries(data.functions.map(f => [f.symbol, f]));

const definition = c => {
  const helper = {xiplus: '\\widehat C(u,v)', L: 'E(C)', H: 'B(C)'}[c.key];
  const one = c.key === 'R' ? 'It equals one, for example, if a non-constant function of $U$ coincides with a function of $V$.' : `It equals one if and only if ${c.one}.`;
  return `<div class="er-coefficient" id="coefficient-${c.key}" data-name="${esc(plain(c.name))}"><p class="er-coefficient-name">${tex(c.tex)} <span>${text(c.name[0].toUpperCase() + c.name.slice(1))}</span></p>
<div class="er-display">${tex(c.definition, true)}</div>${helper ? `<div class="er-display">${tex(data.helpers[helper], true)}</div>` : ''}<p>${text(MEANING[c.key])} ${text(one)} ${c.zero ? 'It vanishes only for the independence copula.' : ''}</p></div>`;
};
const auxiliary = symbols => symbols.length ? `<p class="er-with">with</p><div class="er-functions">${symbols.map(s => `<div class="er-display" data-function="${esc(s)}">${tex(functions[s].tex, true)}${functions[s].domain ? `<span class="er-domain">for ${text(functions[s].domain)}</span>` : ''}</div>`).join('')}</div>` : '';
const links = pairs => `<p class="er-links">${pairs.map(p => { const [x, y] = p.split('-'); return `<a href="#${p}" aria-label="Explore the region of ${esc(plain(coefficient[x].name))} and ${esc(plain(coefficient[y].name))}">${tex(`(${coefficient[x].tex},${coefficient[y].tex})`)}</a>`; }).join(' ')}</p>`;
const theorem = t => {
  const used = data.functions.map(f => f.symbol).filter(s => t.rows.some(r => r.uses.includes(s)));
  return `<section class="er-theorem" id="theorem-${t.number.replace('.', '-')}" data-theorem="${esc(plain(t.name))}"><h3>Theorem ${t.number}. ${text(t.name)}</h3>
${t.rows.map(r => `<div class="er-row" data-pairs="${r.pairs.join(' ')}" data-uses="${esc(r.uses.join('|'))}"${r.in ? ` data-in="${r.in}"` : ''}>${links(r.pairs)}<div class="er-display">${tex(r.tex, true)}</div></div>`).join('\n')}
${auxiliary(used)}</section>`;
};
const names = a => a.length > 1 ? a.slice(0, -1).join(', ') + (a.length > 2 ? ',' : '') + ' and ' + a.at(-1) : a[0];
const reference = key => { const r = data.references[key], title = esc(r.title); return `<span class="er-reference">${esc(names(r.authors))}: ${r.url ? `<a href="${esc(r.url)}">${title}</a>` : title}. ${esc(r.venue)}${r.year ? ` (${esc(r.year)})` : ''}.</span>`; };
const known = k => {
  const [x, y] = k.pair.split('-'), value = c => k.pair === 'beta-eta' && c === 'eta' ? 'r' : VALUES[c];
  return `<tr data-pairs="${k.pair}"><td>${links([k.pair])}</td><td>${k.bounds.map(b => `<p>${text(b)}</p>`).join('')}<p class="er-letters">${text(`for $${value(x)}=${coefficient[x].tex}(C)$ and $${value(y)}=${coefficient[y].tex}(C)$`)}</p></td><td>${k.references.map(reference).join(' ')}</td></tr>`;
};

const gradient = () => {                                  // the colours of app.js for the densities 0, 1/2, 1, 2, 4, and infinity
  const ticks = [['0', 0], ['½', 29.3], ['1', 50], ['2', 75], ['4', 93.7]];
  return `<span class="er-bar">${ticks.map(([t, x]) => `<i style="left:${x}%">${t}</i>`).join('')}</span>`;
};

export function renderExactRegions(url) {
  const total = data.theorems.reduce((n, t) => n + t.rows.reduce((m, r) => m + r.pairs.length, 0), 0), all = total + data.known.length;
  const article = ARTICLE ? `<a href="${esc(ARTICLE)}">the article</a>` : 'the article';
  const title = 'Exact regions of rank correlation coefficients';
  const description = `The ${all} pairs of rank correlation coefficients with an explicit exact region, and the copulas on the boundaries, to explore in the browser.`;
  const body = `<link rel="stylesheet" href="${url('assets/exact-regions/style.css')}">
<div class="er-page"><header class="er-head"><div class="eyebrow">Interactive atlas</div><h1>Exact regions of rank correlation coefficients</h1>
<p class="lead">Which pairs of values can two coefficients take for the same copula? For ${all} pairs of ${data.coefficients.length} coefficients there is an answer in closed form. Choose a pair, move along the boundary of its region, and look at the copulas there.</p></header>
<noscript><p class="reading-note">The explorer needs JavaScript. All formulas are listed <a href="#formulas">below</a>.</p></noscript>
<div id="explorer" class="er" hidden>
<section class="er-panel er-choose"><h2><span class="er-step">1</span> Choose two coefficients</h2>
<div class="er-selects"><label>Horizontal axis<select id="er-x"></select></label><button type="button" id="er-swap" aria-label="Exchange the axes" title="Exchange the axes">⇄</button><label>Vertical axis<select id="er-y"></select></label></div>
<div id="er-matrix"></div>
<p class="er-legend"><span><i class="er-swatch er-swatch-new"></i> new</span> <span><i class="er-swatch er-swatch-known"></i> known</span> <span><i class="er-swatch"></i> left open</span> <span class="er-key-dot"><i class="er-swatch er-swatch-dot"></i> the copula of step 3</span></p></section>
<section class="er-panel er-region"><h2><span class="er-step">2</span> Move along the boundary</h2>
<div id="er-plot"></div><p id="er-bounds"></p>
<div id="er-moving"><div class="er-slider"><button type="button" id="er-play" aria-pressed="false" aria-label="Move along the boundary automatically"></button><input id="er-t" type="range" min="0" max="1" step="0.001" aria-label="Position on this part of the boundary"></div>
<div id="er-arcs" role="radiogroup" aria-label="Part of the boundary"></div></div></section>
<section class="er-panel er-inspect" id="er-copula"><h2><span class="er-step">3</span> Inspect the copula</h2>
<div class="er-square"><span class="er-axis er-axis-v">v</span><canvas id="er-picture" role="img" aria-label="Density of the copula on the unit square"></canvas><span class="er-axis er-axis-u">u</span></div>
<div class="er-modes"><div role="group" aria-label="Kind of picture"><button type="button" data-mode="density" aria-pressed="true">Density</button><button type="button" data-mode="points" aria-pressed="false">1000 random points</button></div>
<div id="er-scale">${gradient()}<span class="er-line"><i></i> mass on a curve</span></div></div>
<p id="er-name"></p><p id="er-note"></p></section>
<section class="er-panel er-numbers"><h2>All coefficients of this copula</h2><div id="er-values"></div>
<p class="er-small">The two chosen values are exact on the attained parts of the boundary. All other values are computed on a grid and rounded, with errors of about 0.01.</p></section>
<section class="er-panel er-formula"><h2 id="er-title"></h2><div id="er-formula"></div></section>
<div id="er-tip" role="status" hidden></div>
</div>
<div class="reading-note">The regions are stated and proved in ${article}, and Lean has checked all ${total} new ones. The pictures and numbers of the explorer are computed in the browser and are not part of the proofs.</div>
<section id="formulas" class="er-formulas"><h2>All formulas</h2>
<p>Here, $(U,V)$ is a random vector whose distribution function is the copula $C$. We write $h_C(u,v)$ for the conditional probability of $V\\le v$ given $U=u$, and $C^\\T(u,v)=C(v,u)$. The function $\\PhiN$ is the standard normal distribution function, $\\mathcal F$ is the class of measurable functions with $\\int_0^1f(x)\\de x=0$ and $\\int_0^1f(x)^2\\de x=1$, and $\\mathcal G$ is the class of bounded measurable functions on $[0,1]^2$. The exact region of two coefficients $A$ and $B$ is $\\RR_{A,B}=\\{(A(C),B(C)):\\ C\\in\\CC\\}$ for the set $\\CC$ of all copulas.</p>
<h3 id="coefficients">The ${data.coefficients.length} coefficients</h3><div class="er-coefficients">${data.coefficients.map(definition).join('\n')}</div>
<h3 id="new-regions">The ${total} new regions</h3>${data.theorems.map(theorem).join('\n')}
<h3 id="known-regions">The ${data.known.length} known regions</h3><p>The bounds hold for the second coefficient, for every value of the first one, and they are attained.</p>
<div class="er-scroll"><table class="er-known-table"><thead><tr><th>Pair</th><th>Sharp bounds</th><th>Reference</th></tr></thead><tbody>${data.known.map(known).join('\n')}</tbody></table></div></section></div>
<script type="module" src="${url('assets/exact-regions/app.js')}"></script>`;
  const written = body.replace(/(<p>Here, )([\s\S]*?)(<\/p>)/, (_, a, b, c) => a + text(b) + c);
  const search = [title, description, ...data.coefficients.map(c => plain(c.name)), ...data.theorems.map(t => plain(t.name)), ...Object.values(data.references).flatMap(r => [...r.authors, r.title])].join(' ');
  return {title, description, body: written, text: search};
}
