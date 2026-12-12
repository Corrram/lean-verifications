// The Lean version of a Leanify-certified article: every definition and every claim
// that Leanify reads, as Lean states it, in the order of the article, each with the
// place of its proof. It is made from the certificate's report
// (`article.leanify.json`), so it shows exactly what was certified. It is a listing to
// read, as Lean prints the statements; the files that Lean checks are those of
// `Papers/<paper>/Source`.

const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const short = name => String(name ?? '').split('.').pop();
const indent = code => String(code).split('\n').map(l => '  ' + l).join('\n');
const capital = s => s.charAt(0).toUpperCase() + s.slice(1);

/**
 * Lean code as HTML, with every name of a definition of the article made into `link(name)`.
 * A name that the code itself binds (`∀ (e : ℝ)`, `fun d =>`) is a variable there, not the
 * definition.
 */
export function linkDefinitions(code, names, link) {
  const bound = new Set();
  for (const m of String(code).matchAll(/(?:∀|∃!?|fun|λ|∫)\s*((?:\([^()]*\)\s*)+|[A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)/g))
  for (const group of m[1].startsWith('(') ? m[1].matchAll(/\(([^():]*)/g) : [[, m[1]]])
    for (const v of group[1].trim().split(/\s+/)) bound.add(v);
  let out = '', at = 0;
  for (const m of String(code).matchAll(/[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*/g)) {
    out += esc(code.slice(at, m.index));
    out += names.has(m[0]) && !bound.has(m[0]) ? link(m[0]) : esc(m[0]);
    at = m.index + m[0].length;
  }
  return out + esc(code.slice(at));
}

/** The declaration that holds the argument: an entry of the certificate that only hands
    over to one lemma (`exact Bridge.claim7`) is followed to that lemma. */
export function argumentOf(name, proofs) {
  const p = proofs[name];
  if (!p) return null;
  const next = p.uses.length === 1 && p.code.split('\n').length <= 8 ? proofs[p.uses[0]] : null;
  return next ? {name: p.uses[0], ...next} : {name, ...p};
}

/**
 * The sections of the Lean version, in the order of the article. A section is a result,
 * its proof, or a stretch of running text; `headings` maps the label of a result to its
 * printed heading (`{text, html}`). An item is a definition or a claim.
 */
export function leanSections(report, {headings = {}, proofs = {}} = {}) {
  const sections = [];
  let last = null;
  for (const s of report.sentences) {
    if (s.outcome !== 'compiled' || !((s.definitions ?? []).length + (s.claims ?? []).length)) continue;
    let section = sections.at(-1);
    if (!section || section.env !== s.env) {
      const named = headings[s.label];
      const result = s.environment !== 'text' && s.environment !== 'proof';
      if (result) last = {label: s.label, title: named?.text ?? `${capital(s.environment)} ${s.label}`, html: named?.html};
      section = result ? {env: s.env, kind: 'result', label: s.label, title: last.title, html: last.html, items: []}
        : s.environment === 'proof' ? {env: s.env, kind: 'proof', label: '', title: last ? `Proof of ${last.title}` : 'Proof', html: last?.html ? `Proof of ${last.html}` : undefined, items: []}
        : {env: s.env, kind: 'text', label: '', title: 'Running text', items: []};
      // (running text is one environment for the whole article: the place in the list names a section)
      section.id = sections.length + 1;
      sections.push(section);
    }
    const proof = item => {
      const entry = short(item.justification);
      return {entry: item.justification ?? '', argument: argumentOf(entry, proofs), record: proofs[entry] ?? null};
    };
    for (const i of s.definitions ?? []) {
      const d = report.definitions[i];
      section.items.push({kind: 'definition', index: i, sentence: s.index, line: s.line, name: d.name, symbol: d.symbol || d.name,
        code: d.undefined ? `-- ${d.name}: used by the article, not defined in it` : `def ${d.name} :=\n${indent(d.lean)}`, ...proof(d)});
    }
    for (const k of s.claims ?? []) {
      const c = report.claims[k];
      section.items.push({kind: 'claim', index: k, sentence: s.index, line: s.line, role: c.role, status: c.status, reading: c.reading,
        premises: c.premises, code: `theorem claim${k} :\n${indent(c.lean)}`, ...proof(c)});
    }
  }
  return sections;
}

const verified = {text: 'proved, derived from the claims it cites', companion: 'proved', quoted: 'quoted from the literature and assumed',
  unverified: 'not verified', refuted: 'false as stated, refuted'};
const where = item => item.argument ? `${item.argument.file}, line ${item.argument.line} (${item.argument.name})` : item.entry;

/** The Lean version as one text, in Lean's syntax, for reading and for download. */
export function leanText(report, sections, {title, paperId, sourceURL = ''}) {
  const claims = report.claims.length, proved = report.claims.filter(c => c.status === 'text' || c.status === 'companion').length;
  const out = [`/-
${title}

The Lean version of the article: its ${report.definitions.length} definitions and the ${claims} claims that Leanify ${report.leanify}
reads from the LaTeX source (pin ${report.sourceHash}), as Lean states them, in the order of the
article. ${proved} of the ${claims} claims are proved; the axioms of the certificate are ${report.axioms.join(', ')}.

This file is a listing for reading: the statements are printed by Lean, and the proofs are
named, not repeated. The files that Lean checks are in Papers/${paperId}/Source${sourceURL ? `\n(${sourceURL})` : ''}:
\`claimK\` below is \`${report.namespace}.claimK\` there, and \`Certified.lean\` proves all of them.
-/`];
  for (const section of sections) {
    out.push(`\n/-! ## ${section.title}${section.label ? ` (${section.label})` : ''} -/`);
    for (const item of section.items) {
      const head = item.kind === 'definition' ? `Definition ${item.index} (line ${item.line}). Well defined: ${where(item)}`
        : `Claim ${item.index}, ${item.role} (line ${item.line}): ${verified[item.status]}${item.premises.length ? `, from claim${item.premises.length > 1 ? 's' : ''} ${item.premises.join(', ')}` : ''}. ${item.status === 'refuted' ? 'Refutation' : 'Proof'}: ${where(item)}`;
      out.push(`\n/-- ${head} -/\n${item.code}`);
    }
  }
  return out.join('\n') + '\n';
}

/** The Lean version as a page beside the reader. `reading(tex)` renders a formal reading. */
export function renderLeanVersion(report, sections, {title, paperId, assets, links, reader, home = '', source = '', download, reading, symbol}) {
  const n = (k, word) => `${k} ${word}${k === 1 ? '' : 's'}`;
  const place = p => source ? `<a href="${esc(source + p.file + '#L' + p.line)}" rel="noopener">${esc(p.file.split('/').pop())}, line ${p.line}</a>` : `${esc(p.file)}, line ${p.line}`;
  const proofLine = item => {
    const word = item.kind === 'definition' ? 'Well defined' : item.status === 'refuted' ? 'Refuted' : item.status === 'quoted' ? 'Assumed' : 'Proved';
    if (!item.argument) return item.entry ? `<p class="lm-small">${word}: <code>${esc(item.entry)}</code></p>` : '';
    const record = item.record && item.argument.name !== short(item.entry) ? ` · certificate entry <code>${esc(short(item.entry))}</code>, ${place(item.record)}` : '';
    return `<p class="lm-small">${word} by <code>${esc(item.argument.name)}</code>, ${place(item.argument)}${record}</p>`;
  };
  // the definitions of the article that a statement uses lead to them
  const definitions = new Map(report.definitions.map((d, i) => [d.name, i]));
  const names = new Set(definitions.keys());
  const linked = item => {
    const own = item.kind === 'definition' ? item.name : null;
    const [head, ...body] = item.code.split('\n');
    return esc(head) + (body.length ? '\n' + linkDefinitions(body.join('\n'), names, name => name === own ? esc(name) : `<a class="lm-def" href="#definition-${definitions.get(name)}">${esc(name)}</a>`) : '');
  };
  const itemHTML = item => `<article class="lv-item" id="${item.kind}-${item.index}">
    <p class="lm-kicker">${item.kind === 'definition' ? `Definition of ${symbol(item.symbol)}` : `Claim ${item.index} · ${esc(item.role)}`} ·
      <a href="${esc(reader)}#sentence-${item.sentence + 1}">sentence ${item.sentence + 1}, line ${item.line}</a>${item.kind === 'claim' ? ` <span class="lm-pill lm-${item.status}"><span class="lm-dot lm-${item.status}" aria-hidden="true"></span>${esc(capital(verified[item.status]))}</span>` : ''}</p>
    ${item.kind === 'claim' ? `<div class="lm-reading">${reading(item.reading)}</div>` : ''}
    <pre class="lm-code"><code>${linked(item)}</code></pre>
    ${item.kind === 'claim' && item.premises.length ? `<p class="lm-small">From ${item.premises.map(j => `<a href="#claim-${j}">claim ${j}</a>`).join(', ')}.</p>` : ''}
    ${proofLine(item)}</article>`;
  const results = sections.filter(section => section.kind === 'result');
  const proved = report.claims.filter(c => c.status === 'text' || c.status === 'companion').length;
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · Lean version · Leanify</title>
${assets.icon ? `<link rel="icon" href="${esc(assets.icon)}" type="image/svg+xml">` : ''}${assets.styles.map(href => `<link rel="stylesheet" href="${esc(href)}">`).join('')}</head>
<body class="lm-compiled lv-page"><a class="lm-skip" href="#lv-main">Skip to the Lean version</a>
<header class="lm-bar">${home ? `<a class="lm-brand" href="${esc(home)}" title="All Leanify-certified articles">Leanify</a>` : '<span class="lm-brand">Leanify</span>'}<span class="lm-title">${esc(title)}: Lean version</span>
<nav class="lm-links">${links.map(l => `<a href="${esc(l.href)}">${esc(l.label)}</a>`).join('')}</nav></header>
<main id="lv-main" class="lv-main" tabindex="-1">
<section class="lm-summary"><p class="lm-kicker">The article as Lean states it</p>
<p>Every definition and every claim that Leanify reads from <code>Papers/${esc(paperId)}/Source/article.tex</code>, in the order of the article: ${n(report.definitions.length, 'definition')} and ${n(report.claims.length, 'claim')}, of which ${proved} ${proved === 1 ? 'is' : 'are'} proved. No statement is written by hand. Each one is printed by Lean, and names the Lean proof that the kernel checks.</p>
<p class="lm-small">What Leanify does not read (most sentences of the printed proofs and of the remarks) makes no claim and is not here. <a href="${esc(download)}">Download as one file</a> (a listing to read; the files that Lean checks are in the <a href="${esc(source)}Papers/${esc(paperId)}/Source" rel="noopener">repository</a>).</p>
${results.length ? `<details class="lm-results" open><summary>Results <span class="lm-count">${results.length}</span></summary><ul>${results.map(section => `<li><a href="#lv-${section.id}">${section.html ?? esc(section.title)}</a><span class="lm-small">${n(section.items.filter(i => i.kind === 'claim').length, 'claim')}</span></li>`).join('')}</ul></details>` : ''}</section>
${sections.map(section => `<section class="lv-section lv-${section.kind}" id="lv-${section.id}"><h2>${section.html ?? esc(section.title)}${section.label ? ` <a class="lv-back" href="${esc(reader)}#article-${esc(section.label.replace(/[^A-Za-z0-9]+/g, '-'))}">in the article</a>` : ''}</h2>
${section.items.map(itemHTML).join('\n')}</section>`).join('\n')}
</main></body></html>`;
}
