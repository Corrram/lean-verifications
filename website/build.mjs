import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import MarkdownIt from 'markdown-it';
import texmath from 'markdown-it-texmath';
import katex from 'katex';
import { parse } from 'smol-toml';
import { renderCompanion, validateCompanion } from './companion-page.mjs';
import { fullArticle, renderFullArticle } from './article-companion.mjs';
import { renderBlestReader } from './blest-reader.mjs';
import { buildCompiledReader, copyReaderFiles } from './compiled-reader.mjs';
import { readerFolder } from './reader-package.mjs';
import { sourceLinkRewriter } from './source-links.mjs';
import { renderExactRegions } from './exact-regions/page.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '..');
const out = path.join(root, 'dist');
const base = process.env.SITE_BASE ?? '/lean-verifications/';
if (!/^\/(?:[\w-]+\/)*$/.test(base)) throw new Error('SITE_BASE must be an absolute directory path');
const sha = process.env.SOURCE_SHA || execFileSync('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' }).trim();
if (!/^[a-f0-9]{40}$/.test(sha)) throw new Error('SOURCE_SHA must be a full commit SHA');
const repo = 'https://github.com/Corrram/lean-verifications';
const source = `${repo}/blob/${sha}/`;
const mirrorRevision = parse(fs.readFileSync(path.join(root, 'lakefile.toml'), 'utf8')).require.find((p) => p.name === 'leanify').rev;
const mirrorSource = `https://github.com/Corrram/leanify/blob/${mirrorRevision}/`;
const url = (p = '') => base + p;
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const read = (p) => fs.readFileSync(path.join(root, p), 'utf8');
const write = (p, text) => { const dest = path.join(out, p); fs.mkdirSync(path.dirname(dest), { recursive: true }); fs.writeFileSync(dest, text); };
const copyArticleFigures=(data,directory,route)=>{
  for(const figure of Object.values(data.figureAssets)){
    const file=path.resolve(root,directory,figure.rendered);
    if(!file.startsWith(path.resolve(root,directory)+path.sep)||!fs.existsSync(file))throw new Error('Missing pinned figure rendering: '+figure.rendered);
    const target=path.join(out,route,'images',figure.filename);
    fs.mkdirSync(path.dirname(target),{recursive:true});fs.copyFileSync(file,target);
  }
};
const md = new MarkdownIt({ html: false, linkify: true }).use(texmath, { engine: katex, delimiters: 'dollars', katexOptions: { throwOnError: true, strict: 'error', trust: false } });
const companion = validateCompanion(JSON.parse(read('examples/paper-bridge/blest-bound.json')));
const fullArticleEvidence = JSON.parse(read('examples/paper-bridge/article-evidence.json'));
const fullArticleData = fullArticle({
  source: read('examples/paper-bridge/source/article.tex'),
  bibliography: read('examples/paper-bridge/source/exact-blest-regions.bbl'),
  mapping: read('examples/paper-bridge/article-map.json'), evidence: fullArticleEvidence,
  assetBytes: Object.fromEntries(Object.keys(fullArticleEvidence.assets).map(name => {
    const directory = path.resolve(root, 'examples/paper-bridge');
    const file = path.resolve(directory, name);
    if (!file.startsWith(directory + path.sep)) throw new Error('Unsafe article asset path');
    return [name, fs.readFileSync(file)];
  })),
});
const additionalArticles = fs.readdirSync(path.join(root, 'examples/articles'), {withFileTypes:true})
  .filter(entry=>entry.isDirectory()&&fs.existsSync(path.join(root,'examples/articles',entry.name,'article-map.json')))
  .map(entry=>{
    const directory=`examples/articles/${entry.name}`;
    const evidence=JSON.parse(read(directory+'/article-evidence.json'));
    const mapping=read(directory+'/article-map.json'),config=JSON.parse(mapping);
    if(!/^[-a-z0-9]+$/.test(config.id)||config.paperId!==entry.name)throw new Error('Unsafe article identity');
    const assetBytes=Object.fromEntries(Object.keys(evidence.assets).map(name=>{
      const file=path.resolve(root,directory,name);
      if(!file.startsWith(path.resolve(root,directory)+path.sep))throw new Error('Unsafe article asset path');
      return [name,fs.readFileSync(file)];
    }));
    return {directory,evidence,data:fullArticle({source:read(directory+'/'+config.source),bibliography:read(directory+'/'+config.bibliography),mapping,evidence,assetBytes})};
  });
const articleRouteByPaper = new Map([[companion.paperId,companion.id],...additionalArticles.map(({data})=>[data.config.paperId,data.config.id])]);
// Articles whose LaTeX source Leanify compiles and certifies (`Papers/<paper>/Source`).
// Their readers are the `/leanify/` section; the companions of the original articles
// are a section of their own (`/companions/`).
const leanifyReader = Boolean(readerFolder(root));
// An article without a companion is listed when its source folder is complete in itself
// (`article.bbl` and `reader.json` beside `article.tex`, see compiled-reader.mjs).
const certifiedOnly = fs.readdirSync(path.join(root, 'Papers'), {withFileTypes: true})
  .filter((d) => d.isDirectory() && !articleRouteByPaper.has(d.name)
    && ['article.leanify.json', 'article.bbl', 'reader.json'].every((f) => fs.existsSync(path.join(root, 'Papers', d.name, 'Source', f))))
  .map((d) => [d.name, undefined]);
const leanifyArticles = !leanifyReader ? [] : [[companion.paperId, companion.id], ...additionalArticles.map(({data}) => [data.config.paperId, data.config.id])]
  .filter(([paperId]) => fs.existsSync(path.join(root, 'Papers', paperId, 'Source', 'article.leanify.json')))
  .concat(certifiedOnly)
  // (`id` is the companion's; the address is the article's own if `reader.json` names one)
  .map(([paperId, companionId]) => {
    const meta = path.join(root, 'Papers', paperId, 'Source', 'reader.json');
    const slug = (fs.existsSync(meta) ? JSON.parse(fs.readFileSync(meta, 'utf8')).id : undefined) ?? companionId;
    if (!slug || !/^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(slug)) throw new Error(`${paperId}: the id of reader.json must be lowercase words joined by hyphens`);
    return {paperId, id: companionId ?? slug, slug, route: `leanify/${slug}/`, companion: Boolean(companionId)};
  });
if (new Set(leanifyArticles.map((a) => a.slug)).size !== leanifyArticles.length) throw new Error('Two Leanify articles have the same address');
const leanifyRouteByPaper = new Map(leanifyArticles.map((a) => [a.paperId, a.route]));
const chapters = [
  ['copulas', 'Copulas & conventions', 'Probability measures, distribution functions, and the basic examples.'],
  ['measures', 'Dependence measures', 'The normalizations and directions behind the rank coefficients.'],
  ['regions', 'Attainable regions', 'Bounds, extremizers, and what an exact region requires.'],
  ['verification', 'Reading a verification', 'Coverage, hypotheses, axiom reports, and reproducible snapshots.'],
];
const papers = fs.readdirSync(path.join(root, 'Papers'), { withFileTypes: true })
  .filter((d) => d.isDirectory() && fs.existsSync(path.join(root, 'Papers', d.name, 'paper.toml')))
  .map((d) => {
    const p = parse(read(`Papers/${d.name}/paper.toml`));
    if (p.id !== d.name || !/^[A-Za-z][A-Za-z0-9]*$/.test(p.id)) throw new Error(`Invalid paper identifier: ${d.name}`);
    if (!['scaffold', 'in-progress', 'complete-for-scope'].includes(p.verification_status)) throw new Error(`Unknown verification status: ${p.id}`);
    if (p.version_warning !== undefined && (typeof p.version_warning !== 'string' || !p.version_warning.trim())) throw new Error(`Invalid version warning: ${p.id}`);
    if (p.source_discrepancies !== undefined && (!Array.isArray(p.source_discrepancies) || p.source_discrepancies.some((d) => ['version', 'unverified_claim', 'evidence', 'verified_instead'].some((key) => typeof d[key] !== 'string' || !d[key].trim())))) throw new Error(`Invalid source discrepancy: ${p.id}`);
    p.verified_declarations = [...new Set(read(`Papers/${p.id}/${p.coverage}`).split('\n')
      .filter((line) => /^\|.*\|\s*verified\s*\|/.test(line))
      .flatMap((line) => [...line.matchAll(/`(Papers\.[A-Za-z0-9_.]+)`/g)].map((m) => m[1])))];
    return p;
  }).sort((a, b) => (a.arxiv || '').localeCompare(b.arxiv || '') || a.id.localeCompare(b.id));
const status = (p) => ({ scaffold: 'Scaffold', 'in-progress': 'In progress', 'complete-for-scope': 'Complete for stated scope' }[p.verification_status]);
const badge = (p) => `<span class="badge ${p.verification_status}">${esc(status(p))}</span>`;
const sourceNotice = (p) => {
  const discrepancies = p.source_discrepancies || [];
  if (!p.version_warning && !discrepancies.length) return '';
  return `<aside class="source-notice" aria-label="Source-version caveats"><h2>Source version and correction notices</h2>${p.version_warning ? `<p class="version-warning">${esc(p.version_warning)}</p>` : ''}${discrepancies.map((d) => `<div class="source-discrepancy"><h3>${esc(d.version)}: literal claim not verified</h3><p><strong>Printed claim:</strong> ${esc(d.unverified_claim)}</p><p><strong>Evidence:</strong> ${esc(d.evidence)}</p><p><strong>Verified replacement:</strong> ${esc(d.verified_instead)}</p></div>`).join('')}<p class="source-notice-link"><a href="#verification-map">Inspect the result-by-result verification map →</a></p></aside>`;
};
const api = (module) => url(`api/${module.replaceAll('.', '/')}.html`);
const declarationIndexPath = path.join(root, 'docbuild/.lake/build/doc/declarations/declaration-data.bmp');
const declarations = fs.existsSync(declarationIndexPath)
  ? JSON.parse(fs.readFileSync(declarationIndexPath, 'utf8')).declarations : {};
const renderCode = md.renderer.rules.code_inline;
md.renderer.rules.code_inline = (tokens, idx, options, env, renderer) => {
  const name = tokens[idx].content;
  const code = renderCode(tokens, idx, options, env, renderer);
  const target = declarations[name]?.docLink?.replace(/^\//, '');
  if (!name.startsWith('Papers.') || !target || /^[a-z]+:/i.test(target) || target.includes('..')) return code;
  return `<a href="${esc(url(`api/${target}`))}">${code}</a>`;
};
// dist is generated output owned by this builder. Resolve and check before removal.
if (path.resolve(out) !== path.join(path.resolve(root), 'dist')) throw new Error('Unsafe output directory');
fs.mkdirSync(out, { recursive: true });
for (const entry of fs.readdirSync(out)) {
  const target = path.resolve(out, entry);
  if (path.dirname(target) !== out) throw new Error('Unsafe generated output path');
  fs.rmSync(target, { recursive: true, force: true });
}
const searchIndex = [];
const nav = (active) => `<aside class="sidebar" id="navigation">
  <a class="brand" href="${url()}"><span class="brand-mark" aria-hidden="true">∂</span><span>lean-verifications<small>Mathematical handbook</small></span></a>
  <nav aria-label="Main navigation">
    <a class="nav-home ${active === '' ? 'active' : ''}" ${active === '' ? 'aria-current="page"' : ''} href="${url()}">Overview</a>
    <p class="nav-label">The handbook</p>
    ${chapters.map(([slug, title], i) => `<a class="${active === slug ? 'active' : ''}" ${active === slug ? 'aria-current="page"' : ''} href="${url(`handbook/${slug}/`)}"><span class="nav-number">0${i + 1}</span>${esc(title)}</a>`).join('')}
    <a class="${active === 'exact-regions' ? 'active' : ''}" ${active === 'exact-regions' ? 'aria-current="page"' : ''} href="${url('exact-regions/')}"><span class="nav-number" aria-hidden="true">◆</span>Explore exact regions</a>
    <p class="nav-label">The formal library</p>
    <a class="${active === 'leanify' ? 'active' : ''}" href="${url('leanify/')}">Leanify-certified articles <span class="nav-count">${leanifyArticles.length}</span></a>
    <a class="${active === 'companions' ? 'active' : ''}" href="${url('companions/')}">Article companions</a>
    <a class="${active === 'papers' || active.startsWith('paper:') ? 'active' : ''}" href="${url('papers/')}">Article supplements <span class="nav-count">${papers.length}</span></a>
    <a href="${url('api/')}" data-api-link>Lean API reference <span aria-hidden="true">↗</span></a>
    <a href="${url('search/')}">Search the collection</a>
    <p class="nav-label">Contribute & reproduce</p>
    <a href="${source}docs/ADDING_A_PAPER.md">Add an article <span aria-hidden="true">↗</span></a>
    <a href="${repo}">Source on GitHub <span aria-hidden="true">↗</span></a>
  </nav>
  <div class="sidebar-foot"><span class="version-dot"></span> Lean ${esc(read('lean-toolchain').trim().split(':v')[1])}<br><span>Open mathematics. Explicit scope.</span></div>
</aside>`;

function page(route, title, body, { active = '', label = 'Handbook', description = title, sourcePath = 'README.md' } = {}) {
  const canonical = `https://corrram.github.io${url(route)}`;
  write(`${route}index.html`, `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · lean-verifications</title><meta name="description" content="${esc(description)}">
<link rel="canonical" href="${canonical}"><meta name="theme-color" content="#152d3b">
<link rel="icon" href="${url('assets/favicon.svg')}" type="image/svg+xml">
<link rel="stylesheet" href="${url('assets/katex/katex.min.css')}"><link rel="stylesheet" href="${url('assets/style.css')}">
<script defer src="${url('assets/site.js')}"></script></head>
<body data-base="${base}"><a class="skip-link" href="#main">Skip to content</a>${nav(active)}
<div class="page-shell"><header class="topbar"><button class="menu-toggle" aria-expanded="false" aria-controls="navigation">☰ <span>Menu</span></button><span class="breadcrumb">Research supplements <span>/</span> ${esc(label)}</span><a class="search-link" href="${url('search/')}"><span aria-hidden="true">⌕</span> Search <kbd>/</kbd></a></header>
<main id="main" tabindex="-1">${body}</main>
<footer><span>lean-verifications · Marcus Rockel & collaborators</span><span><a href="${source}${sourcePath}">Page source</a> · <a href="${repo}/tree/${sha}">Snapshot ${sha.slice(0, 7)}</a> · <a href="${source}LICENSE">License</a></span></footer></div>
</body></html>`);
}

function render(text, prefix = '') {
  const tokens = md.parse(text, {});
  const headings = new Map();
  for (let i = 0; i < tokens.length; i++) {
    if (tokens[i].type === 'heading_open') {
      const label = tokens[i + 1].content;
      const slug = label.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '') || 'section';
      const n = headings.get(slug) || 0; headings.set(slug, n + 1);
      tokens[i].attrSet('id', n ? `${slug}-${n}` : slug);
    }
    for (const child of tokens[i].children || []) {
      if (child.type !== 'link_open') continue;
      const href = child.attrGet('href');
      if (href.startsWith('site:')) child.attrSet('href', url(href.slice(5)));
      else if (prefix && !/^(?:[a-z]+:|\/|#)/i.test(href)) child.attrSet('href', new URL(href, prefix).href);
    }
  }
  const html = md.renderer.render(tokens, md.options, {});
  if (/class="(?:katex-error|texerror)"/.test(html)) throw new Error('Invalid TeX in handbook');
  return html;
}

const paperRows = (items) => items.map((p) => `<article class="paper-row" data-publication="${esc(p.publication_status)}" data-search="${esc(`${p.title} ${p.authors.join(' ')} ${p.id} ${p.arxiv} ${p.doi}`.toLowerCase())}"><div class="paper-year">${esc(p.year)}<small>${p.publication_status === 'published' ? 'Journal article' : 'Preprint'}</small></div><div><h3><a href="${url(`papers/${p.id}/`)}">${esc(p.title)}</a></h3><p>${esc(p.authors.join(' · '))}</p><p class="paper-venue">${esc(p.journal || `arXiv:${p.arxiv}`)}</p></div><div class="paper-status">${badge(p)}${p.source_discrepancies?.length ? '<span class="source-flag">Printed claim not verified</span>' : ''}<a href="${url(`papers/${p.id}/`)}" aria-label="Read supplement: ${esc(p.title)}">View supplement <span aria-hidden="true">→</span></a></div></article>`).join('');

page('', 'A handbook of copula verification', `
<div class="eyebrow">Mathematics / Lean 4 / Research supplements</div>
<div class="intro-grid"><div><h1>A handbook of<br>copula verification.</h1><p class="lead">From mathematical statements to inspectable proofs. Explore the definitions, follow an article’s verification map, and read the Lean behind it.</p><div class="intro-links"><a class="button" href="${url('handbook/copulas/')}">Start with copulas <span aria-hidden="true">→</span></a><a class="text-link" href="${url('api/')}">Open the Lean reference ↗</a></div></div><aside class="formula-panel"><span class="eyebrow">Two views of the same object</span>${md.render('$$C(u,v)=\u005cmu_C([0,u]\u005ctimes[0,v])$$')}<div class="formula-rule"></div><code>ProbabilityTheory.Copula 2</code><p>A distribution function on the page.<br>A probability measure in Lean.</p><a href="${api('Copula.Basic')}#ProbabilityTheory.Copula">Explore the definition →</a></aside></div>
<div class="collection-summary"><span><strong>${papers.length}</strong> article supplements</span><span><strong>${chapters.length}</strong> handbook chapters</span><span><strong>Lean 4</strong> generated API</span></div>
<div class="scope-note"><span class="note-icon" aria-hidden="true">i</span><div><strong>Verification is recorded result by result.</strong><p>${papers.every((p) => p.verification_status === 'scaffold') ? 'All article supplements are currently scaffolds. No article results have been verified here yet.' : 'Consult each supplement’s coverage map for its verified results and remaining gaps.'} A passing build checks the included code; it does not certify an entire article.</p></div></div>
<section><div class="section-heading"><div><span class="eyebrow">A reading path</span><h2>Understand the mathematics.<br>Then inspect the proof.</h2></div><span class="section-aside">Definitions → conventions → coverage</span></div><div class="chapter-grid">${chapters.map(([slug, title, desc], i) => `<a class="chapter-link" href="${url(`handbook/${slug}/`)}"><span class="chapter-number">0${i + 1}</span><h3>${esc(title)}</h3><p>${esc(desc)}</p><span class="chapter-arrow" aria-hidden="true">↗</span></a>`).join('')}</div></section>
<section><div class="section-heading"><div><span class="eyebrow">The collection</span><h2>Article supplements</h2></div><a class="text-link" href="${url('papers/')}">Browse all ${papers.length} articles →</a></div>${paperRows(papers.slice(0, 3))}</section>
<div class="closing-note"><h2>Built to be checked. Written to be cited.</h2><p>Each article has a permanent folder, a versioned source, and an explicit coverage map. Cite an immutable commit for a publication; use this handbook to explore the current collection.</p><a href="${url('handbook/verification/')}">Reproduce and cite a supplement →</a></div>`, { description: 'A mathematical handbook and automatically generated Lean 4 documentation for copula research supplements.' });

chapters.forEach(([slug, title, description], i) => {
  const text = read(`website/content/${slug}.md`);
  const content = render(text);
  page(`handbook/${slug}/`, title, `<article class="prose"><div class="eyebrow">The handbook / Chapter 0${i + 1}</div><h1>${esc(title)}</h1><p class="lead">${esc(description)}</p><div class="reading-note">Mathematical exposition. Article verification status is recorded separately in the coverage maps.</div>${content}<nav class="chapter-pagination" aria-label="Chapter navigation">${i ? `<a href="${url(`handbook/${chapters[i - 1][0]}/`)}">← ${esc(chapters[i - 1][1])}</a>` : `<a href="${url()}">← Overview</a>`}${i < chapters.length - 1 ? `<a href="${url(`handbook/${chapters[i + 1][0]}/`)}">${esc(chapters[i + 1][1])} →</a>` : `<a href="${url('papers/')}">Article supplements →</a>`}</nav></article>`, { active: slug, description, sourcePath: `website/content/${slug}.md` });
  searchIndex.push({ title, kind: 'Handbook', url: url(`handbook/${slug}/`), text: text.replace(/[#*`$]/g, ' ') });
});

// The interactive page of the exact regions; its scripts run in the browser as they are.
const exactRegions = renderExactRegions(url);
page('exact-regions/', exactRegions.title, exactRegions.body, { active: 'exact-regions', label: 'Exact regions', description: exactRegions.description, sourcePath: 'website/exact-regions/page.mjs' });
searchIndex.push({ title: exactRegions.title, kind: 'Interactive page', url: url('exact-regions/'), text: exactRegions.text });

page('papers/', 'Article supplements', `<div class="eyebrow">The collection</div><h1>Article supplements</h1><p class="lead">One stable home for each article’s definitions, proofs, bibliography, and verification map.</p><div class="catalog-controls"><label>Find an article<input id="paper-filter" type="search" placeholder="Title, author, arXiv ID, or DOI"></label><label>Publication<select id="publication-filter"><option value="all">All publications</option><option value="published">Journal articles</option><option value="preprint">Preprints</option></select></label></div><p class="result-count" id="paper-count" aria-live="polite">${papers.length} articles</p><div id="paper-list">${paperRows(papers)}</div><p id="paper-empty" hidden>No articles match these filters.</p>`, { active: 'papers', label: 'Articles', sourcePath: 'Papers/README.md' });

for (const p of papers) {
  const dir = `Papers/${p.id}/`;
  const coverage = read(dir + p.coverage);
  const arxiv = p.arxiv ? `${p.arxiv}${p.arxiv_version || ''}` : '';
  const bib = read(dir + 'references.bib');
  const links = [leanifyRouteByPaper.has(p.id) && `<a href="${url(leanifyRouteByPaper.get(p.id))}">Leanify-certified article →</a>`, articleRouteByPaper.has(p.id) && `<a href="${url(`companions/${articleRouteByPaper.get(p.id)}/`)}">Article companion →</a>`, p.doi && `<a href="https://doi.org/${esc(p.doi)}">Journal article ↗</a>`, arxiv && `<a href="https://arxiv.org/abs/${esc(arxiv)}">arXiv:${esc(arxiv)} ↗</a>`, `<a href="${repo}/tree/${sha}/${dir}">Source folder ↗</a>`, `<a href="${api(p.entrypoint)}">Lean module ↗</a>`].filter(Boolean).join('');
  page(`papers/${p.id}/`, p.title, `<article class="prose paper-detail"><div class="eyebrow">Article supplement / ${esc(p.year)}</div><h1>${esc(p.title)}</h1><p class="authors">${esc(p.authors.join(' · '))}</p><p class="publication">${esc(p.journal || 'arXiv preprint')}${p.doi ? ` · DOI ${esc(p.doi)}` : ''}</p><div class="paper-links">${links}</div><div class="scope-note"><div>${badge(p)}<p>${esc(p.scope)}</p></div></div>${sourceNotice(p)}<dl class="metadata"><div><dt>Stable identifier</dt><dd><code>${esc(p.id)}</code></dd></div><div><dt>Source for numbering</dt><dd>${esc(p.source_for_numbering)}</dd></div><div><dt>Lean entry point</dt><dd><a href="${api(p.entrypoint)}"><code>${esc(p.entrypoint)}</code></a></dd></div></dl><section class="coverage">${render(coverage.replace(/^# Coverage\s*\n/, '## Verification map\n'), source + dir)}</section><h2>Inspect the formalization</h2><div class="module-links">${['Definitions', 'Main', 'Axioms'].map((m) => `<a href="${api(`Papers.${p.id}.${m}`)}">${m}<span>Generated Lean documentation →</span></a>`).join('')}</div><h2>Reproduce this snapshot</h2><p>Run the full project build to check every source file. The pinned toolchain and dependencies live at the repository root.</p><pre><code>git clone ${repo}.git
cd lean-verifications
git checkout --detach ${sha}
lake exe cache get
lake build</code></pre><h2>Cite this supplement</h2><p>Use the <a href="${repo}/tree/${sha}/${dir}">permanent folder at commit ${sha.slice(0, 7)}</a> to identify the exact software snapshot. Cite the original article separately. This handbook follows the latest deployed commit.</p><details><summary>Article bibliography (BibTeX)</summary><pre><code>${esc(bib)}</code></pre></details></article>`, { active: `paper:${p.id}`, label: 'Articles', description: p.scope, sourcePath: dir + 'paper.toml' });
  searchIndex.push({ title: p.title, kind: 'Article supplement', url: url(`papers/${p.id}/`), keywords: p.id.replace(/([a-z0-9])([A-Z])/g, '$1 $2'), text: `${p.authors.join(' ')} ${p.id} ${p.doi} ${p.arxiv} ${p.scope} ${coverage}` });
}

page('companions/', 'Article companions: original articles with links to checked Lean statements', `<article class="prose"><div class="eyebrow">Original articles</div><h1>Article companions</h1><p class="lead">The original arXiv versions, reproduced in full, with links from their passages to Lean theorems.</p><p>A companion keeps an article’s wording, numbering and figures. Markers link quoted passages to compiled theorems of the formalization in this repository. The link between a passage and its theorem is written and maintained by hand, and every page states how much of its article is covered. For articles whose own text is compiled to Lean statements, see the <a href="${url('leanify/')}">Leanify-certified articles</a>.</p><p>A companion can also connect a precise statement and its definitions, written in familiar mathematical notation, to an existing Lean theorem. A compiled proof establishes their correspondence. A scoped proof document checks each intermediate step, while a comparison column preserves the original text. Terms lead directly to their definitions.</p><a class="mirror-example-link" href="${url(`companions/${companion.id}/`)}"><span class="eyebrow">Explore the first companion</span><h2>${esc(companion.title)}</h2><span>Read the complete Blest article with verification links →</span></a>${additionalArticles.map(({data})=>`<a class="mirror-example-link" href="${url(`companions/${data.config.id}/`)}"><span class="eyebrow">Full original article</span><h2>${esc(data.config.title)}</h2><span>Read the article with its verification map →</span></a>`).join('')}<h2>Ordinary mathematics, explicit meaning</h2><p>The companion keeps the original wording and notation wherever possible. Ambiguous phrases require a precise interpretation: for instance, “sharp” might mean that equality is attained at every value of a coefficient. The readable statement makes that interpretation visible.</p><h2>Proofs checked by Lean</h2><p>The controlled language has a mathematical interpretation in Lean. Definition correspondences and the equivalence with the target theorem are ordinary Lean proofs, checked by the kernel when compiled. The proof-document engine checks each assertion and derives its conclusion. Earlier results can be reused as compiled dependencies.</p><p>The current prototype supports a small language, including quantifiers, implication, arithmetic, integration, scoped assumptions, intermediate claims and existential choices. It applies to mathematics in general. The parser and presentation software remain an explicit trust boundary.</p><p><a href="${source}docs/COMPANIONS.md">Guide to the companions and their sources ↗</a></p></article>`, { active: 'companions', label: 'Article companions', sourcePath: 'docs/COMPANIONS.md' });
write(`companions/${companion.id}/index.html`, renderBlestReader(fullArticleData, companion, { url, api, source, paperUrl: url(`papers/${companion.paperId}/`), leanifyUrl: leanifyRouteByPaper.has(companion.paperId) ? url(leanifyRouteByPaper.get(companion.paperId)) : undefined }));
page(`companions/${companion.id}/corollary-3-2/`, companion.title, renderCompanion(companion, { url, api, source, mirrorSource, sha }), { active: 'companions', label: 'Article companions', sourcePath: `Papers/${companion.paperId}/ArticleDocument.lean` });
write(`companions/${companion.id}/companion.json`, read('examples/paper-bridge/blest-bound.json'));
write(`companions/${companion.id}/companion.tex`, read('examples/paper-bridge/blest-bound.tex'));
write(`companions/${companion.id}/original.tex`, read('examples/paper-bridge/source/article.tex'));
write(`companions/${companion.id}/source.json`, read('examples/paper-bridge/source.json'));
write(`companions/${companion.id}/article.companion.json`, JSON.stringify({
  ...fullArticleEvidence, source: read('examples/paper-bridge/source/article.tex'),
  bibliography: read('examples/paper-bridge/source/exact-blest-regions.bbl'),
  mapping: JSON.parse(read('examples/paper-bridge/article-map.json')),
}, null, 2));
fs.cpSync(path.join(root, 'examples/paper-bridge/source/images'), path.join(out, `companions/${companion.id}/images`), { recursive: true });
copyArticleFigures(fullArticleData,'examples/paper-bridge',`companions/${companion.id}/`);
if (leanifyRouteByPaper.has(companion.paperId))
  await buildCompiledReader({ root, out, url, api, source, route: `companions/${companion.id}/`, page: leanifyRouteByPaper.get(companion.paperId), evidence: fullArticleEvidence });
execFileSync(process.env.PYTHON || 'python', ['scripts/bundle_companion.py', path.join(out, `companions/${companion.id}/executable.zip`)], {cwd: root, stdio: 'inherit'});
searchIndex.push({ title: `Companion: ${fullArticleData.article.title}`, kind: 'Mathematical companion', url: url(`companions/${companion.id}/`), text: `${fullArticleData.article.title} nu rho eta Blest Spearman transpose rank weighting asymmetry copula transport dual certificate precise definitions equivalence ${companion.definitions.map((d) => d.title).join(' ')}` });

for(const {directory,evidence,data} of additionalArticles) {
  const route=`companions/${data.config.id}/`;
  page(route,data.config.title,renderFullArticle(data,{url,api,source,paperUrl:url(`papers/${data.config.paperId}/`),leanifyUrl:leanifyRouteByPaper.has(data.config.paperId)?url(leanifyRouteByPaper.get(data.config.paperId)):undefined}),{active:'companions',label:'Article companions',sourcePath:directory+'/'+data.config.source});
  write(route+'original.tex',read(directory+'/'+data.config.source));
  write(route+'source.json',read(directory+'/source.json'));
  write(route+'article.companion.json',JSON.stringify({...evidence,source:read(directory+'/'+data.config.source),bibliography:read(directory+'/'+data.config.bibliography),mapping:data.config},null,2));
  copyArticleFigures(data,directory,route);
  // the article as Leanify compiles it, when the paper has a certified source
  if(leanifyRouteByPaper.has(data.config.paperId))
    await buildCompiledReader({root,out,url,api,source,route,page:leanifyRouteByPaper.get(data.config.paperId),evidence,paperId:data.config.paperId,example:directory,
      bibliography:data.config.bibliography,title:`${data.config.title}, compiled from its source`,
      sourceURL:data.config.sourceURL??''});
  execFileSync(process.env.PYTHON||'python',['scripts/bundle_companion.py',path.join(out,route,'executable.zip')],{cwd:root,stdio:'inherit'});
  searchIndex.push({title:`Companion: ${data.config.title}`,kind:'Mathematical companion',url:url(route),text:data.config.title+' '+data.config.verificationScope});
}

// Certified articles without a companion: their reader only.
for (const a of leanifyArticles.filter((a) => !a.companion))
  await buildCompiledReader({root, out, url, api, source, page: a.route, paperId: a.paperId});

// The Leanify section: what each certificate establishes, read from its report.
const leanifyCards = leanifyArticles.map((a) => {
  const dir = path.join(root, 'Papers', a.paperId, 'Source');
  const report = JSON.parse(fs.readFileSync(path.join(dir, 'article.leanify.json'), 'utf8'));
  const meta = fs.existsSync(path.join(dir, 'reader.json')) ? JSON.parse(fs.readFileSync(path.join(dir, 'reader.json'), 'utf8')) : {};
  const title = (meta.title ?? papers.find((p) => p.id === a.paperId).title).replace(/, compiled from its source$/, '');
  const claims = report.claims.length, proved = report.claims.filter((c) => c.status === 'text' || c.status === 'companion').length;
  const quoted = report.claims.filter((c) => c.status === 'quoted').length;
  const definitions = report.definitions.length, defined = report.definitions.filter((d) => d.justification && !d.undefined).length;
  const given = report.notDefined ?? [];
  const sentences = report.sentences.length, read = report.sentences.filter((s) => s.outcome === 'compiled').length;
  searchIndex.push({ title: `Leanify: ${title}`, kind: 'Leanify-certified article', url: url(a.route), text: `${title} Leanify certified article compiled from its LaTeX source claims definitions ${a.paperId}` });
  return { ...a, title, claims, proved, quoted, definitions, defined, sentences, read, version: report.leanify,
    html: `<a class="mirror-example-link" href="${url(a.route)}"><span class="eyebrow">Certified by Leanify ${esc(report.leanify)}</span><h2>${esc(title)}</h2><span>${proved} of ${claims} claims proved${quoted ? `, ${quoted} quoted from the literature` : ''} · ${defined} of ${definitions} definitions well defined · ${read} of ${sentences} sentences read →</span></a>${given.length ? `<p class="leanify-links">Taken as given, not defined in the article: ${esc(given.join(', '))}.</p>` : ''}<p class="leanify-links"><a href="${url(a.route + 'lean/')}">Lean version</a> · <a href="${url(a.route + 'verify/')}">Check it yourself</a> · <a href="${url(a.route + 'article.leanify.md')}">Report</a> · <a href="${repo}/tree/${sha}/Papers/${a.paperId}/Source">Checked source and Lean files ↗</a>${a.companion ? ` · <a href="${url(`companions/${a.id}/`)}">Companion of the original article</a>` : ''}${papers.some((p) => p.id === a.paperId) ? ` · <a href="${url(`papers/${a.paperId}/`)}">Article supplement</a>` : ''}</p>` };
});
page('leanify/', 'Leanify-certified articles', `<article class="prose"><div class="eyebrow">Compiled from the LaTeX source</div><h1>Leanify-certified articles</h1><p class="lead">Articles whose own text is read by Leanify, stated in Lean, and proved.</p><p><a href="https://github.com/Corrram/leanify">Leanify</a> reads the LaTeX source of an article and states its definitions and claims in Lean as they are printed. No statement is written by hand. The Lean kernel then checks a proof of every claim that is read, and that every definition is well defined. The proofs come from the formalization in this repository and need not follow the printed ones.</p>${leanifyCards.map((c) => c.html).join('') || '<p>No certified article is built in this preview.</p>'}<h2>What a certificate covers</h2><p>Each page shows the article with a marker at every sentence: what Leanify read there, the Lean statement, and how it is verified. A sentence that is not read, as most sentences of printed proofs and of remarks, is shown as such and is not certified. The counts above are those of the certificate’s report.</p><h2>What is trusted</h2><p>The meaning of a sentence rests on Leanify’s grammar and on the vocabulary it is read with. Both are fixed parts of Leanify and are named in the report. Everything proved from there is checked by the kernel, with the three standard axioms of Lean only.</p><h2>Check it yourself</h2><p>Nothing here has to be taken from this website. Each article has a page <strong>Check it yourself</strong> with the commands that have Lean build its certificate again on your own machine, what a success means, and what it does not cover.</p><p>The original arXiv versions of these and further articles, with hand-maintained links to Lean theorems, are the <a href="${url('companions/')}">article companions</a>.</p></article>`, { active: 'leanify', label: 'Leanify', sourcePath: 'docs/LEANIFY_ARTICLES.md' });

// The section was `/lean-mirror/` before the split. Its addresses stay valid.
const redirect = (from, to) => write(`${from}index.html`, `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Moved · lean-verifications</title><link rel="canonical" href="https://corrram.github.io${url(to)}"><meta http-equiv="refresh" content="0; url=${url(to)}"><meta name="robots" content="noindex"></head><body><p>This page has moved to <a href="${url(to)}">${esc(url(to))}</a>.</p></body></html>`);
redirect('lean-mirror/', 'companions/');
redirect(`lean-mirror/${companion.id}/`, `companions/${companion.id}/`);
redirect(`lean-mirror/${companion.id}/corollary-3-2/`, `companions/${companion.id}/corollary-3-2/`);
for (const {data} of additionalArticles) redirect(`lean-mirror/${data.config.id}/`, `companions/${data.config.id}/`);
for (const a of leanifyArticles.filter((a) => a.companion)) redirect(`lean-mirror/${a.id}/compiled/`, a.route);
// An article that got an address of its own was at the companion's before.
for (const a of leanifyArticles) if (a.companion && a.slug !== a.id && !leanifyArticles.some((b) => b.slug === a.id)) {
  redirect(`leanify/${a.id}/`, a.route);
  redirect(`leanify/${a.id}/lean/`, a.route + 'lean/');
  redirect(`leanify/${a.id}/verify/`, a.route + 'verify/');
}

page('search/', 'Search the collection', `<div class="eyebrow">Handbook & formal library</div><h1>Search the collection</h1><p class="lead">Find an article, a mathematical concept, or a Lean declaration.</p><form class="search-form" id="collection-search" role="search"><label for="search-query">Search terms</label><div><input id="search-query" name="q" type="search" placeholder="Try copula, xi rho, or cdf_one" autocomplete="off"><button class="button" type="submit">Search</button></div></form><p class="search-status" id="search-status" aria-live="polite">Enter a term to search the handbook and generated Lean reference.</p><div id="search-results"></div><p class="native-search">You can also use <a id="native-search-link" href="${url('api/search.html')}">doc-gen4’s full declaration search →</a></p><noscript><p>Interactive search requires JavaScript. Browse the <a href="${url('papers/')}">article index</a> or <a href="${url('api/')}">Lean module index</a>.</p></noscript>`, { active: 'search', label: 'Search', sourcePath: 'website/build.mjs' });

page('404/', 'Page not found', `<div class="eyebrow">404</div><h1>This page could not be found.</h1><p class="lead">Return to the handbook or search for the article or declaration.</p><a class="button" href="${url()}">Open the handbook →</a>`, { label: 'Page not found' });
fs.copyFileSync(path.join(out, '404/index.html'), path.join(out, '404.html'));
fs.cpSync(path.join(here, 'assets'), path.join(out, 'assets'), { recursive: true });
for (const file of ['app.js', 'worker.js', 'engine.js', 'families.js', 'regions.js', 'style.css']) {
  fs.mkdirSync(path.join(out, 'assets/exact-regions'), { recursive: true });
  fs.copyFileSync(path.join(here, 'exact-regions', file), path.join(out, 'assets/exact-regions', file));
}
await copyReaderFiles(root, out);
fs.cpSync(path.join(here, 'node_modules/katex/dist'), path.join(out, 'assets/katex'), { recursive: true });
fs.copyFileSync(path.join(here, 'node_modules/katex/LICENSE'), path.join(out, 'assets/katex/LICENSE'));
write('search-index.json', JSON.stringify(searchIndex));
write('.nojekyll', '');
write('build-info.json', JSON.stringify({ commit: sha, lean: read('lean-toolchain').trim(), docGen4: 'a6521b2d0c93dcdf2d640089f95548df5dd8bf46', leanify: mirrorRevision, leanifyArticles: leanifyCards.map(({ id, paperId, route, companion, claims, proved, definitions, defined }) => ({ id, paperId, route, companion, claims, proved, definitions, defined })), fullArticles: [{ id: companion.id, stats: fullArticleData.stats, declarations: Object.keys(fullArticleData.evidence) },...additionalArticles.map(({data})=>({id:data.config.id,stats:data.stats,declarations:Object.keys(data.evidence)}))], companions: [{ id: companion.id, declarations: [companion.target, companion.equivalence, companion.verified, ...companion.document.results.flatMap(r => [r.certificate, r.correspondence, r.verified]), ...companion.definitions.map((d) => d.bridge).filter((b) => !b.startsWith('Foundation:'))] }], articles: papers.map(({ id, verification_status, verified_declarations, version_warning, source_discrepancies }) => ({ id, verification_status, verified_declarations, version_warning: version_warning || null, source_discrepancies: source_discrepancies || [] })) }, null, 2));
const docs = path.join(root, 'docbuild/.lake/build/doc');
if (fs.existsSync(path.join(docs, 'index.html'))) {
  fs.cpSync(docs, path.join(out, 'api'), { recursive: true });
  // Native doc-gen4 navigation and search remain intact; add a way back to the handbook.
  const back = `<a class="handbook-return" href="${url()}">← Mathematical handbook</a>`;
  // The publication workflow builds the reference with DOCGEN_SRC=file; see source-links.mjs.
  const sourceLinks = sourceLinkRewriter({ root: fs.realpathSync(root), repo, sha, packages: JSON.parse(read('docbuild/lake-manifest.json')).packages });
  let unlinked = 0;
  const walk = (dir) => { for (const e of fs.readdirSync(dir, { withFileTypes: true })) { const p = path.join(dir, e.name); if (e.isDirectory()) walk(p); else if (/\.(bmp|json)$/.test(e.name)) { const data = fs.readFileSync(p, 'utf8'); const linked = sourceLinks(data); if (linked !== data) fs.writeFileSync(p, linked); } else if (e.name.endsWith('.html')) { const html = sourceLinks(fs.readFileSync(p, 'utf8')); if (html.includes('"file://')) unlinked += 1; fs.writeFileSync(p, html.replace(/<main([^>]*)>/, `<main$1>${back}`).replace('</head>', `<style>.handbook-return{display:block;padding:.65rem 1rem;margin-bottom:1.5rem;background:#152d3b;color:#fff;font:14px system-ui;text-decoration:none}.handbook-return:hover{text-decoration:underline}</style></head>`)); } } };
  walk(path.join(out, 'api'));
  if (unlinked) console.log(`::warning::${unlinked} API pages still hold a file:// source location.`);
} else if (!process.argv.includes('--handbook-only')) {
  throw new Error('doc-gen4 output missing. Run lake build Handbook:docs in docbuild, or use --handbook-only for a content preview.');
}
console.log(`Built ${papers.length} paper pages and ${chapters.length} chapters at ${out} (base ${base}).`);
