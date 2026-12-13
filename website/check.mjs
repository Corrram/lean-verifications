// Check generated handbook links, source provenance, and real doc-gen4 output.
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const out = path.join(root, 'dist');
const base = process.env.SITE_BASE ?? '/lean-verifications/';
const preview = process.argv.includes('--handbook-only');
// The API reference may predate this commit (the site is published before doc-gen4
// rebuilds it): what is missing from it is reported, and checked again with it rebuilt.
const staleApi = process.argv.includes('--stale-api');
const staleWarnings = [];
const need = (condition, message) => {
  if (condition) return;
  if (staleApi) staleWarnings.push(message);
  else assert.fail(message);
};
const walk = (dir) => fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)]);
const pages = walk(out).filter((p) => p.endsWith('.html') && !p.startsWith(path.join(out, 'api') + path.sep));
const errors = [];
for (const file of pages) {
  const html = fs.readFileSync(file, 'utf8');
  assert.match(html, /<title>.+<\/title>/, file);
  assert.match(html, /<html lang="en">/, file);
  assert(!/class="(?:katex-error|texerror)"/.test(html), `TeX error in ${file}`);
  for (const [, raw] of html.matchAll(/(?:href|src)="([^"#]+)(?:#[^"]*)?"/g)) {
    const href = raw.replaceAll('&amp;', '&').split('#')[0].split('?')[0];
    if (!href.startsWith(base)) continue;
    const rel = decodeURIComponent(href.slice(base.length));
    if (preview && rel.startsWith('api/')) continue;
    const target = path.join(out, rel, rel.endsWith('/') || !rel ? 'index.html' : '');
    if (fs.existsSync(target)) continue;
    if (staleApi && rel.startsWith('api/')) staleWarnings.push(`Not in the API reference yet: ${path.relative(out, file)} → ${href}`);
    else errors.push(`${path.relative(out, file)} → ${href}`);
  }
}
const index = JSON.parse(fs.readFileSync(path.join(out, 'search-index.json')));
const metadata = JSON.parse(fs.readFileSync(path.join(out, 'build-info.json')));
assert.equal(index.filter((x) => x.kind === 'Article supplement').length, metadata.articles.length);
assert.match(metadata.commit, /^[a-f0-9]{40}$/);
assert.equal(index.filter((x) => x.kind === 'Mathematical companion').length, metadata.fullArticles.length);
for (const companion of metadata.companions) {
  const directory = path.join(out, 'companions', companion.id);
  const html = fs.readFileSync(path.join(directory, 'corollary-3-2', 'index.html'), 'utf8');
  const data = JSON.parse(fs.readFileSync(path.join(directory, 'companion.json'), 'utf8'));
  const ids = new Set([...html.matchAll(/\bid="([^"]+)"/g)].map((m) => m[1]));
  for (const [, fragment] of html.matchAll(/href="#([^"]+)"/g)) assert(ids.has(fragment), `Broken companion definition link: ${fragment}`);
  for (const definition of data.definitions) assert(ids.has(`def-${definition.key}`), `Missing definition: ${definition.key}`);
  for (const key of ['copula', 'nu', 'rho']) assert(html.includes(`href="#def-${key}"`), `Statement term is not linked: ${key}`);
  assert(html.includes('Corollary 3.2 in full'), 'Companion scope is missing');
  assert(html.includes('Precise companion · Lean checked') && html.includes('Original · Corollary 3.2'), 'Proof comparison is missing');
  assert(fs.existsSync(path.join(directory, 'executable.zip')), 'Executable bundle missing');
  assert(fs.existsSync(path.join(directory, 'original.tex')), 'Original source missing');
  assert(fs.existsSync(path.join(directory, 'companion.tex')), 'Companion LaTeX download missing');
}
for (const article of metadata.fullArticles) {
  const directory=path.join(out,'companions',article.id);
  const html=fs.readFileSync(path.join(directory,'index.html'),'utf8');
  const data=JSON.parse(fs.readFileSync(path.join(directory,'article.companion.json'),'utf8'));
  const allIds=[...html.matchAll(/\bid="([^"]+)"/g)].map(m=>m[1]);
  const ids=new Set(allIds);
  assert.equal(allIds.length,ids.size,'Duplicate full-article anchors');
  for(const [,fragment] of html.matchAll(/href="#([^"]+)"/g))assert(ids.has(fragment),`Broken article link: ${fragment}`);
  assert.equal((html.match(/class="article-result"/g)||[]).length,article.stats.statements);
  assert.equal((html.match(/<figure(?![^>]*class="article-table") /g)||[]).length,article.stats.figures);
  assert(html.includes('Exhaustive verification of the literal proof steps is still in progress'), 'Verification boundary missing');
  for(const definition of Object.values(data.mapping.definitions??{})){
    const anchor='article-'+definition.label.replace(/[^a-zA-Z0-9-]/g,'-');
    assert(html.includes(`href="#${anchor}"`), 'Original notation is not clickable: '+definition.label);
  }
  assert.equal(Object.keys(data.evidence).length,article.declarations.length);
  assert.equal(data.source,fs.readFileSync(path.join(directory,'original.tex'),'utf8'));
}
// The Leanify section: an index and one reader per certified article, each with its report.
const leanifyIndex = fs.readFileSync(path.join(out, 'leanify', 'index.html'), 'utf8');
for (const article of metadata.leanifyArticles) {
  const directory = path.join(out, article.route);
  for (const name of ['index.html', 'article.tex', 'article.leanify.json', 'article.leanify.md', 'lean/index.html', 'lean/article.lean'])
    assert(fs.existsSync(path.join(directory, name)), `Leanify article ${article.id}: ${name} missing`);
  const report = JSON.parse(fs.readFileSync(path.join(directory, 'article.leanify.json'), 'utf8'));
  assert.equal(report.claims.length, article.claims, `Leanify article ${article.id}: claim count`);
  assert.equal(article.proved, article.claims, `Leanify article ${article.id} has claims that are not proved`);
  assert.equal(article.defined, article.definitions, `Leanify article ${article.id} has definitions that are not well defined`);
  assert(leanifyIndex.includes(`href="${base}${article.route}"`), `Leanify index does not list ${article.id}`);
  // the reader shows the Lean proof of every claim and of every definition
  const proofs = JSON.parse(fs.readFileSync(path.join(directory, 'proofs.js'), 'utf8').replace(/^window\.lmProofs = /, '').replace(/;\s*$/, ''));
  for (const item of [...report.claims, ...report.definitions])
    assert(proofs[item.justification.split('.').pop()], `Leanify article ${article.id}: no Lean proof shown for ${item.justification}`);
  const page = fs.readFileSync(path.join(directory, 'index.html'), 'utf8');
  // the Lean version states every claim and every definition
  const lean = fs.readFileSync(path.join(directory, 'lean', 'article.lean'), 'utf8');
  const leanPage = fs.readFileSync(path.join(directory, 'lean', 'index.html'), 'utf8');
  report.claims.forEach((c, k) => assert(lean.includes(`theorem claim${k} :`) && leanPage.includes(`id="claim-${k}"`), `Leanify article ${article.id}: claim ${k} missing from the Lean version`));
  report.definitions.forEach((d, i) => assert(lean.includes(d.undefined ? `-- ${d.name}:` : `def ${d.name} :=`) && leanPage.includes(`id="definition-${i}"`), `Leanify article ${article.id}: definition ${d.name} missing from the Lean version`));
  // the page of the files and the reader's guide: the article links it, and it lists the files of the article
  const guide = fs.readFileSync(path.join(directory, 'verify', 'index.html'), 'utf8');
  assert(page.includes(`href="${base}${article.route}verify/"`), `Leanify article ${article.id}: no link to the files and the reader's guide`);
  for (const file of ['lean/', 'lean/article.lean', 'article.tex', 'article.leanify.md', 'article.leanify.json'])
    assert(guide.includes(`href="${base}${article.route}${file}"`), `Leanify article ${article.id}: ${file} is not in the list of the files`);
  // the guide gives the commands of this article, for the archive of its Lake project
  const archive = report.namespace.split('.').filter(part => part !== 'Source').pop();
  assert(fs.statSync(path.join(directory, archive + '.zip')).size > 1000 && guide.includes(`href="${base}${article.route}${archive}.zip"`) && guide.includes(`unzip ${archive}.zip`), `Leanify article ${article.id}: no archive of its files`);
  assert(guide.includes(`lake build ${report.namespace}.Certified`) && guide.includes(report.sourceHash) && guide.includes(`/tree/${metadata.commit}`), `Leanify article ${article.id}: the reader's guide does not name its certificate`);
  // the reader's files, each linked with the digest of its contents (a new page never runs with old ones)
  for (const asset of ['assets/leanify/standalone.css', 'assets/leanify/reader.css', 'assets/leanify/reader.js', article.route + 'proofs.js'])
    assert(page.includes(`"${base}${asset}?v=`) && fs.existsSync(path.join(out, asset)), `Leanify article ${article.id}: ${asset} missing`);
  // the address of the reader before the split (an article with a companion had one)
  if (article.companion) assert(fs.readFileSync(path.join(out, 'lean-mirror', article.id, 'compiled', 'index.html'), 'utf8').includes(`url=${base}${article.route}`), `Missing redirect for ${article.id}`);
}
assert(fs.readFileSync(path.join(out, 'lean-mirror', 'index.html'), 'utf8').includes(`url=${base}companions/`), 'Missing redirect for the companions index');
for (const article of metadata.articles) {
  const html = fs.readFileSync(path.join(out, 'papers', article.id, 'index.html'), 'utf8');
  const rendered = (html.match(/class="source-discrepancy"/g) || []).length;
  assert.equal(rendered, article.source_discrepancies.length, `Missing source correction on ${article.id}`);
  if (article.version_warning) assert(html.includes('class="version-warning"'), `Missing version warning on ${article.id}`);
}
const catalog = fs.readFileSync(path.join(out, 'papers', 'index.html'), 'utf8');
assert.equal((catalog.match(/class="source-flag"/g) || []).length,
  metadata.articles.filter((article) => article.source_discrepancies.length).length,
  'Catalog source-correction indicators do not match paper records');
if (!preview) {
  const data = JSON.parse(fs.readFileSync(path.join(out, 'api/declarations/declaration-data.bmp')));
  for (const companion of metadata.companions) for (const name of companion.declarations) {
    need(data.declarations[name], `Companion proof missing from generated API: ${name}`);
  }
  for(const article of metadata.fullArticles)for(const name of article.declarations)need(data.declarations[name],`Article evidence missing from generated API: ${name}`);
  for (const name of ['ProbabilityTheory.Copula', 'ProbabilityTheory.Copula.cdf_one', 'ProbabilityTheory.Copula.cdf_nonneg']) assert(data.declarations[name], `Missing generated declaration: ${name}`);
  for (const article of metadata.articles) for (const module of ['Main', 'Definitions', 'Axioms']) need(fs.existsSync(path.join(out, 'api/Papers', article.id, `${module}.html`)), `Missing API module: ${article.id}.${module}`);
  for (const article of metadata.articles) for (const name of article.verified_declarations) {
    need(data.declarations[name], `Verified theorem missing from generated Lean API: ${name}`);
    if (!data.declarations[name]) continue;
    const docLink = data.declarations[name].docLink.replace(/^\//, '');
    need(fs.existsSync(path.join(out, 'api', docLink.split('#')[0])), `Verified theorem page missing: ${name}`);
  }
  assert(fs.readFileSync(path.join(out, 'api/index.html'), 'utf8').includes('Mathematical handbook'), 'API back link missing');
}
assert.equal(errors.length, 0, `Broken local links:\n${errors.join('\n')}`);
for (const message of staleWarnings) console.log(message);
if (staleWarnings.length) console.log(`::warning::${staleWarnings.length} references into the API reference wait for its rebuild in the api job.`);
console.log(`Checked ${pages.length} handbook pages, ${metadata.articles.length} supplements, local links, search metadata${preview ? ' (handbook preview)' : ', and generated Lean declarations'}.`);
