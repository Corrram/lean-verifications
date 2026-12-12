// Articles as Leanify compiles them: one source text, rendered with the status
// of every sentence from the kernel-checked certificate
// (Papers/<paper>/Source, `article.leanify.json`).
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import katex from 'katex';
import {leanSections, leanText, renderLeanVersion} from './lean-version.mjs';
import {gitBlobId, renderVerifyGuide} from './verify-guide.mjs';

/**
 * Build the reader of `Papers/<paperId>/Source/article.tex` at `page` (the article's
 * place in the Leanify section, `leanify/<id>/`). `route` is the companion of the
 * original article, which the reader links to and, for a source folder without its own
 * figures, takes its figure renderings from. `example` is the folder with the article's pinned bibliography and figure map
 * (`article-map.json`); `evidence.assets` are the pinned figure renderings.
 *
 * A source folder that is complete in itself takes none of these: with `article.bbl`
 * beside `article.tex`, the bibliography, the figures (`images/`, as the article
 * includes them) and the title, address and date of the source (`reader.json`) are
 * those of the folder, and the page is the article that was certified, whatever
 * version the companion page beside it shows.
 */
/**
 * The Lean declarations behind an article's certificate: the proof of every claim and
 * definition, and everything those proofs use from the article's Lean files, down to
 * the paper's own development. `files` are paths below `root`. The first file that
 * declares a name gives it. `{name: {code, file, line, uses}}`.
 */
export function leanProofs(report, root, files, declarations) {
  const index = new Map();
  for (const file of files)
    for (const d of declarations(fs.readFileSync(path.join(root, file), 'utf8'), file)) if (!index.has(d.name)) index.set(d.name, d);
  const proofs = {};
  const visit = name => {
    if (name in proofs) return;
    const d = index.get(name);
    if (!d) return;
    const uses = [...new Set(d.code.match(/[A-Za-z_][\w'!?₀-₉]*/g) ?? [])].filter(w => w !== name && index.has(w));
    proofs[name] = {code: d.code, file: d.file, line: d.line, uses};
    uses.forEach(visit);
  };
  for (const item of [...report.claims, ...report.definitions]) visit(String(item.justification ?? '').split('.').pop());
  return proofs;
}

/** The Lean files of an article's proofs: those beside `article.tex` that Leanify does
    not generate, then the paper's development one folder up. */
export function proofFiles(root, paperId) {
  const generated = new Set(['Compiled.lean', 'Article.lean', 'Certified.lean']);
  const lean = (folder, keep = () => true) => fs.readdirSync(path.join(root, folder))
    .filter(f => f.endsWith('.lean') && keep(f)).sort().map(f => folder + '/' + f);
  return [...lean(`Papers/${paperId}/Source`, f => !generated.has(f)), ...lean(`Papers/${paperId}`)];
}

/**
 * The reader's page with the site's own layer: its stylesheet after the reader's, and
 * the address of the repository at the published commit, for links to proofs.
 *
 * The bar keeps to what a reader comes for. `home` makes its name the way back to the
 * index of the certified articles, and `more` (`{href, label}`) are the further files of
 * the article: they stand in one line of the summary, not in the bar.
 */
export function withSiteLayer(html, {source, home = '', more = []}) {
  const once = (text, mark, to, what) => {
    if (text.split(mark).length !== 2) throw new Error(`The reader page has no ${what}`);
    return text.replace(mark, to);
  };
  const escape = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
  const data = '<script id="lm-data" type="application/json">';
  html = once(html, data, () => `<script id="lm-site" type="application/json">${JSON.stringify({source}).replaceAll('<', '\\u003c')}</script>${data}`, 'inspector data');
  if (home) html = once(html, '<span class="lm-brand">Leanify</span>', () => `<a class="lm-brand" href="${escape(home)}" title="All Leanify-certified articles">Leanify</a>`, 'name in its bar');
  if (more.length) html = once(html, '<fieldset class="lm-legend">', () => `<p class="lm-small lm-more">Further files: ${more.map(l => `<a href="${escape(l.href)}">${escape(l.label)}</a>`).join(' · ')}</p><fieldset class="lm-legend">`, 'legend');
  return html;
}

export async function buildCompiledReader({root, out, url, api, source: repositorySource = '', route, page = route + 'compiled/', evidence, paperId = 'Rockel2026ExactBlest',
    example = 'examples/paper-bridge', bibliography = 'source/exact-blest-regions.bbl',
    title = 'Blest’s rank correlation, compiled from its source', sourceURL = 'https://arxiv.org/abs/2609.27634v1'}) {
  const reader = path.join(root, '.lake/packages/leanify/reader');
  if (!fs.existsSync(path.join(reader, 'reader.mjs'))) {
    console.warn('Skipping the compiled-source reader: the pinned leanify package has no reader/reader.mjs');
    return null;
  }
  const dir = path.join(root, 'Papers', paperId, 'Source');
  const reportPath = path.join(dir, 'article.leanify.json');
  if (!fs.existsSync(reportPath)) {
    console.warn(`Skipping the compiled-source reader of ${paperId}: build Papers.${paperId}.Source.Certified first`);
    return null;
  }
  const load = name => import(pathToFileURL(path.join(reader, name)).href);
  const {parseArticle, lenient} = await load('article.mjs');
  const {resolveFigureAssets} = await load('figures.mjs');
  const {renderCompiledReader} = await load('reader.mjs');
  const {declarations} = await load('proofs.mjs');
  const source = fs.readFileSync(path.join(dir, 'article.tex'), 'utf8');
  const report = JSON.parse(fs.readFileSync(reportPath, 'utf8'));
  // A heading followed by its `\label` on the same line can leave the label's backslash as a
  // one-character sentence of the preceding proof. The reader would mark it and cut
  // `\label` from its argument. It is no sentence: show it as running text, unmarked.
  {
    const points = [...source.replace(/\r\n/g, '\n')];
    for (const s of report.sentences)
      if (s.outcome === 'prose' && s.environment !== 'text' && s.stop - s.start === 1 &&
          points[s.start] === '\\' && points.slice(s.start + 1, s.start + 7).join('') === 'label{')
        s.environment = 'text';
  }
  const own = fs.existsSync(path.join(dir, 'article.bbl'));
  let bbl, config, figures, figureURL;
  if (own) {
    // (an article in a journal's class: what the reader does not render is shown as source)
    lenient(true);
    bbl = fs.readFileSync(path.join(dir, 'article.bbl'), 'utf8');
    const meta = fs.existsSync(path.join(dir, 'reader.json')) ? JSON.parse(fs.readFileSync(path.join(dir, 'reader.json'), 'utf8')) : {};
    // (`marks`: the article's own marking macros, blanked for display: `reader/reader.mjs`)
    config = {sourceDate: meta.sourceDate ?? '', marks: meta.marks ?? {}};
    title = meta.title ?? title;
    sourceURL = meta.sourceURL ?? '';
    // the figures of the folder, each pinned by the digest of the file that is published
    const images = path.join(dir, 'images');
    const assets = {};
    if (fs.existsSync(images))
      for (const name of fs.readdirSync(images).sort())
        assets['source/images/' + name] = createHash('sha256').update(fs.readFileSync(path.join(images, name))).digest('hex');
    figures = resolveFigureAssets(parseArticle(source, bbl, {}), {}, assets);
    figureURL = image => url(page + 'images/' + figures[image].filename);
  } else {
    bbl = fs.readFileSync(path.join(root, example, bibliography), 'utf8');
    config = JSON.parse(fs.readFileSync(path.join(root, example, 'article-map.json'), 'utf8'));
    figures = resolveFigureAssets(parseArticle(source, bbl, {referenceChoices: config.referenceChoices}),
      config.figureAssets, evidence.assets);
    figureURL = image => url(route + 'images/' + figures[image].filename);
  }
  const proofs = leanProofs(report, root, proofFiles(root, paperId), declarations);
  const html = withSiteLayer(renderCompiledReader({
    title, source, bibliography: bbl, report, config,
    figureURL,
    sourceURL, sourceDate: config.sourceDate ?? '',
    assets: {icon: url('assets/favicon.svg'), styles: [url('assets/katex/katex.min.css'), url('assets/style.css'), url('assets/leanify-reader.css'), url('assets/leanify-site.css')],
      script: url('assets/leanify-site.js'), proofs: url(page + 'proofs.js')},
    // (the bar: the two other views of the article. Its further files are in the summary: `withSiteLayer`)
    links: [{href: url(page + 'lean/'), label: 'Lean version'}, {href: url(page + 'verify/'), label: 'Check it yourself'}],
    declarationURL: (name, module) => module ? api(module) + '#' + name : null,
    intro: `This page renders <code>Papers/${paperId}/Source/article.tex</code>, the text that the Lean kernel compiles. ` +
      'Every symbol it uses is defined earlier in the article. Each marker reports what the certificate checked for its sentence: ' +
      'a blue sentence is proved in Lean exactly as Leanify reads it, by a Lean proof from the paper’s development that need not retrace the printed one; ' +
      'a green sentence is, beyond that, derived in Lean from exactly the results the text cites for it. ' +
      'Every theorem, lemma, proposition and corollary has a <strong>Lean</strong> button beside its heading: it shows the statement as Lean reads it, and the Lean proof. ' +
      `To have Lean check all of this on your own machine, see <a href="${url(page + 'verify/')}">Check it yourself</a>.`,
  }), {source: repositorySource, home: url('leanify/'), more: [{href: url(page + 'article.tex'), label: 'the LaTeX source that is compiled'},
    {href: url(page + 'article.leanify.md'), label: 'the certificate’s report'}, {href: url(page + 'article.leanify.json'), label: 'the report as data'}, {href: url(route), label: 'the original article with its companion'}]});
  if (own) {
    if (lenient.skipped.length) console.warn(`${paperId}: shown as source, not rendered: ${[...new Set(lenient.skipped)].join(', ')}`);
    lenient(false);
  }
  const destination = path.join(out, page);
  fs.mkdirSync(destination, {recursive: true});
  fs.writeFileSync(path.join(destination, 'index.html'), html);
  // The Lean version: all definitions and claims as Lean states them, as a page and as one file.
  // (the printed heading of each result, from the rendered article: `Lemma 2.1 (Coupling representation)`)
  const headings = {};
  for (const m of html.matchAll(/<section class="article-result"[^>]*\bid="article-([^"]+)"[^>]*><h[34]>(.*?)<\/h[34]>/gs)) {
    const heading = m[2].replace(/<\/?(?:a|button)\b[^>]*>/g, '').replace(/\.\s*$/, '').trim();
    const text = heading.replace(/<span class="katex-html".*?<\/span>(?=<\/span>)/gs, '').replace(/<annotation[^>]*>(.*?)<\/annotation>/gs, '\u0001$1\u0002')
      .replace(/<math.*?\u0001(.*?)\u0002.*?<\/math>/gs, '$$$1$$').replace(/<[^>]+>/g, '').replace(/&#39;/g, "'").replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\u200b/g, '').replace(/\s+/g, ' ').trim();
    headings[m[1]] = {html: heading, text};
  }
  const sections = leanSections(report, {proofs, headings: Object.fromEntries(report.sentences.filter(s => s.label)
    .map(s => [s.label, headings[s.label.replace(/[^A-Za-z0-9]+/g, '-')]]).filter(([, h]) => h))});
  // (a reading can leave a superscript without its argument, `\\gamma^_{x}`: shown as an empty one)
  const tex = (source, display = false) => katex.renderToString(source.replace(/\^(?=_|\s|\)|$)/g, '^{}'), {displayMode: display, throwOnError: false, strict: 'ignore', macros: {'\\CC': '\\mathcal{C}'}, output: 'htmlAndMathml'});
  const cleanTitle = title.replace(/, compiled from its source$/, '');
  fs.mkdirSync(path.join(destination, 'lean'), {recursive: true});
  fs.writeFileSync(path.join(destination, 'lean', 'index.html'), renderLeanVersion(report, sections, {
    title: cleanTitle, paperId, reader: url(page), home: url('leanify/'), source: repositorySource, download: url(page + 'lean/article.lean'),
    assets: {icon: url('assets/favicon.svg'), styles: [url('assets/katex/katex.min.css'), url('assets/style.css'), url('assets/leanify-reader.css'), url('assets/leanify-site.css')]},
    links: [{href: url(page), label: 'Article'}, {href: url(page + 'verify/'), label: 'Check it yourself'}],
    reading: source => tex(source),
    symbol: s => tex(s.startsWith('^') ? '(\\cdot)' + s : s === '\\widehat' ? '\\widehat{\\cdot}' : s),
  }));
  fs.writeFileSync(path.join(destination, 'lean', 'article.lean'), leanText(report, sections, {title: cleanTitle, paperId,
    sourceURL: repositorySource ? repositorySource.replace('/blob/', '/tree/') + `Papers/${paperId}/Source` : ''}));
  // The reader's guide: how to have Lean check the certificate on one's own machine.
  {
    const [, repository = 'https://github.com/Corrram/lean-verifications', commit = ''] = /^(https:\/\/github\.com\/[^/]+\/[^/]+)\/blob\/([0-9a-f]{40})\/$/.exec(repositorySource) ?? [];
    const manifest = path.join(root, 'lake-manifest.json');
    const leanifyRevision = fs.existsSync(manifest) ? JSON.parse(fs.readFileSync(manifest, 'utf8')).packages.find(p => p.name === 'leanify')?.rev ?? '' : '';
    fs.mkdirSync(path.join(destination, 'verify'), {recursive: true});
    fs.writeFileSync(path.join(destination, 'verify', 'index.html'), renderVerifyGuide(report, {
      title: cleanTitle, paperId, reader: url(page), home: url('leanify/'), leanVersion: url(page + 'lean/'), articleURL: url(page + 'article.tex'),
      repository, commit, toolchain: fs.readFileSync(path.join(root, 'lean-toolchain'), 'utf8').trim(), leanifyRevision,
      // (the file is published byte for byte, so its id is that of the published file)
      articleBlob: gitBlobId(fs.readFileSync(path.join(dir, 'article.tex'))), readme: fs.existsSync(path.join(dir, 'README.md')),
      assets: {icon: url('assets/favicon.svg'), styles: [url('assets/katex/katex.min.css'), url('assets/style.css'), url('assets/leanify-reader.css'), url('assets/leanify-site.css')]},
      links: [{href: url(page), label: 'Article'}, {href: url(page + 'lean/'), label: 'Lean version'}],
    }));
  }
  // (a script, not JSON to fetch: the reader takes its proofs from `window.lmProofs`)
  fs.writeFileSync(path.join(destination, 'proofs.js'), `window.lmProofs = ${JSON.stringify(proofs).replaceAll('<', '\\u003c')};\n`);
  fs.copyFileSync(path.join(dir, 'article.tex'), path.join(destination, 'article.tex'));
  fs.copyFileSync(reportPath, path.join(destination, 'article.leanify.json'));
  if (fs.existsSync(path.join(dir, 'article.leanify.md')))
    fs.copyFileSync(path.join(dir, 'article.leanify.md'), path.join(destination, 'article.leanify.md'));
  if (own) {
    fs.mkdirSync(path.join(destination, 'images'), {recursive: true});
    for (const figure of Object.values(figures))
      fs.copyFileSync(path.join(dir, figure.source.replace(/^source\//, '')), path.join(destination, 'images', figure.filename));
  }
  fs.mkdirSync(path.join(out, 'assets'), {recursive: true});
  fs.copyFileSync(path.join(reader, 'reader.css'), path.join(out, 'assets/leanify-reader.css'));
  // (the client side is the site's: `assets/leanify-site.js`, copied with the other assets)
  return {report, page};
}
