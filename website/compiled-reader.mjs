// Articles as Leanify compiles them: one source text, rendered with the status
// of every sentence from the kernel-checked certificate
// (Papers/<paper>/Source, `article.leanify.json`).
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';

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
export async function buildCompiledReader({root, out, url, api, route, page = route + 'compiled/', evidence, paperId = 'Rockel2026ExactBlest',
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
  const html = renderCompiledReader({
    title, source, bibliography: bbl, report, config,
    figureURL,
    sourceURL, sourceDate: config.sourceDate ?? '',
    assets: {icon: url('assets/favicon.svg'), styles: [url('assets/katex/katex.min.css'), url('assets/style.css'), url('assets/leanify-reader.css')],
      script: url('assets/leanify-reader.js')},
    links: [{href: url('leanify/'), label: 'Leanify-certified articles'}, {href: url(route), label: 'Original article + companion'}, {href: url(page + 'article.tex'), label: 'Compiled source'},
      {href: url(page + 'article.leanify.json'), label: 'Certificate report'}],
    declarationURL: (name, module) => module ? api(module) + '#' + name : null,
    intro: `This page renders <code>Papers/${paperId}/Source/article.tex</code>, the text that the Lean kernel compiles. ` +
      'Every symbol it uses is defined earlier in the article. Each marker reports what the certificate checked for its sentence: ' +
      'a green sentence follows in Lean from exactly the results it cites; a blue one is a cited result, proved through the companion development.',
  });
  if (own) {
    if (lenient.skipped.length) console.warn(`${paperId}: shown as source, not rendered: ${[...new Set(lenient.skipped)].join(', ')}`);
    lenient(false);
  }
  const destination = path.join(out, page);
  fs.mkdirSync(destination, {recursive: true});
  fs.writeFileSync(path.join(destination, 'index.html'), html);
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
  fs.copyFileSync(path.join(reader, 'reader.js'), path.join(out, 'assets/leanify-reader.js'));
  return {report, page};
}
