// Articles as Leanify compiles them: one source text, rendered with the status of every
// sentence from the kernel-checked certificate (Papers/<paper>/Source,
// `article.leanify.json`). The pages are written by Leanify's reader (`reader/pages.mjs`
// of the package: the article, its Lean version, the guide to checking the certificate);
// this file gives them the addresses of this site.
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {readerFolder} from './reader-package.mjs';

/** The address of the repository and the commit that a link to a file names
    (`https://github.com/<owner>/<name>/blob/<commit>/`). */
export function publishedAt(source) {
  const [, url = 'https://github.com/Corrram/lean-verifications', commit = ''] = /^(https:\/\/github\.com\/[^/]+\/[^/]+)\/blob\/([0-9a-f]{40})\/$/.exec(source) ?? [];
  return {url, commit};
}

/**
 * Build the reader of `Papers/<paperId>/Source/article.tex` at `page` (the article's
 * place in the Leanify section, `leanify/<id>/`). `route` is the companion of the
 * original article, which the reader links to and, for a source folder without its own
 * figures, takes its figure renderings from. `example` is the folder with the article's
 * pinned bibliography and figure map (`article-map.json`); `evidence.assets` are the
 * pinned figure renderings.
 *
 * A source folder that is complete in itself takes none of these: with `article.bbl`
 * beside `article.tex`, the bibliography, the figures (`images/`, as the article
 * includes them) and the title, address and date of the source (`reader.json`) are
 * those of the folder, and the page is the article that was certified, whatever
 * version the companion page beside it shows.
 */
export async function buildCompiledReader({root, out, url, api, source: repositorySource = '', route, page = route + 'compiled/', evidence, paperId = 'Rockel2026ExactBlest',
    example = 'examples/paper-bridge', bibliography = 'source/exact-blest-regions.bbl',
    title = 'Blest’s rank correlation, compiled from its source', sourceURL = 'https://arxiv.org/abs/2609.27634v1'}) {
  const reader = readerFolder(root);
  if (!reader) {
    console.warn('Skipping the compiled-source reader: Leanify’s reader is not fetched (npm run reader, in website/)');
    return null;
  }
  const dir = path.join(root, 'Papers', paperId, 'Source');
  if (!route && !fs.existsSync(path.join(dir, 'article.bbl'))) throw new Error(`${paperId}: an article without a companion needs article.bbl beside article.tex`);
  const texPath = path.join(dir, 'article.tex');
  if (!fs.existsSync(path.join(dir, 'article.leanify.json'))) {
    console.warn(`Skipping the compiled-source reader of ${paperId}: build Papers.${paperId}.Source.Certified first`);
    return null;
  }
  const load = name => import(pathToFileURL(path.join(reader, name)).href);
  const {writeReaderPages, stamped} = await load('pages.mjs');
  let article;
  if (fs.existsSync(path.join(dir, 'article.bbl'))) {
    // (an article in a journal's class: what the reader does not render is shown as source)
    const meta = fs.existsSync(path.join(dir, 'reader.json')) ? JSON.parse(fs.readFileSync(path.join(dir, 'reader.json'), 'utf8')) : {};
    article = {meta, title: meta.title ?? title};
  } else {
    const {parseArticle} = await load('article.mjs');
    const {resolveFigureAssets} = await load('figures.mjs');
    const bbl = fs.readFileSync(path.join(root, example, bibliography), 'utf8');
    const config = JSON.parse(fs.readFileSync(path.join(root, example, 'article-map.json'), 'utf8'));
    const figures = resolveFigureAssets(parseArticle(fs.readFileSync(texPath, 'utf8'), bbl, {referenceChoices: config.referenceChoices}), config.figureAssets, evidence.assets);
    article = {meta: {}, title, bibliography: bbl, config, sourceURL, sourceDate: config.sourceDate ?? '', strict: true,
      figureURL: image => url(route + 'images/' + figures[image].filename)};
  }
  const pages = writeReaderPages({
    texPath, out: path.join(out, page), ...article,
    shortTitle: article.title.replace(/, compiled from its source$/, ''),
    address: file => url(page + file),
    // (KaTeX is the site's own copy; the reader's files are copied to `assets/leanify/`)
    asset: name => name.startsWith('katex/') ? url('assets/' + name) : stamped(url('assets/leanify/' + name), name),
    icon: url('assets/favicon.svg'),
    repository: {...publishedAt(repositorySource), top: root},
    // (the proofs hand over to the paper's development, one folder up)
    development: ['..'],
    home: {href: url('leanify/'), title: 'All Leanify-certified articles'},
    more: route ? [{href: url(route), label: 'the original article with its companion'}] : [],
    declarationURL: (name, module) => module ? api(module) + '#' + name : null,
  });
  if (pages.skipped.length) console.warn(`${paperId}: shown as source, not rendered: ${pages.skipped.join(', ')}`);
  return {report: pages.report, page};
}

/** Copy the reader's stylesheets and script to the site's assets. */
export async function copyReaderFiles(root, out) {
  const reader = readerFolder(root);
  if (!reader) return;
  const {copyReaderAssets} = await import(pathToFileURL(path.join(reader, 'pages.mjs')).href);
  copyReaderAssets(path.join(out, 'assets/leanify'), {katex: false});
}
