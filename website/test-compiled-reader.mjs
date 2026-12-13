import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {buildCompiledReader, copyReaderFiles, publishedAt} from './compiled-reader.mjs';
import {readerFolder, readerPin} from './reader-package.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '..');
const reader = readerFolder(root);
const {sourcePin} = await import(pathToFileURL(path.join(reader, 'reader.mjs')).href);

const source = String.raw`\title{A compiled note}
\author{A mathematician}
\begin{document}
\maketitle
\section{Squares}
For a real number $x$, let $q(x)\coloneqq x^2$.
\begin{theorem}[Squares]\label{thm:q}
Every real number $x$ satisfies $q(x)\ge0$.
\end{theorem}
\end{document}`;
const at = needle => source.indexOf(needle);
const report = {
  article: 'article.tex', namespace: 'Papers.P.Source', leanify: '0.10.0', sourceHash: sourcePin(source), verified: [0], axioms: ['propext'], notDefined: [],
  definitions: [{index: 0, name: 'q', symbol: 'q', key: 'q', sentence: 0, lean: 'fun x => x ^ 2', wellDefined: 'True', justification: 'Papers.P.Source.Proofs.defined0', module: 'Papers.P.Source.Proofs'}],
  claims: [{index: 0, sentence: 1, role: 'statement', cites: [], premises: [], status: 'companion', rank: 0, reading: '\\forall x, q(x)\\ge 0', lean: '∀ x, 0 ≤ q x',
    meaningful: 'True', justification: 'Papers.P.Source.Proofs.proof0', module: 'Papers.P.Source.Proofs'}],
  sentences: [
    {index: 0, start: at('For a real'), stop: at('x^2$.') + 5, line: 6, column: 1, environment: 'text', env: 0, label: '', outcome: 'compiled', definitions: [0], claims: []},
    {index: 1, start: at('Every real'), stop: at('ge0$.') + 5, line: 8, column: 1, environment: 'theorem', env: 1, label: 'thm:q', outcome: 'compiled', definitions: [], claims: [0]},
  ],
};

/** A repository like this one, with one article whose folder is complete in itself. */
function repository() {
  const top = fs.mkdtempSync(path.join(os.tmpdir(), 'compiled-reader-'));
  const dir = path.join(top, 'Papers/P/Source');
  fs.mkdirSync(dir, {recursive: true});
  fs.writeFileSync(path.join(top, 'lakefile.toml'), 'name = "papers"\n');
  fs.writeFileSync(path.join(top, 'lean-toolchain'), 'leanprover/lean4:v4.34.0\n');
  fs.writeFileSync(path.join(top, 'lake-manifest.json'), JSON.stringify({packages: [{name: 'leanify', rev: 'b'.repeat(40)}]}));
  fs.writeFileSync(path.join(dir, 'article.tex'), source);
  fs.writeFileSync(path.join(dir, 'article.bbl'), '');
  fs.writeFileSync(path.join(dir, 'article.leanify.json'), JSON.stringify(report));
  fs.writeFileSync(path.join(dir, 'article.leanify.md'), '# Leanify report\n');
  fs.writeFileSync(path.join(dir, 'reader.json'), JSON.stringify({title: 'The note, compiled from its source'}));
  fs.writeFileSync(path.join(dir, 'Proofs.lean'), 'theorem proof0 : obligation0 := by\n  exact Bridge.claim0\n\ntheorem defined0 : True := trivial\n');
  fs.writeFileSync(path.join(dir, 'Bridge.lean'), 'theorem claim0 : claim0 := by\n  exact main_result\n');
  fs.writeFileSync(path.join(top, 'Papers/P/Main.lean'), 'theorem main_result : True := trivial\n');
  return top;
}

test('the reader is the one that is pinned for the site', () => {
  const pin = readerPin();
  if (pin) assert.match(pin.rev, /^[0-9a-f]{40}$/);
  assert(reader && fs.existsSync(path.join(reader, 'pages.mjs')), 'npm run reader fetches it');
});

test('a link to a file names the repository and the published commit', () => {
  assert.deepEqual(publishedAt(`https://github.com/Corrram/lean-verifications/blob/${'a'.repeat(40)}/`), {url: 'https://github.com/Corrram/lean-verifications', commit: 'a'.repeat(40)});
  assert.deepEqual(publishedAt(''), {url: 'https://github.com/Corrram/lean-verifications', commit: ''});
});

test('the pages of an article are Leanify’s, at the addresses of this site', async () => {
  const top = repository(), out = path.join(top, 'dist');
  const built = await buildCompiledReader({root: top, out, url: p => '/s/' + p, api: m => `/s/api/${m.replaceAll('.', '/')}.html`,
    source: `https://github.com/Corrram/lean-verifications/blob/${'a'.repeat(40)}/`, route: 'companions/p/', page: 'leanify/p/', paperId: 'P'});
  assert.equal(built.page, 'leanify/p/');
  const folder = path.join(out, 'leanify/p');
  for (const file of ['index.html', 'lean/index.html', 'lean/article.lean', 'verify/index.html', 'proofs.js', 'article.tex', 'article.leanify.json', 'article.leanify.md'])
    assert(fs.existsSync(path.join(folder, file)), file);
  const page = fs.readFileSync(path.join(folder, 'index.html'), 'utf8');
  // the bar: the way back to the index, and one link, to the files of the article and the guide
  assert(page.includes('<a class="lm-brand" href="/s/leanify/" title="All Leanify-certified articles">Leanify</a>'));
  assert(page.includes('<nav class="lm-links"><a href="/s/leanify/p/verify/">Source files and verification</a><a href="https://corrram.github.io/leanify/">What is Leanify?</a></nav>'));
  // the article begins the reading column: the further files are on the page of the guide
  assert.match(page, /<main id="lm-article" tabindex="-1">\s*<article class="mirror-full-article">/);
  assert(!page.includes('/s/companions/p/') && !page.includes('href="/s/leanify/p/lean/"'));
  // the site's own KaTeX, and the reader's files with the digest of their contents
  assert(page.includes('href="/s/assets/katex/katex.min.css"'));
  assert.match(page, /href="\/s\/assets\/leanify\/standalone\.css\?v=[0-9a-f]{10}"><link rel="stylesheet" href="\/s\/assets\/leanify\/reader\.css\?v=[0-9a-f]{10}"/);
  assert.match(page, /src="\/s\/leanify\/p\/proofs\.js\?v=[0-9a-f]{10}"><\/script><script defer src="\/s\/assets\/leanify\/reader\.js\?v=[0-9a-f]{10}"/);
  // the proofs: those beside the article, then the paper's development, linked at the published commit
  const proofs = fs.readFileSync(path.join(folder, 'proofs.js'), 'utf8');
  assert(proofs.includes('"file":"Papers/P/Source/Bridge.lean"') && proofs.includes('"file":"Papers/P/Main.lean"'));
  assert(page.includes(`"source":"https://github.com/Corrram/lean-verifications/blob/${'a'.repeat(40)}/"`));
  assert(page.includes('"justificationURL":"/s/api/Papers/P/Source/Proofs.html#Papers.P.Source.Proofs.proof0"'));
  // the two pages beside it go by the title of the article
  const guide = fs.readFileSync(path.join(folder, 'verify/index.html'), 'utf8');
  assert(guide.includes('<title>The note · Source files and verification · Leanify</title>'));
  for (const file of ['<a href="/s/leanify/p/article.tex">article.tex</a>', '<a href="/s/leanify/p/lean/">The Lean version</a>', '<a href="/s/leanify/p/article.leanify.md">article.leanify.md</a>',
    '<a href="/s/companions/p/">The original article with its companion</a>'])
    assert(guide.includes(file), file);
  for (const line of ['git clone https://github.com/Corrram/lean-verifications.git', `git checkout ${'a'.repeat(40)}`, 'lake build Papers.P.Source.Certified',
    'git hash-object Papers/P/Source/article.tex', 'from the formalization in <code>Papers/P</code>'])
    assert(guide.includes(line), line);
  assert(fs.readFileSync(path.join(folder, 'lean/index.html'), 'utf8').includes('<title>The note · Lean version · Leanify</title>'));

  await copyReaderFiles(top, out);
  for (const file of ['standalone.css', 'reader.css', 'reader.js']) assert(fs.existsSync(path.join(out, 'assets/leanify', file)), file);
  assert(!fs.existsSync(path.join(out, 'assets/leanify/katex')));
});

test('an article without a report is left out', async () => {
  const top = repository();
  fs.rmSync(path.join(top, 'Papers/P/Source/article.leanify.json'));
  const warn = console.warn;
  console.warn = () => {};
  try { assert.equal(await buildCompiledReader({root: top, out: path.join(top, 'dist'), url: p => p, api: m => m, route: 'companions/p/', page: 'leanify/p/', paperId: 'P'}), null); }
  finally { console.warn = warn; }
});
