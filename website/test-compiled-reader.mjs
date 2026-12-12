import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {leanProofs, proofFiles, withSiteLayer} from './compiled-reader.mjs';

// (as `declarations` of the pinned Leanify reader: one entry per top-level declaration)
const declarations = (text, file) => [...text.matchAll(/^theorem (\w+)[^\n]*(?:\n(?!theorem )[^\n]*)*/gm)]
  .map(m => ({name: m[1], code: m[0].trimEnd(), file, line: text.slice(0, m.index).split('\n').length}));

function paper() {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'compiled-reader-'));
  const source = path.join(root, 'Papers/P/Source');
  fs.mkdirSync(source, {recursive: true});
  fs.writeFileSync(path.join(source, 'Proofs.lean'), 'theorem proof0 : obligation0 := by\n  exact Bridge.claim0\n');
  fs.writeFileSync(path.join(source, 'Bridge.lean'), 'theorem claim0 : claim0 := by\n  exact main_result\n\ntheorem unused : True := trivial\n');
  fs.writeFileSync(path.join(source, 'Compiled.lean'), 'theorem claim0 : True := trivial\n');
  fs.writeFileSync(path.join(root, 'Papers/P/Main.lean'), 'theorem main_result : True := trivial\n');
  return root;
}

test('the proofs of an article are those beside it, then the paper’s development', () => {
  const root = paper();
  assert.deepEqual(proofFiles(root, 'P'), ['Papers/P/Source/Bridge.lean', 'Papers/P/Source/Proofs.lean', 'Papers/P/Main.lean']);
});

test('a justification is followed down to the development, with the place of every step', () => {
  const root = paper();
  const proofs = leanProofs({claims: [{justification: 'Papers.P.Source.Proofs.proof0'}], definitions: [{justification: null}]},
    root, proofFiles(root, 'P'), declarations);
  assert.deepEqual(Object.keys(proofs), ['proof0', 'claim0', 'main_result']);
  assert.deepEqual(proofs.proof0.uses, ['claim0']);
  assert.deepEqual({file: proofs.claim0.file, line: proofs.claim0.line, uses: proofs.claim0.uses},
    {file: 'Papers/P/Source/Bridge.lean', line: 1, uses: ['main_result']});
  assert.equal(proofs.main_result.file, 'Papers/P/Main.lean');
});

test('the page learns where the repository is, before the inspector data', () => {
  const html = withSiteLayer('<body><script id="lm-data" type="application/json">{}</script></body>', {source: 'https://example.org/blob/abc/'});
  assert.match(html, /<script id="lm-site" type="application\/json">\{"source":"https:\/\/example.org\/blob\/abc\/"\}<\/script><script id="lm-data"/);
  assert.throws(() => withSiteLayer('<body></body>', {source: ''}));
  // the name in the bar leads back to the index, and the further files stand before the legend
  const page = '<header class="lm-bar"><span class="lm-brand">Leanify</span></header><fieldset class="lm-legend"></fieldset><script id="lm-data" type="application/json">{}</script>';
  const layered = withSiteLayer(page, {source: '', home: '/s/leanify/', more: [{href: '/s/a.tex', label: 'the source & more'}]});
  assert(layered.includes('<a class="lm-brand" href="/s/leanify/"'));
  assert(layered.includes('<p class="lm-small lm-more">Further files: <a href="/s/a.tex">the source &amp; more</a></p><fieldset class="lm-legend">'));
  assert.throws(() => withSiteLayer('<script id="lm-data" type="application/json">{}</script>', {source: '', home: '/s/leanify/'}));
});
