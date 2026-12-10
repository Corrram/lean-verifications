import test from 'node:test';
import assert from 'node:assert/strict';
import {argumentOf, leanSections, leanText, linkDefinitions, renderLeanVersion} from './lean-version.mjs';

const report = {
  leanify: '0.10.0', sourceHash: 'fnv1a64:0', namespace: 'Papers.P.Source', axioms: ['propext'],
  sentences: [
    {index: 0, outcome: 'compiled', environment: 'text', label: '', env: 0, line: 3, definitions: [0], claims: []},
    {index: 1, outcome: 'prose', environment: 'text', label: '', env: 0, line: 4},
    {index: 2, outcome: 'compiled', environment: 'theorem', label: 'thm:main', env: 1, line: 8, definitions: [], claims: [0]},
    {index: 3, outcome: 'compiled', environment: 'proof', label: '', env: 2, line: 12, definitions: [], claims: [1]},
    {index: 4, outcome: 'compiled', environment: 'text', label: '', env: 0, line: 20, definitions: [1], claims: []},
  ],
  definitions: [
    {name: 'Phi', symbol: '\\Phi', lean: 'fun x => x + 1', justification: 'Papers.P.Source.Proofs.defined0'},
    {name: 'e', symbol: 'e', lean: 'Phi 0', justification: 'Papers.P.Source.Proofs.defined1'},
  ],
  claims: [
    {role: 'statement', status: 'companion', reading: 'x<\\Phi(x)', lean: '∀ (x : ℝ), x < Phi x', premises: [], justification: 'Papers.P.Source.Proofs.proof0'},
    {role: 'proof step', status: 'text', reading: '0<1', lean: '0 < 1', premises: [0], justification: 'Papers.P.Source.Proofs.proof1'},
  ],
};
const proofs = {
  proof0: {code: 'theorem proof0 : obligation0 := by\n  exact Bridge.claim0', file: 'Papers/P/Source/Proofs.lean', line: 5, uses: ['claim0']},
  claim0: {code: 'theorem claim0 : claim0 := by\n  intro x\n  simp [Phi]', file: 'Papers/P/Source/Bridge.lean', line: 9, uses: []},
  proof1: {code: 'theorem proof1 : obligation1 := by\n  norm_num', file: 'Papers/P/Source/Proofs.lean', line: 9, uses: []},
};
const headings = {'thm:main': {text: 'Theorem 1.1 (Main)', html: 'Theorem 1.1 (Main)'}};

test('an entry of the certificate that hands over is followed to the lemma with the argument', () => {
  assert.equal(argumentOf('proof0', proofs).name, 'claim0');
  assert.equal(argumentOf('proof1', proofs).name, 'proof1');
  assert.equal(argumentOf('missing', proofs), null);
});

test('the sections follow the article: running text, a result, its proof, running text again', () => {
  const sections = leanSections(report, {headings, proofs});
  assert.deepEqual(sections.map(s => [s.kind, s.title, s.items.map(i => i.kind + i.index)]), [
    ['text', 'Running text', ['definition0']],
    ['result', 'Theorem 1.1 (Main)', ['claim0']],
    ['proof', 'Proof of Theorem 1.1 (Main)', ['claim1']],
    ['text', 'Running text', ['definition1']],
  ]);
  assert.equal(new Set(sections.map(s => s.id)).size, 4);
});

test('the text states every definition and claim and names its proof', () => {
  const text = leanText(report, leanSections(report, {headings, proofs}), {title: 'T', paperId: 'P'});
  assert.match(text, /\/-! ## Theorem 1\.1 \(Main\) \(thm:main\) -\/\n\n\/-- Claim 0, statement \(line 8\): proved\. Proof: Papers\/P\/Source\/Bridge\.lean, line 9 \(claim0\) -\/\ntheorem claim0 :\n  ∀ \(x : ℝ\), x < Phi x/);
  assert.match(text, /Claim 1, proof step \(line 12\): proved, derived from the claims it cites, from claim 0\./);
  assert.match(text, /def Phi :=\n  fun x => x \+ 1/);
});

test('names of definitions are linked, bound variables and longer names are not', () => {
  const names = new Set(['Phi', 'e', 'rho']);
  const link = n => `[${n}]`;
  assert.equal(linkDefinitions('∀ (x e : ℝ), Phi x < e ∧ Foo.rho x = rho', names, link), '∀ (x e : ℝ), [Phi] x &lt; e ∧ Foo.rho x = [rho]');
  assert.equal(linkDefinitions('∃ x, rho x = e', names, link), '∃ x, [rho] x = [e]');
  assert.equal(linkDefinitions('fun e => e + Phi e', names, link), 'fun e =&gt; e + [Phi] e');
});

test('the page links each statement to its sentence, its definitions and its proof', () => {
  const html = renderLeanVersion(report, leanSections(report, {headings, proofs}), {title: 'T', paperId: 'P',
    assets: {styles: []}, links: [], reader: '/r/', source: 'https://example.org/blob/abc/', download: '/r/lean/article.lean', reading: t => t, symbol: t => t});
  assert.match(html, /id="claim-0"/);
  assert.match(html, /href="\/r\/#sentence-3"/);
  assert.match(html, /x &lt; <a class="lm-def" href="#definition-0">Phi<\/a> x/);
  assert.match(html, /Proved by <code>claim0<\/code>, <a href="https:\/\/example\.org\/blob\/abc\/Papers\/P\/Source\/Bridge\.lean#L9"/);
  assert.match(html, /href="\/r\/#article-thm-main"/);
  // a definition does not link to itself
  assert.doesNotMatch(html, /def <a/);
});
