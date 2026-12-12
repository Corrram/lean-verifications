import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {certificateFacts, gitBlobId, renderVerifyGuide, sampleClaim} from './verify-guide.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const report = {
  namespace: 'Papers.Demo.Source', leanify: '0.10.0', sourceHash: 'fnv1a64:0123456789abcdef', article: 'article.tex',
  axioms: ['propext', 'Classical.choice', 'Quot.sound'], notDefined: ['continuous'],
  sentences: [
    {index: 0, outcome: 'prose', environment: 'text', label: null},
    {index: 1, outcome: 'compiled', environment: 'text', label: null},
    {index: 2, outcome: 'compiled', environment: 'lemma', label: 'lem:a'},
    {index: 3, outcome: 'failed', environment: 'proof', label: 'lem:a'},
  ],
  claims: [
    {index: 0, sentence: 1, status: 'companion', module: 'Papers.Demo.Source.Proofs'},
    {index: 1, sentence: 2, status: 'text', module: 'Papers.Demo.Source.Proofs'},
    {index: 2, sentence: 2, status: 'unverified', module: 'Papers.Demo.Source.Proofs'},
  ],
  definitions: [{name: 'rho', justification: 'Papers.Demo.Source.Defined.wellDefined0'}],
};
const options = {
  title: 'A <demo> article', paperId: 'Demo', reader: '/s/leanify/demo/', leanVersion: '/s/leanify/demo/lean/', articleURL: '/s/leanify/demo/article.tex',
  repository: 'https://github.com/Corrram/lean-verifications', commit: 'a'.repeat(40), toolchain: 'leanprover/lean4:v4.34.0', leanifyRevision: 'b'.repeat(40),
  articleBlob: 'c'.repeat(40), assets: {icon: '', styles: ['/s/assets/leanify-site.css']}, links: [{href: '/s/leanify/demo/', label: 'Article'}],
};

test('the blob id is the one git prints', () => {
  const file = path.join(root, 'lean-toolchain');
  assert.equal(gitBlobId(fs.readFileSync(file)), execFileSync('git', ['hash-object', '--no-filters', file], {encoding: 'utf8'}).trim());
});

test('the numbers are those of the report', () => {
  assert.deepEqual(certificateFacts(report), {claims: 3, text: 1, companion: 1, quoted: 0, refuted: 0, unverified: 1, definitions: 1, defined: 1,
    sentences: 4, read: 2, failed: 1, axioms: ['propext', 'Classical.choice', 'Quot.sound'], given: ['continuous']});
});

test('the claim to look at is a proved claim of a result', () => {
  assert.equal(sampleClaim(report).index, 1);
  assert.equal(sampleClaim({...report, claims: report.claims.slice(0, 1)}).index, 0);
  assert.equal(sampleClaim({...report, claims: []}), null);
});

test('the guide gives the commands of the article at the published commit', () => {
  const html = renderVerifyGuide(report, options);
  for (const line of ['git clone https://github.com/Corrram/lean-verifications.git', `git checkout ${'a'.repeat(40)}`, 'lake exe cache get',
    'lake build Papers.Demo.Source.Certified', 'git status --short Papers/Demo/Source', 'git hash-object Papers/Demo/Source/article.tex',
    '#print Papers.Demo.Source.claim1', '#check Papers.Demo.Source.verified1', '#print axioms Papers.Demo.Source.certificate', 'git checkout -- Papers/Demo/Source'])
    assert(html.includes(line), line);
  assert(html.includes('c'.repeat(40)) && html.includes('fnv1a64:0123456789abcdef'));
  // what the build has to say, with the claim that is not verified
  assert(html.includes('<strong>3 claims</strong>') && html.includes('<strong>1 not verified</strong>'));
  assert(html.includes('proved 2 of the 3 claims'));
  assert(html.includes('Notions taken as given') && html.includes('1 more did not compile'));
  assert(html.includes('A &lt;demo&gt; article') && !html.includes('<demo>'));
  assert(html.includes(`https://github.com/Corrram/leanify/blob/${'b'.repeat(40)}/docs/pipeline.md#what-is-trusted-and-the-audit`));
});

test('quoted results are named as assumptions, and a build without a commit asks for none', () => {
  const quoted = {...report, claims: [...report.claims, {index: 3, sentence: 2, status: 'quoted', module: 'Papers.Demo.Source.Proofs'}],
    axioms: [...report.axioms, 'Papers.Demo.Source.Quoted.claim3']};
  const html = renderVerifyGuide(quoted, {...options, commit: ''});
  assert(html.includes('The quoted results') && html.includes('and on the results that the article quotes from the literature'));
  assert(html.includes('Papers.Demo.Source.Quoted.claim3') && !html.includes('nothing else</li>'));
  assert(!html.includes('git checkout aaaa'));
});
