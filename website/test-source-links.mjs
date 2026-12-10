import test from 'node:test';
import assert from 'node:assert/strict';
import { sourceLinkRewriter } from './source-links.mjs';

const root = '/home/runner/work/lean-verifications/lean-verifications';
const rewrite = sourceLinkRewriter({
  root,
  repo: 'https://github.com/Corrram/lean-verifications',
  sha: 'a'.repeat(40),
  packages: [
    { name: 'mathlib', url: 'https://github.com/leanprover-community/mathlib4.git', rev: 'b'.repeat(40) },
    { name: 'copula', url: 'https://github.com/Corrram/copula', rev: 'c'.repeat(40) },
    { name: 'lean-verifications', type: 'path', dir: '..' },
  ],
});

test('a dependency links to its pinned revision', () => {
  assert.equal(
    rewrite(`<a href="file://${root}/.lake/packages/mathlib/Mathlib/Order/Basic.lean#L10-L12">source</a>`),
    `<a href="https://github.com/leanprover-community/mathlib4/blob/${'b'.repeat(40)}/Mathlib/Order/Basic.lean#L10-L12">source</a>`);
  assert.equal(
    rewrite(`{"sourceLink":"file://${root}/.lake/packages/copula/Copula/Basic.lean#L1-L2"}`),
    `{"sourceLink":"https://github.com/Corrram/copula/blob/${'c'.repeat(40)}/Copula/Basic.lean#L1-L2"}`);
});

test('this repository links to the commit being published', () => {
  assert.equal(
    rewrite(`href="file://${root}/Papers/Rockel2026ExactBlest/Main.lean#L5-L9" href="file://${root}/docbuild/Handbook.lean"`),
    `href="https://github.com/Corrram/lean-verifications/blob/${'a'.repeat(40)}/Papers/Rockel2026ExactBlest/Main.lean#L5-L9" href="https://github.com/Corrram/lean-verifications/blob/${'a'.repeat(40)}/docbuild/Handbook.lean"`);
});

test('other text is left alone', () => {
  const core = '<a href="https://github.com/leanprover/lean4/blob/abc/src/Init/Core.lean#L1-L2">source</a>';
  assert.equal(rewrite(core), core);
  const unknown = `href="file://${root}/.lake/packages/unlisted/X.lean"`;
  assert.equal(rewrite(unknown), unknown);
});
