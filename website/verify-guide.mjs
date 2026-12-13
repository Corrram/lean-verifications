// The reader's guide to an article's certificate (`/leanify/<id>/verify/`): how to have
// Lean check it on one's own machine, what a success says, and what it does not cover.
// Every command and every number on the page is that of the article: they come from its
// report and from the commit that is published.
import {createHash} from 'node:crypto';

const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const n = (k, word, many = word + 's') => `${k} ${k === 1 ? word : many}`;

/** The id that `git hash-object` prints for a file with these bytes. */
export const gitBlobId = bytes => createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex');

/** What the report says in numbers: the lines a reader compares with the build's summary. */
export function certificateFacts(report) {
  const count = status => report.claims.filter(c => c.status === status).length;
  const sentences = report.sentences.length;
  return {
    claims: report.claims.length, text: count('text'), companion: count('companion'), quoted: count('quoted'),
    refuted: count('refuted'), unverified: count('unverified'),
    definitions: report.definitions.length, defined: report.definitions.filter(d => d.justification && !d.undefined).length,
    sentences, read: report.sentences.filter(s => s.outcome === 'compiled').length, failed: report.sentences.filter(s => s.outcome === 'failed').length,
    axioms: report.axioms ?? [], given: report.notDefined ?? [],
  };
}

/** A claim to look at in Lean: the first proved claim of a result, or else the first proved claim. */
export function sampleClaim(report) {
  const proved = report.claims.filter(c => c.status === 'text' || c.status === 'companion');
  const inResult = c => { const s = report.sentences[c.sentence]; return s && s.label && !['text', 'proof'].includes(s.environment); };
  return proved.find(inResult) ?? proved[0] ?? null;
}

/**
 * The page. `repository` is the address of the repository, `commit` the published commit,
 * `toolchain` the contents of `lean-toolchain`, `leanifyRevision` the pinned revision of
 * Leanify; `articleBlob` is the `git hash-object` id of `article.tex`, and `reader`,
 * `articleURL` and `leanVersion` are the addresses of the article's pages on the site.
 * `readme`: the folder of the source has a README.
 */
export function renderVerifyGuide(report, {title, paperId, reader, home = '', leanVersion, articleURL, repository, commit = '', toolchain = '', leanifyRevision = '', articleBlob, readme = false, assets, links = []}) {
  const f = certificateFacts(report);
  const ns = report.namespace;
  const folder = `Papers/${paperId}/Source`;
  const target = `${ns}.Certified`;
  const at = commit ? `${repository}/blob/${commit}/` : `${repository}/blob/main/`;
  const tree = commit ? `${repository}/tree/${commit}/${folder}` : `${repository}/tree/main/${folder}`;
  const proofsModule = (report.claims[0]?.module ?? `${ns}.Proofs`).split('.').pop();
  const leanify = leanifyRevision ? `https://github.com/Corrram/leanify/blob/${leanifyRevision}/` : 'https://github.com/Corrram/leanify/blob/main/';
  const standard = ['propext', 'Classical.choice', 'Quot.sound'];
  const extra = f.axioms.filter(a => !standard.includes(a));
  const code = text => `<pre class="lm-code"><code>${esc(text)}</code></pre>`;
  const sample = sampleClaim(report);
  const proved = f.text + f.companion;

  const expected = [
    `<strong>${n(f.claims, 'claim')}</strong>: ${f.text} derived in the text from the claims they cite, ${f.companion} justified by companion proofs (the formalization), ${f.quoted} quoted from the literature and assumed, ${f.refuted} refuted, <strong>${f.unverified} not verified</strong>`,
    `<strong>${n(f.definitions, 'definition')}</strong>, of which ${f.defined} ${f.defined === 1 ? 'is' : 'are'} shown to be well defined`,
    `<strong>Axioms:</strong> ${f.axioms.map(a => `<code>${esc(a)}</code>`).join(', ')}${extra.length ? '' : ' (the standard axioms of Lean), nothing else'}`,
  ];
  const notCovered = [
    `<strong>The reading.</strong> That a generated Lean statement says what its printed sentence says rests on Leanify’s grammar and vocabulary (version ${esc(report.leanify)}${leanifyRevision ? `, pinned at <a href="https://github.com/Corrram/leanify/tree/${esc(leanifyRevision)}" rel="noopener"><code>${esc(leanifyRevision.slice(0, 7))}</code></a>` : ''}). Lean does not judge that, and you can: the <a href="${esc(reader)}">article page</a> shows every reading beside its sentence, and the <a href="${esc(leanVersion)}">Lean version</a> lists all statements.`,
    `<strong>The sentences that are not read.</strong> Leanify reads ${f.read} of the ${n(f.sentences, 'sentence')}${f.failed ? ` (${f.failed} more did not compile, and the article page marks them)` : ''}. The others, among them most sentences of the printed proofs, assert nothing that is checked: the claims are proved by the formalization, which need not follow the printed argument.`,
    f.quoted ? `<strong>The quoted results.</strong> ${n(f.quoted, 'claim')} ${f.quoted === 1 ? 'is' : 'are'} quoted from the literature and assumed. The report says which claims rest on them.` : '',
    f.given.length ? `<strong>Notions taken as given.</strong> The article uses without defining them: ${f.given.map(esc).join(', ')}. Nothing is assumed about them beyond their types.` : '',
    '<strong>Lean itself.</strong> Its kernel and the three standard axioms, as in every Lean proof.',
  ].filter(Boolean);

  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · Check it yourself · Leanify</title>
${assets.icon ? `<link rel="icon" href="${esc(assets.icon)}" type="image/svg+xml">` : ''}${assets.styles.map(href => `<link rel="stylesheet" href="${esc(href)}">`).join('')}</head>
<body class="lm-compiled lv-page vg-page"><a class="lm-skip" href="#vg-main">Skip to the guide</a>
<header class="lm-bar">${home ? `<a class="lm-brand" href="${esc(home)}" title="All Leanify-certified articles">Leanify</a>` : '<span class="lm-brand">Leanify</span>'}<span class="lm-title">${esc(title)}: check it yourself</span>
<nav class="lm-links">${links.map(l => `<a href="${esc(l.href)}">${esc(l.label)}</a>`).join('')}</nav></header>
<main id="vg-main" class="lv-main vg-main" tabindex="-1">
<section class="lm-summary"><p class="lm-kicker">Reader’s guide</p>
<h1>Check the certificate yourself</h1>
<p>The <a href="${esc(reader)}">article page</a> says that Lean has proved ${proved} of the ${n(f.claims, 'claim')} read from <em>${esc(title)}</em>, and that ${f.defined} of its ${n(f.definitions, 'definition')} are well defined. You need not take that from this website. The article’s source and every Lean file are public, and two commands have Lean check them again on your machine. This page gives the commands, says what a success means, and what it does not cover.</p>
<p class="lm-small">Published version: ${commit ? `commit <a href="${esc(repository)}/commit/${esc(commit)}" rel="noopener"><code>${esc(commit.slice(0, 7))}</code></a> · ` : ''}${toolchain ? `toolchain <code>${esc(toolchain)}</code> · ` : ''}Leanify ${esc(report.leanify)} · pin of the article <code>${esc(report.sourceHash)}</code></p></section>

<section class="vg-step"><h2><span class="vg-n">1</span>Get the files</h2>
<p>You need <a href="https://git-scm.com/" rel="noopener">Git</a> and <a href="https://github.com/leanprover/elan" rel="noopener">elan</a>, the installer of Lean. The version of Lean that the repository asks for${toolchain ? ` (<code>${esc(toolchain)}</code>)` : ''} is then fetched by itself.</p>
${code(`git clone ${repository}.git\ncd ${repository.split('/').pop()}${commit ? `\ngit checkout ${commit}` : ''}`)}
${commit ? '<p class="lm-small">The last line takes the files exactly as this site was built from them.</p>' : ''}</section>

<section class="vg-step"><h2><span class="vg-n">2</span>Let Lean check the certificate</h2>
${code(`lake exe cache get\nlake build ${target}`)}
<p>The first command downloads Mathlib in compiled form (a few gigabytes). The second compiles the formalization of the paper and then the certificate: several minutes on a fast machine, longer on a laptop. It ends with <code>Build completed successfully</code>, or it stops at the first error. Lines that begin with <code>Error in Linarith</code> on the way are notes of a proof tactic that tried a step in vain and went on. They are not errors of the build.</p>
<p>In this build Lean’s kernel checks four things, each in a file of <a href="${esc(tree)}" rel="noopener"><code>${esc(folder)}</code></a>:</p>
<ul>
<li><code>Compiled.lean</code>, <strong>the text.</strong> It reads <code>article.tex</code> and stops if the contents are not the pinned ones (<code>${esc(report.sourceHash)}</code>). The build is about this text and no other.</li>
<li><code>Article.lean</code>, <strong>the statements.</strong> Leanify generates a Lean statement <code>claimK</code> for every claim that it reads, and a Lean definition for every definition. No statement is written by hand.</li>
<li><code>${esc(proofsModule)}.lean</code> and the files it imports, <strong>the proofs</strong>, from the formalization in <code>Papers/${esc(paperId)}</code>.</li>
<li><code>Certified.lean</code>, <strong>the certificate.</strong> A proof counts only if it proves exactly the generated statement of its claim. The certificate may depend on the three standard axioms of Lean${f.quoted ? ' and on the results that the article quotes from the literature' : ''}, and on nothing else: any other axiom stops the build. A proof with a gap (<code>sorry</code>) does not count.</li>
</ul></section>

<section class="vg-step"><h2><span class="vg-n">3</span>Read the result</h2>
<p>A successful build says that every proof that Lean was given is correct. It does not say by itself that every claim has one: a claim without a proof is reported as <em>not verified</em>. So read the summary. The build prints it near its end, in one line (<code>${f.claims} claims: … ${f.unverified} unverified … ${f.defined} definitions well defined. Axioms: […]</code>), and writes it at the top of <code>${esc(folder)}/article.leanify.md</code>. For this article it has to say:</p>
<ul class="vg-expect">${expected.map(line => `<li>${line}</li>`).join('')}</ul>
<p>Then make sure that these are the files you were reading:</p>
${code(`git status --short ${folder}\ngit hash-object ${folder}/article.tex`)}
<p>The first command prints nothing: the reports that your build wrote are those of the repository, which this site shows. The second prints <code>${esc(articleBlob)}</code>, and so does <code>git hash-object</code> on <a href="${esc(articleURL)}">the source that this site serves</a>: the article on these pages is the text that Lean compiled.</p></section>

${sample ? `<section class="vg-step"><h2><span class="vg-n">4</span>Look at one statement in Lean <span class="vg-optional">optional</span></h2>
<p>To see for yourself what was proved, ask Lean. Save these lines as <code>Check.lean</code> in the folder of the repository:</p>
${code(`import ${target}\n\n#print ${ns}.claim${sample.index}\n#check ${ns}.verified${sample.index}\n#print axioms ${ns}.certificate`)}
<p>and run</p>
${code('lake env lean Check.lean')}
<p>The first answer is the statement of claim ${sample.index}, which Leanify reads from <a href="${esc(reader)}#sentence-${sample.sentence + 1}">sentence ${sample.sentence + 1}</a>: it is the one that the article page shows there under <strong>Lean statement</strong>. The second says that it is proved, together with <code>meaningful${sample.index}</code> (every expression in it is defined). The third lists the axioms that the whole certificate depends on.</p></section>` : ''}

<section class="vg-step"><h2><span class="vg-n">${sample ? 5 : 4}</span>See it refuse a changed text <span class="vg-optional">optional</span></h2>
<p>The certificate belongs to one text. Change a character in a formula of <code>${esc(folder)}/article.tex</code>, and add an empty line at the end of <code>${esc(folder)}/Compiled.lean</code> (Lake compiles a Lean file again only when that file changes, and it does not watch the article). Then repeat the build:</p>
${code(`lake build ${target}`)}
<p>It stops: <code>article.tex is pinned as ${esc(report.sourceHash)} but its contents are …</code>. Accepting the new pin does not rescue a false statement either. The Lean statement is generated again from the changed sentence, and a proof that does not prove it stops the build. Undo the change with</p>
${code(`git checkout -- ${folder}`)}</section>

<section class="vg-step"><h2>What this does not check</h2>
<ul>${notCovered.map(line => `<li>${line}</li>`).join('')}</ul>
<p class="lm-small">Leanify’s own account of this boundary: <a href="${esc(leanify)}docs/pipeline.md#what-is-trusted-and-the-audit" rel="noopener">What is trusted, and the audit</a>.${readme ? ` The folder’s <a href="${esc(at + folder)}/README.md" rel="noopener">README</a> says what each file is.` : ''}</p></section>
</main></body></html>`;
}
