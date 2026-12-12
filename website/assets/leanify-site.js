// Client side of the Leanify reader on this site. It reads the inspector data that the
// pinned Leanify reader writes into the page (`lm-data`) and the Lean proofs of the
// article (`proofs.js`), and answers two questions for every result and every sentence:
// how does Lean state it, and where is its proof.
(() => {
  const data = JSON.parse(document.getElementById('lm-data').textContent);
  const site = JSON.parse(document.getElementById('lm-site')?.textContent ?? '{}');
  const proofs = window.lmProofs || {};
  const panel = document.querySelector('.lm-inspector');
  const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const short = name => String(name ?? '').split('.').pop();
  const plural = (n, word) => `${n} ${word}${n === 1 ? '' : 's'}`;
  const empty = panel.innerHTML;
  // The package calls a claim that Lean proves without retracing the printed proof "checked by
  // the companion development". Say what a reader needs to know first: it is proved.
  const proved = 'Proved in Lean, as read from the text';
  for (const d of Object.values(data)) {
    if (d.status === 'companion') d.label = proved;
    for (const c of d.claims) if (c.status === 'companion') c.statusText = proved;
  }
  document.querySelectorAll('.lm-dot.lm-companion[aria-label]').forEach(b => b.setAttribute('aria-label', b.getAttribute('aria-label').replace(/:.*/, ': ' + proved)));
  for (const label of document.querySelectorAll('.lm-legend .lm-filter'))
    for (const n of label.childNodes) if (n.nodeType === 3 && n.data.trim() === 'Checked by the companion development') n.data = proved + ' ';

  function range(k) {
    const start = document.querySelector(`.lm-dot[data-sentence="${k}"]`);
    const end = document.querySelector(`.lm-end[data-sentence="${k}"]`);
    if (!start || !end) return null;
    const r = document.createRange();
    r.setStartAfter(start);
    r.setEndBefore(end);
    return r;
  }
  // The text of a marked sentence gets one box per line, drawn behind it. (A CSS highlight
  // paints every glyph box of a formula on its own: ragged tiles, plain to see on a dark page.)
  const article = document.getElementById('lm-article');
  const layer = document.createElement('div');
  layer.className = 'lm-marks';
  layer.setAttribute('aria-hidden', 'true');
  article.prepend(layer);
  const marked = {};
  function lineBoxes(r) {
    const rects = [];
    const walker = document.createTreeWalker(r.commonAncestorContainer, NodeFilter.SHOW_TEXT);
    for (let n = walker.currentNode.nodeType === 3 ? walker.currentNode : walker.nextNode(); n; n = walker.nextNode()) {
      if (!r.intersectsNode(n) || !n.data.trim() || n.parentElement.closest('.katex-mathml, .equation-number, .lm-marks, button')) continue;
      const part = document.createRange();
      part.selectNodeContents(n);
      if (n === r.startContainer) part.setStart(n, r.startOffset);
      if (n === r.endContainer) part.setEnd(n, r.endOffset);
      for (const b of part.getClientRects()) if (b.width > 0.5 && b.height > 0.5) rects.push(b);
    }
    // a glyph belongs to the line that holds its middle, or that it mostly overlaps (indices, fractions)
    rects.sort((a, b) => b.height - a.height);
    let lines = [];
    const add = (l, b) => { l.top = Math.min(l.top, b.top); l.bottom = Math.max(l.bottom, b.bottom); l.left = Math.min(l.left, b.left); l.right = Math.max(l.right, b.right); };
    for (const b of rects) {
      const middle = (b.top + b.bottom) / 2;
      const line = lines.find(l => (middle > l.top && middle < l.bottom) || Math.min(l.bottom, b.bottom) - Math.max(l.top, b.top) > b.height / 2);
      if (line) add(line, b);
      else lines.push({top: b.top, bottom: b.bottom, left: b.left, right: b.right});
    }
    // boxes that still meet become one, so that no place is painted twice
    for (let merged = true; merged;) {
      merged = false;
      for (let i = 0; i < lines.length && !merged; i++)
        for (let k = i + 1; k < lines.length && !merged; k++) {
          const a = lines[i], b = lines[k];
          if (a.left - 6 < b.right && b.left - 6 < a.right && a.top - 3 < b.bottom && b.top - 3 < a.bottom) { add(a, b); lines.splice(k, 1); merged = true; }
        }
    }
    return lines;
  }
  function paint(name) {
    layer.querySelectorAll('.lm-mark-' + name).forEach(e => e.remove());
    const origin = layer.getBoundingClientRect();
    for (const k of marked[name] ?? []) {
      const r = range(k);
      if (!r) continue;
      for (const l of lineBoxes(r)) {
        const box = document.createElement('div');
        box.className = 'lm-mark lm-mark-' + name;
        box.style.cssText = `left:${l.left - origin.left - 3}px;top:${l.top - origin.top - 2}px;width:${l.right - l.left + 6}px;height:${l.bottom - l.top + 4}px`;
        layer.append(box);
      }
    }
  }
  function mark(name, keys) {
    marked[name] = keys;
    paint(name);
  }
  // the boxes follow the text when it is laid out again (width of the window, fonts, figures)
  if (typeof ResizeObserver === 'function') new ResizeObserver(() => Object.keys(marked).forEach(paint)).observe(article);

  // ---- the Lean proof of a declaration, and the declarations it uses ----

  const sourceLink = p => site.source ? `<a href="${esc(site.source + p.file + '#L' + p.line)}" rel="noopener">${esc(p.file.split('/').pop())}, line ${p.line}</a>` : `${esc(p.file)}, line ${p.line}`;
  const lines = code => code.split('\n').length;
  // A proof that only hands over to one lemma (`exact Bridge.claim7`) is not what a
  // reader came for: the lemma opens with it, and so on down to the argument itself.
  const handsOver = p => p.uses.length === 1 && lines(p.code) <= 8;
  function proofBody(name, depth = 0) {
    const p = proofs[name];
    const next = depth < 4 && handsOver(p) ? p.uses[0] : null;
    return `<p class="lm-small lm-where">${sourceLink(p)}</p><pre class="lm-code"><code>${esc(p.code)}</code></pre>
      ${p.uses.length ? `<p class="lm-small lm-uses">Uses ${p.uses.map(u => `<button type="button" class="lm-lemma" data-lemma="${esc(u)}"${u === next ? ' disabled' : ''}><code>${esc(u)}</code></button>`).join(' ')}</p>` : ''}
      ${next ? lemmaHTML(next, depth + 1) : ''}`;
  }
  const lemmaHTML = (name, depth = 0) =>
    `<details class="lm-proof-lemma" open><summary><code>${esc(name)}</code></summary>${proofBody(name, depth)}</details>`;
  // the values at which a refuted claim fails, if its refutation names them
  const failsAt = name => {
    const m = /-- false as it is read: at ([^\n]*)/.exec(proofs[short(name)]?.code ?? '');
    return m ? `<p class="lm-small">It fails at <code>${esc(m[1].trim())}</code>.</p>` : '';
  };
  // `Proofs.proofK : obligationK` is the entry of the certificate for claim K. Its name hides
  // the statement, and it mostly hands over to the lemma with the argument. A reader came for
  // the theorem and its proof: show the statement, then that lemma, and the entry last.
  function proofPanel(item, what, statement) {
    const name = short(item.justification);
    const api = item.justificationURL ? ` · <a href="${esc(item.justificationURL)}">API reference</a>` : '';
    if (!item.justification) return '<p class="lm-small">The certificate records no proof of this.</p>';
    const stated = statement ? `<p class="lm-small lm-step">Statement that is proved</p><pre class="lm-code"><code>${linkDefinitions(statement)}</code></pre>` : '';
    if (!proofs[name]) return `${stated}<p class="lm-small">${what}: <code>${esc(item.justification)}</code>${api}</p>`;
    const entry = proofs[name];
    const k = (/\d+$/.exec(name) ?? [''])[0];
    const explained = `<p class="lm-small">This is the entry of the certificate. <code>obligation${k}</code> is generated by Leanify from the text: it says that the statement above holds and that every expression in it is defined${item.premises?.length ? ', given the premises' : ''}. ${item.premises?.length ? '<code>intro_premises</code> assumes those premises. ' : ''}The <code>definedness</code> line proves that everything is defined${handsOver(entry) ? `, and the last line proves the statement by the lemma <code>${esc(entry.uses[0])}</code>` : ''}.</p>`;
    if (handsOver(entry))
      return `${stated}<p class="lm-small lm-step">Its Lean proof</p>${proofBody(entry.uses[0], 1)}
        <details class="lm-proof-lemma"><summary>How the certificate records it: <code>${esc(name)}</code></summary>${explained}
        <p class="lm-small lm-where">${sourceLink(entry)}${api}</p><pre class="lm-code"><code>${esc(entry.code)}</code></pre></details>`;
    return `${stated}<p class="lm-small lm-step">Its Lean proof</p>${explained}<p class="lm-small">${what}: <code>${esc(item.justification)}</code>${api}</p>${proofBody(name)}`;
  }

  // ---- one claim, one definition ----

  let tabs = 0;
  /** `[label, html]` panels behind a row of tabs; the first one is shown. */
  function tabbed(panels) {
    const id = ++tabs;
    return `<div class="lm-tabs" role="tablist">${panels.map(([label], i) =>
      `<button type="button" role="tab" class="lm-tab" id="lm-tab-${id}-${i}" aria-controls="lm-panel-${id}-${i}" aria-selected="${i === 0}"${i ? ' tabindex="-1"' : ''}>${label}</button>`).join('')}</div>
      ${panels.map(([, html], i) => `<div role="tabpanel" class="lm-tabpanel" id="lm-panel-${id}-${i}" aria-labelledby="lm-tab-${id}-${i}"${i ? ' hidden' : ''}>${html}</div>`).join('')}`;
  }
  const premise = p => `<li><button type="button" class="lm-jump" data-sentence="${p.sentence}"><span class="lm-dot lm-${p.status}" aria-hidden="true"></span>Claim ${p.claim} · sentence ${p.sentence + 1}</button></li>`;
  // The definitions of the article, by their Lean names: a name in a Lean statement opens its definition.
  const definitions = new Map();
  for (const [k, d] of Object.entries(data)) for (const def of d.definitions) definitions.set(def.name, {...def, sentence: k, line: d.line});
  /** Lean code as HTML, the article's definitions as buttons. A name that the code binds is a variable. */
  function linkDefinitions(code, own = null) {
    const bound = new Set();
    for (const m of code.matchAll(/(?:∀|∃!?|fun|λ|∫)\s*((?:\([^()]*\)\s*)+|[A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)/g))
    for (const group of m[1].startsWith('(') ? m[1].matchAll(/\(([^():]*)/g) : [[, m[1]]])
      for (const v of group[1].trim().split(/\s+/)) bound.add(v);
    let out = '', at = 0;
    for (const m of code.matchAll(/[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*/g)) {
      out += esc(code.slice(at, m.index));
      out += definitions.has(m[0]) && m[0] !== own && !bound.has(m[0]) ? `<button type="button" class="lm-def" data-def="${esc(m[0])}" title="Definition of ${esc(m[0])}">${esc(m[0])}</button>` : esc(m[0]);
      at = m.index + m[0].length;
    }
    return out + esc(code.slice(at));
  }
  const definitionCard = name => {
    const d = definitions.get(name);
    return `<div class="lm-def-card" data-def-card="${esc(name)}"><p class="lm-small"><strong>${d.symbol}</strong> is <code>${esc(name)}</code> in Lean ·
      <button type="button" class="lm-jump" data-sentence="${d.sentence}"><span class="lm-dot lm-definition" aria-hidden="true"></span>defined in sentence ${Number(d.sentence) + 1}, line ${d.line}</button>
      <button type="button" class="lm-def-close" aria-label="Close the definition of ${esc(name)}">×</button></p>
      <pre class="lm-code"><code>def ${esc(name)} :=\n${linkDefinitions(d.lean.split('\n').map(l => '  ' + l).join('\n'), name)}</code></pre></div>`;
  };
  const copyable = (code, own = null) => `<div class="lm-copyable"><button type="button" class="lm-copy">Copy</button><pre class="lm-code"><code>${linkDefinitions(code, own)}</code></pre></div>`;

  // The reading of a sentence is the statement that Leanify compiles from it, printed as a
  // formula. It is not Lean code (that is the tab under it), and it does not look like the
  // sentence: a reader has to be told what it is, and why it differs.
  const asRead = 'The reading is the statement that Leanify compiles from the sentence, by the fixed rules of its grammar, written as a formula. The <strong>Lean statement</strong> under it is generated from the same compiled statement, and is what Lean proves. A reading stands on its own: it repeats the hypotheses that earlier sentences set (“Let …”), names the variables by their order (x, y, z, …) and not by the article’s letters, writes a ≥ b as b ≤ a, and says of two sets that are equal that they have the same elements.';
  const asReadPlain = asRead.replace(/<\/?strong>/g, '');
  // (said once at the head of what the inspector shows, closed until a reader asks)
  const asReadNote = `<details class="lm-read-note"><summary>What “As Leanify reads it” means</summary><p class="lm-small">${asRead}</p></details>`;
  function claimHTML(c) {
    const refuted = c.status === 'refuted';
    const place = placeOf.get(c.index);
    const notes = [
      c.note ? `Not verified: ${esc(c.note)}.` : '',
      c.status === 'quoted' ? 'The article quotes this statement from the literature and does not prove it: it is an assumption of the certificate.'
        : (c.rests ?? []).length ? `Rests on ${plural(c.rests.length, 'statement')} quoted from the literature (claim${c.rests.length > 1 ? 's' : ''} ${c.rests.join(', ')}).` : '',
      c.hypotheses === 'open' ? 'Its hypotheses are not shown to hold together: it could be true for an empty reason.' : '',
      (c.after ?? []).length ? `Follows ${c.after.length === 1 ? 'a sentence' : c.after.length + ' sentences'} of its result or proof that Leanify does not read (line${new Set(c.after.map(a => a.line)).size > 1 ? 's' : ''} ${[...new Set(c.after.map(a => a.line))].join(', ')}): this reading has the hypotheses of the sentences that are read. It may lack one, or keep one that has ended.` : '',
    ].filter(Boolean);
    const how = c.premises.length
      ? `<p class="lm-small">Derived in Lean from ${plural(c.premises.length, 'premise')}${c.cites.length ? ' (the text cites ' + c.cites.map(esc).join(', ') + ')' : ''}, and from nothing else of the article:</p><ul class="lm-premises">${c.premises.map(premise).join('')}</ul>`
      : c.status === 'companion' ? '<p class="lm-small">Lean proves this statement exactly as Leanify reads it from the text. The proof below is a Lean proof of its own, from the paper’s Lean development: it does not retrace the printed proof sentence by sentence.</p>' : '';
    const step = c.step === 'standard' ? '<p class="lm-small">Leanify’s standard tactic closes this step.</p>'
      : c.step === 'argument' ? '<p class="lm-small">The standard tactic does not close this step: its proof is a longer Lean argument.</p>' : '';
    return `<section class="lm-claim"><h3>${place ? `Claim ${place.n} of ${place.of}` : `Claim ${c.index}`} <span class="lm-role">${place ? `no. ${c.index} in the certificate` : esc(c.role)}</span><span class="lm-pill lm-${c.status}"><span class="lm-dot lm-${c.status}" aria-hidden="true"></span>${esc(c.statusText)}</span></h3>
      ${notes.map(t => `<p class="lm-small lm-note">${t}</p>`).join('')}
      <p class="lm-small lm-step lm-as-read" title="${esc(asReadPlain)}">As Leanify reads it</p>
      <div class="lm-reading">${c.reading}</div>
      ${tabbed([
        ['Lean statement', copyable(c.lean)],
        [refuted ? 'Lean refutation' : 'Lean proof', how + step + (refuted ? failsAt(c.justification) : '') + proofPanel(c, refuted ? 'Refuted by' : 'Proved by', refuted ? '' : c.lean)],
        ['Conditions', `<p class="lm-small">${c.hypotheses === 'shown' ? 'Its hypotheses are shown to hold together. ' : ''}Every expression of the statement is defined (no division by zero, every argument in its domain) under this condition, which is proved with the claim:</p><pre class="lm-code"><code>${esc(c.meaningful)}</code></pre>`],
      ])}</section>`;
  }
  function definitionHTML(d) {
    return `<section class="lm-claim"><h3>Definition of <span class="lm-symbol">${d.symbol}</span><span class="lm-pill lm-definition"><span class="lm-dot lm-definition" aria-hidden="true"></span>Well defined</span></h3>
      ${tabbed([
        ['Lean value', copyable(d.lean, d.name)],
        ['Lean proof', '<p class="lm-small">That the definition makes sense:</p>' + proofPanel(d, 'Proved by')],
        ['Conditions', `<p class="lm-small">The definition makes sense under this condition:</p><pre class="lm-code"><code>${esc(d.wellDefined)}</code></pre>`],
      ])}</section>`;
  }
  const sentenceBody = d => `${d.message ? `<p class="lm-message">${esc(d.message)}</p>` : ''}
    ${d.status === 'prose' ? '<p class="lm-small">The fixed grammar does not read this sentence yet, so it makes no checked claim.</p>' : ''}
    ${d.status === 'binder' ? '<p class="lm-small">The variable stays bound in the following sentences of the result (or, in the running text, of the section). Leanify’s reading of each of them begins with it, under a name of its own.</p>' : ''}
    ${d.definitions.map(definitionHTML).join('')}${d.claims.map(claimHTML).join('')}`;

  // ---- the results of the article (theorems, lemmas, propositions, corollaries) ----

  const sentencesIn = el => el ? [...el.querySelectorAll('.lm-dot[data-sentence]')].map(b => b.dataset.sentence).filter(k => data[k]) : [];
  const results = [...document.querySelectorAll('#lm-article .article-result')].map(section => {
    const heading = section.querySelector('h3, h4');
    const next = section.nextElementSibling;
    const keys = sentencesIn(section);
    const claims = keys.flatMap(k => data[k].claims);
    return {section, heading, id: section.id, keys, claims,
      proof: next && next.classList.contains('article-proof') ? next : null,
      // (the heading goes into buttons: without its links)
      title: heading ? heading.innerHTML.replace(/<\/?a\b[^>]*>/g, '').replace(/\.\s*$/, '') : 'Result'};
  }).filter(r => r.heading && r.id && r.claims.length);
  const worst = claims => ['refuted', 'unverified', 'quoted', 'companion', 'text'].find(st => claims.some(c => c.status === st)) ?? 'prose';
  const verdict = claims => {
    const proved = claims.filter(c => c.status === 'text' || c.status === 'companion').length;
    return proved === claims.length ? `${plural(claims.length, 'claim')}, proved in Lean` : `${proved} of ${plural(claims.length, 'claim')} proved in Lean`;
  };
  for (const r of results) {
    const b = document.createElement('button');
    b.type = 'button';
    b.className = 'lm-result-open';
    b.dataset.result = r.id;
    b.innerHTML = `<span class="lm-dot lm-${worst(r.claims)}" aria-hidden="true"></span>Lean`;
    b.title = `Lean statement and proof: ${verdict(r.claims)}`;
    b.setAttribute('aria-label', `Lean statement and proof of ${r.heading.textContent.trim()}`);
    r.heading.append(' ', b);
  }
  // The claims of a result are numbered within it (`Claim 1 of 3`); the certificate numbers
  // them through the article, and its proofs and premises go by that number.
  const placeOf = new Map();
  for (const r of results) if (r.claims.length > 1) r.claims.forEach((c, i) => placeOf.set(c.index, {n: i + 1, of: r.claims.length}));

  // ---- the index of the results: at hand wherever the reader is in the article ----
  // Beside the article on a wide page, and a menu of the bar (which stays in view) on a
  // narrower one. It shows the result that is open and the one the reader has reached.

  const bar = document.querySelector('.lm-bar');
  let rail = null, railToggle = null;
  const openRail = open => {
    if (!rail) return;
    rail.classList.toggle('lm-open', open);
    railToggle.setAttribute('aria-expanded', String(open));
  };
  const railCurrent = id => rail?.querySelectorAll('.lm-result-link').forEach(b => b.dataset.result === id ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current'));
  if (results.length && bar) {
    // `Lemma 2.1 (Coupling representation)`: the number, and the name under it
    const entry = r => {
      const m = /^([^<(]*\d)\s*\(\s*(.*?)\s*\)$/s.exec(r.title.trim());
      return m ? `<span>${m[1]}<span class="lm-rail-name">${m[2]}</span></span>` : `<span>${r.title}</span>`;
    };
    // the results stand under the section of the article that states them
    const sections = [...article.querySelectorAll('h2[id]')];
    const groups = [];
    for (const r of results) {
      const section = sections.filter(h => h.compareDocumentPosition(r.section) & Node.DOCUMENT_POSITION_FOLLOWING).pop() ?? null;
      if (!groups.length || groups.at(-1).section !== section) groups.push({section, results: []});
      groups.at(-1).results.push(r);
    }
    rail = document.createElement('nav');
    rail.className = 'lm-rail';
    rail.id = 'lm-rail';
    rail.setAttribute('aria-label', 'Results stated in Lean');
    rail.innerHTML = `<p class="lm-kicker">Results stated in Lean <span class="lm-count">${results.length}</span></p>
      ${groups.map(g => `${g.section ? `<a class="lm-rail-section" href="#${esc(g.section.id)}">${g.section.innerHTML.replace(/<\/?a\b[^>]*>/g, '')}</a>` : ''}
      <ul>${g.results.map(r => `<li><button type="button" class="lm-result-link" data-result="${esc(r.id)}" title="${esc(verdict(r.claims))}"><span class="lm-dot lm-${worst(r.claims)}" aria-hidden="true"></span>${entry(r)}</button></li>`).join('')}</ul>`).join('')}`;
    const layout = document.querySelector('.lm-layout');
    layout.classList.add('lm-has-rail');
    layout.prepend(rail);
    railToggle = document.createElement('button');
    railToggle.type = 'button';
    railToggle.className = 'lm-rail-toggle';
    railToggle.setAttribute('aria-controls', 'lm-rail');
    railToggle.setAttribute('aria-expanded', 'false');
    railToggle.innerHTML = `Results <span class="lm-count">${results.length}</span>`;
    const brand = bar.querySelector('.lm-brand');
    if (brand) brand.after(railToggle); else bar.prepend(railToggle);

    // (the title of the article is cut short where the bar is full: its whole text on hover)
    const barTitle = bar.querySelector('.lm-title');
    if (barTitle) barTitle.title = barTitle.textContent;
    // the bar can take two lines: what sticks under it follows its height
    const barHeight = () => document.documentElement.style.setProperty('--lm-bar-h', bar.offsetHeight + 'px');
    barHeight();
    if (typeof ResizeObserver === 'function') new ResizeObserver(barHeight).observe(bar);

    // The result the reader has reached: the last one whose heading is in the upper part of the
    // window or above it. (A chosen result is brought just below the middle: it counts as reached.)
    let waiting = false;
    const reached = () => {
      waiting = false;
      let at = null;
      for (const r of results) { if (r.heading.getBoundingClientRect().top > innerHeight / 2 + 100) break; at = r; }
      for (const b of rail.querySelectorAll('.lm-result-link')) {
        const here = b.dataset.result === at?.id;
        if (here && !b.classList.contains('lm-here') && rail.scrollHeight > rail.clientHeight) {
          // (kept in view in the index, without moving the page)
          const top = b.offsetTop, slack = rail.clientHeight / 3;
          if (top < rail.scrollTop + slack || top + b.offsetHeight > rail.scrollTop + rail.clientHeight - slack) rail.scrollTop = top - rail.clientHeight / 2;
        }
        b.classList.toggle('lm-here', here);
      }
    };
    const later = () => { if (!waiting) { waiting = true; requestAnimationFrame(reached); } };
    window.addEventListener('scroll', later, {passive: true});
    window.addEventListener('resize', later);
    reached();
  }

  // ---- a sentence as the article prints it, beside what Lean reads from it ----

  /** Where a sentence stands: its result, the proof of a result, or the running text. */
  function context(k) {
    const r = results.find(x => x.keys.includes(String(k)));
    if (r) return r.title;
    const p = results.find(x => x.proof && sentencesIn(x.proof).includes(String(k)));
    return p ? `Proof of ${p.title}` : data[k].environment === 'text' ? 'Running text' : esc(data[k].environment);
  }
  /** The printed sentence, copied from the article. A click on it shows it in the article. */
  function quote(k) {
    const r = range(k);
    if (!r) return '';
    const box = document.createElement('div');
    box.append(r.cloneContents());
    box.querySelectorAll('button, .lm-end, .lm-marks').forEach(e => e.remove());
    box.querySelectorAll('[id]').forEach(e => e.removeAttribute('id'));
    box.querySelectorAll('a').forEach(a => a.replaceWith(...a.childNodes));
    return `<div class="lm-quote lm-${data[k].status}" role="button" tabindex="0" data-goto="${k}" title="Show this sentence in the article">
      <p class="lm-kicker"><span class="lm-dot lm-${data[k].status}" aria-hidden="true"></span>${context(k)} · sentence ${Number(k) + 1}, line ${data[k].line} <span class="lm-quote-go">show in the article ↗</span></p>
      <div class="lm-quote-text">${box.innerHTML}</div></div>`;
  }

  // ---- the inspector ----

  function show(html, hash) {
    document.querySelectorAll('.lm-dot[aria-pressed], .lm-result-open[aria-pressed]').forEach(b => b.removeAttribute('aria-pressed'));
    railCurrent(null);
    panel.innerHTML = html;
    panel.scrollTop = 0;
    panel.classList.add('lm-open');
    history.replaceState(null, '', hash);
  }
  const bring = el => {
    const go = () => el.scrollIntoView({block: matchMedia('(max-width: 900px)').matches ? 'start' : 'center', behavior: 'instant'});
    go(); setTimeout(go, 500);
  };
  const close = '<button type="button" class="lm-close" aria-label="Close">×</button>';

  function select(k, scroll = false) {
    const d = data[k];
    if (!d) return;
    const dot = document.querySelector(`.lm-dot[data-sentence="${k}"]`);
    const r = results.find(x => x.keys.includes(String(k)));
    show(`<header class="lm-inspector-head"><p class="lm-kicker">Sentence ${Number(k) + 1} · line ${d.line} · ${esc(d.environment)}</p>
      <p class="lm-status lm-${d.status}">${esc(d.label)}</p>${close}</header>
      ${r && r.keys.length > 1 ? `<p class="lm-small"><button type="button" class="lm-jump" data-result="${esc(r.id)}">All of ${r.title} in Lean</button></p>` : ''}
      ${quote(k)}${d.claims.length ? asReadNote : ''}${sentenceBody(d)}`, '#sentence-' + (Number(k) + 1));
    if (dot) { dot.setAttribute('aria-pressed', 'true'); if (scroll) bring(dot); }
    railCurrent((r ?? results.find(x => x.proof && sentencesIn(x.proof).includes(String(k))))?.id);
    mark('lm-active', [k]);
  }

  function selectResult(id, scroll = false) {
    const r = results.find(x => x.id === id);
    if (!r) return;
    const steps = sentencesIn(r.proof);
    const read = steps.filter(k => data[k].claims.length || data[k].definitions.length);
    const printed = !r.proof ? ''
      : `<section class="lm-claim"><h3>Printed proof</h3><p class="lm-small">${read.length
        ? `Leanify reads ${read.length} of its ${plural(steps.length, 'sentence')} and checks each as a step:`
        : 'The statements above are proved in Lean as they are read. The printed proof itself is not checked: Leanify reads none of its sentences, and the Lean proofs do not retrace it.'}</p>
        ${read.length ? `<ul class="lm-premises">${read.map(k => `<li><button type="button" class="lm-jump" data-sentence="${k}"><span class="lm-dot lm-${data[k].status}" aria-hidden="true"></span>Sentence ${Number(k) + 1}</button></li>`).join('')}</ul>` : ''}</section>`;
    show(`<header class="lm-inspector-head"><p class="lm-kicker">Result in Lean</p>
      <p class="lm-result-title">${r.title}</p><p class="lm-small">${verdict(r.claims)}. Each claim below is one statement that Leanify reads from the text, with its Lean proof.</p>
      ${asReadNote}${close}</header>
      ${r.keys.filter(k => data[k].claims.length || data[k].definitions.length || data[k].status === 'binder').map(k =>
        `<div class="lm-sentence-head">${quote(k)}</div>${sentenceBody(data[k])}`).join('')}
      ${printed}`, '#' + id);
    r.heading.querySelector('.lm-result-open')?.setAttribute('aria-pressed', 'true');
    railCurrent(id);
    if (scroll) bring(r.heading);
    mark('lm-active', r.keys);
  }

  document.addEventListener('click', e => {
    // the menu of the results opens from the bar, and closes on a choice or a click beside it
    if (e.target.closest('.lm-rail-toggle')) { openRail(!rail.classList.contains('lm-open')); return; }
    if (rail?.classList.contains('lm-open') && (!e.target.closest('.lm-rail') || e.target.closest('[data-result], a'))) openRail(false);
    // the printed sentence in the inspector shows its place in the article; the inspector stays
    const go = e.target.closest('[data-goto]');
    if (go) {
      const dot = document.querySelector(`.lm-dot[data-sentence="${go.dataset.goto}"]`);
      if (dot) { bring(dot); mark('lm-hover', [go.dataset.goto]); }
      return;
    }
    const result = e.target.closest('[data-result]');
    if (result) { selectResult(result.dataset.result, !result.classList.contains('lm-result-open')); return; }
    const b = e.target.closest('.lm-dot[data-sentence], .lm-jump[data-sentence]');
    if (b) { select(b.dataset.sentence, b.classList.contains('lm-jump')); return; }
    const tab = e.target.closest('.lm-tab');
    if (tab) {
      for (const t of tab.parentElement.children) {
        t.setAttribute('aria-selected', String(t === tab));
        t.tabIndex = t === tab ? 0 : -1;
        document.getElementById(t.getAttribute('aria-controls')).hidden = t !== tab;
      }
      return;
    }
    // a definition named in a Lean statement opens under that statement, and closes again
    const def = e.target.closest('.lm-def');
    if (def) {
      const block = def.closest('.lm-copyable') ?? def.closest('pre');
      const open = [...block.parentElement.children].find(x => x.dataset?.defCard === def.dataset.def && x.compareDocumentPosition(block) & Node.DOCUMENT_POSITION_PRECEDING);
      if (open) open.remove();
      else {
        let last = block;
        while (last.nextElementSibling?.dataset?.defCard) last = last.nextElementSibling;
        last.insertAdjacentHTML('afterend', definitionCard(def.dataset.def));
      }
      return;
    }
    const defClose = e.target.closest('.lm-def-close');
    if (defClose) { defClose.closest('.lm-def-card').remove(); return; }
    const copy = e.target.closest('.lm-copy');
    if (copy) {
      navigator.clipboard?.writeText(copy.nextElementSibling.textContent).then(() => {
        copy.textContent = 'Copied';
        setTimeout(() => { copy.textContent = 'Copy'; }, 1500);
      });
      return;
    }
    // a lemma that a proof uses opens under it, with the lemmas it uses in turn
    const lemma = e.target.closest('.lm-lemma');
    if (lemma && proofs[lemma.dataset.lemma]) {
      lemma.closest('p').insertAdjacentHTML('afterend', lemmaHTML(lemma.dataset.lemma, 4));
      lemma.disabled = true;
      return;
    }
    if (e.target.closest('.lm-close')) {
      panel.classList.remove('lm-open'); mark('lm-active', []);
      document.querySelectorAll('.lm-dot[aria-pressed], .lm-result-open[aria-pressed]').forEach(x => x.removeAttribute('aria-pressed'));
      railCurrent(null);
      panel.innerHTML = empty;
      history.replaceState(null, '', location.pathname + location.search);
    }
  });
  // the arrow keys move between the tabs of a claim
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && rail?.classList.contains('lm-open')) { openRail(false); railToggle.focus(); return; }
    if ((e.key === 'Enter' || e.key === ' ') && e.target.matches?.('[data-goto]')) { e.preventDefault(); e.target.click(); return; }
    const tab = e.target.closest?.('.lm-tab');
    if (!tab || (e.key !== 'ArrowRight' && e.key !== 'ArrowLeft')) return;
    const all = [...tab.parentElement.children];
    const to = all[(all.indexOf(tab) + (e.key === 'ArrowRight' ? 1 : all.length - 1)) % all.length];
    to.click(); to.focus();
  });
  document.addEventListener('mouseover', e => {
    const b = e.target.closest('.lm-dot[data-sentence]');
    mark('lm-hover', b ? [b.dataset.sentence] : []);
  });

  // ---- the filter of the markers ----

  const boxes = [...document.querySelectorAll('[data-filter]')];
  const all = document.querySelector('[data-filter-all]');
  const apply = box => document.body.classList.toggle('lm-hide-' + box.dataset.filter, !box.checked);
  // "All" is checked when every status is shown, and mixed when only some are
  const sync = () => {
    if (!all) return;
    const shown = boxes.filter(box => box.checked).length;
    all.checked = shown === boxes.length;
    all.indeterminate = shown > 0 && shown < boxes.length;
  };
  boxes.forEach(box => box.addEventListener('change', () => { apply(box); sync(); }));
  if (all) all.addEventListener('change', () => {
    boxes.forEach(box => { box.checked = all.checked; apply(box); });
    sync();
  });
  // the browser may restore the boxes of a page revisited with Back
  boxes.forEach(apply);
  sync();

  // a link to a sentence (`#sentence-12`) or to a result (`#article-thm-main`) opens it
  function follow() {
    const m = location.hash.match(/^#sentence-(\d+)$/);
    const linked = results.find(r => '#' + r.id === location.hash);
    if (m) select(String(Number(m[1]) - 1), true);
    else if (linked) selectResult(linked.id, true);
  }
  window.addEventListener('hashchange', follow);
  // on arrival, after images and fonts have settled, so that the place stays in view
  if (document.readyState === 'complete') follow();
  else window.addEventListener('load', follow);
})();
