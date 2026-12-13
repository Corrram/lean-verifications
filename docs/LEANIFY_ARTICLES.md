# Leanify-certified articles

The site's `/leanify/` section shows the articles of this repository whose LaTeX
source is compiled to Lean by [Leanify](https://github.com/Corrram/leanify). Each
has a folder `Papers/<PaperId>/Source` with the checked `article.tex`, the Lean
files, and the report `article.leanify.md`.

## What a certificate says

- Leanify reads the article's sentences and states its definitions and claims in
  Lean as they are printed. No statement is written by hand.
- The Lean kernel checks a proof of every claim that is read, and that every
  definition is well defined, from the three standard axioms of Lean. The report
  names anything else: results quoted from the literature and notions taken as given.
- The proofs come from the formalization under `Papers/<PaperId>/`. They need not
  follow the printed proofs.
- A sentence that Leanify does not read is not certified. The report counts the
  sentences read and lists the unread ones for every result and proof.
- The meaning of a sentence rests on Leanify's grammar and on the vocabulary the
  article is read with (`Leanify.UnitSquare` for the current articles). These are
  fixed parts of Leanify at the revision pinned in `lakefile.toml`.

`Compiled.lean` pins the contents of `article.tex` by a hash. After any edit of
the article, refresh the pin with the `leanify prepare` command given at the top of
`Compiled.lean` and run `lake build Papers.<PaperId>.Source.Certified`, so that the
certificate and its reports are those of the text that is published.

## On the site

`website/build.mjs` lists every paper that has `Source/article.leanify.json` on the
index `/leanify/`, with the counts of its report, and builds its reader at
`/leanify/<id>/`. `<id>` is the `id` of the folder's `reader.json`, and without one
the identifier of the paper's companion. Earlier addresses redirect: the
companion's identifier under `/leanify/`, and `/lean-mirror/<id>/compiled/`.

The pages are Leanify's own: its reader (`reader/pages.mjs` of the Leanify repository)
writes the article, its Lean version and the guide, with their client side and
styles. `website/compiled-reader.mjs` only gives them the addresses of this site (the
index `/leanify/`, the API reference, the companion of the original article, the
commit that is published). A change to how these pages look or work belongs in
Leanify.

The reader need not be the one of the Leanify revision that `lakefile.toml` pins for
the certificates: it only reads their reports. `website/leanify-reader.json` names the
revision of the reader, and `npm run reader` (which runs before `npm test` and
`npm run build`) fetches it into `website/.leanify-reader/`. Without that file the
reader is the one of the pinned package. `LEANIFY_READER` names a folder `reader/` of
a working copy of Leanify to use in their place.

The reader shows, for every result, how Lean states it and how Lean proves it:

- The bar has the name of the section, which leads back to `/leanify/`, and one link,
  **Source files and verification**. The files of the article (the compiled source,
  the Lean version, the Lean files, the reports, the original article with its
  companion) are listed on that page.
- The article begins the reading column. Beside it an overview says the verdict in one
  sentence ("All 71 claims that Leanify reads in this article are proved in Lean"),
  then lists the statuses of the sentences with their numbers. The arrows of a status
  lead to its sentence before and after, so the few sentences proved step by step as
  in the article are found at once. How to read the page is in a box that opens.
- A sentence that is false as stated, not compiled or not verified is at hand
  everywhere: the bar has a button for each such status, which goes to its next
  sentence, and the overview lists these sentences first.
- Each theorem, lemma, proposition and corollary has a **Lean** button beside its
  heading. The button opens every claim that Leanify reads from the result.
  `/leanify/<id>/#article-<label>` links to it.
- The index of these results stays at hand through the article: a column left of
  the text on a wide page, the **Results** menu of the bar on a narrower one. It
  marks the result that is open and the one the reader has reached.
- A marker at the start of a sentence opens the claims of that sentence
  (`#sentence-<n>`).
- A selected sentence or result takes the place of the overview. A claim is read from
  top to bottom: its reading, its **Lean statement**, its **Lean proof**; the
  conditions under which the statement is defined are folded under the proof. The
  proof starts at the declaration that the certificate names (`Proofs.proofK`) and
  follows it through the article's Lean files into the development under
  `Papers/<PaperId>/`, each step with a link to its line on GitHub at the published
  commit. The button at the head fills the page with the claim (Esc: back).

- In a Lean statement, the name of a definition of the article (`Phi`, `rho`) is a
  button: it opens that definition under the statement.
- Above the claims of a sentence, the reader shows the sentence as the article
  prints it. A click on it shows its place in the article.
- The formula headed **As Leanify reads it** is the statement that Leanify compiles
  from the sentence, printed as a formula (the report's `reading`). It is not Lean
  code: the **Lean statement** under it is generated from the same compiled statement
  and is what Lean proves. A long one is set in lines (binders, each hypothesis, each
  statement of a conjunction). It need not look like the printed sentence: a reading
  repeats the hypotheses that earlier sentences set, names its variables by their
  order (`x`, `y`, `z`: the report does not keep the article's letters), writes
  `a ≥ b` as `b ≤ a`, and says of two equal sets that they have the same elements.
  The reader says so, and shows the sentences of a result that bind a variable (`Let …`)
  before the claims that depend on them. The claims of a result are numbered
  within it (`Claim 1 of 3`), beside their number in the certificate.

`/leanify/<id>/verify/` is the page **Source files and verification**. It offers one
archive, `/leanify/<id>/<PaperId>.zip`: the article, its Lean files, every file of this
repository that they import, and the lakefile, manifest and toolchain, so that it is a
Lake project of its own and nothing else of the repository is needed. The page then has
three steps: build it (`lake exe cache get`, `lake build Papers.<PaperId>.Source.Certified`),
check that every proof compiles (the line that the build prints), and check that the
statements are Leanify's reading of the text (the build translates the article again;
the SHA-256 of the report it writes is that of the report the pages are made from).
Its commands and numbers are filled in from the article's report.

`/leanify/<id>/lean/` is the **Lean version** of the article: one Lean text with every
definition and every claim that Leanify reads, as Lean states it, in the order of the
article, with the place of each proof. The page shows it as the file it is, with line
numbers; `/leanify/<id>/lean/article.lean` is the same file to download. A statement
links to its sentence in the article and to the line of its proof. It is made from
the report, and it is a listing to read: the statements are those that Lean prints,
and the files that Lean checks are the ones of `Papers/<PaperId>/Source`.

The proofs are collected into `/leanify/<id>/proofs.js` from the Lean files beside
`article.tex` and those of the paper one folder up. The reader's stylesheets and its
script are copied to `/assets/leanify/`, and every page links them with the digest of
their contents, so that a browser never shows a new page with old files.

The companions of the original arXiv versions are a different thing: their links
from a passage to a Lean theorem are written by hand. They are the `/companions/`
section, described in [COMPANIONS.md](COMPANIONS.md).

## Adding an article

Create `Papers/<PaperId>/Source` as described in Leanify's documentation, build
`Papers.<PaperId>.Source.Certified`, and commit the generated reports. With
`article.bbl`, `images/` and an optional `reader.json` (address `id`, title, source address and
date, the article's own marking macros) beside `article.tex`, the folder is complete
in itself and the page shows exactly the text that was certified.
