# Handbook and generated Lean documentation

Public site: <https://corrram.github.io/lean-verifications/>.

The website combines four mathematical handbook chapters, metadata-driven
article supplements, and the actual doc-gen4 output under `/api/`. The shared
search reads the generated doc-gen4 declaration index; the original doc-gen4
search remains available too. Handbook equations are rendered at build time
with KaTeX and use locally served styles and fonts.

## Edit the content

- Write handbook chapters in `website/content/*.md`. Use `$...$` and `$$...$$`
  for mathematics. A link beginning `site:` is relative to the deployed site
  root, for example `[Copulas](site:handbook/copulas/)`.
- Edit `Papers/<PaperId>/paper.toml`, `COVERAGE.md`, and `references.bib` to update
  a paper page. Pages are generated from these files; do not edit output HTML.
- New folders created by `scripts/new_paper.py` enter the site automatically
  once their metadata is filled in. `scripts/prepare_docs.py` imports every
  Lean file under `Papers/` and `Verification/`, including modules not imported
  by `Main.lean`.
- Article companions live under `/companions/` (the earlier `/lean-mirror/`
  addresses redirect), and Leanify-certified articles under `/leanify/`
  ([guide](LEANIFY_ARTICLES.md)). For the companions, run
  `python scripts/companion_export.py` after changing their checked source; this
  compiles the certificate and generates both the LaTeX and website JSON.
  Website formulas come from that JSON. Publication recompiles the proofs,
  checks the axiom audit and rejection tests, and rejects stale output.
  The website checker also requires the companion's correspondence declarations
  to appear in the generated Lean API.
- A handbook explanation or a generated module page is not a verified article
  result. Update verification status only under the coverage rules in
  [ADDING_A_PAPER.md](ADDING_A_PAPER.md).

## Full build

### Blest article reader

The Blest page uses `website/blest-reader.mjs`. Its reading column retains the
existing full-article rendering; `blest-reader.css` supplies paper typography and
`blest-reader.js` opens the companion beside the selected passage. Symbols lead
to definitions, and Corollary 3.2 includes its exported statement, proof, and
recorded precision changes. Lean types and the exact original source have a
separate tab. Without JavaScript, the inline verification details still work.

This presentation uses the existing checked mathematical documents. It does not
claim that the article has been migrated to the new source-compilation engine.

For a focused local rebuild, without rebuilding other articles or native API
documentation, run `node website/build-blest.mjs`. `SITE_BASE=/` prepares it for
a server rooted at `dist`; the default base is `/lean-verifications/`. The page
is at `companions/blest-spearman/`. This command checks pinned article inputs
and renders saved proof exports; it does not rerun Lean. The full publication
workflow below still performs proof and freshness checks.

### Exact regions explorer

The page `/exact-regions/` is built from `website/exact-regions/`. It needs no
library in the browser, and all formulas are rendered at build time.

- `data.json` holds the coefficients, theorems, known regions, and references.
  It is written from the LaTeX source of the article by its script
  `make_page_data.py`; do not edit it by hand.
- `page.mjs` renders the frame of the explorer and the list of all formulas, which
  also works without JavaScript. Its constant `ARTICLE` is the address of the
  article; the page links to the article once it is set.
- `regions.js` describes the boundaries of the regions and says which copula lies at a
  boundary point, `families.js` contains the copulas, and `engine.js` computes their
  coefficients, densities, and random points on a grid. This runs in `worker.js`,
  away from the thread of the page.
- `app.js` and `style.css` are the explorer itself. An address such as
  `/exact-regions/#kappa-rho/1/0.5` opens a pair, a part of its boundary, and a
  position there.

`website/test-exact-regions.mjs` compares the boundaries with the pairs of
`data.json` and checks numerically that the copulas have uniform margins, lie on
the boundary, and respect all other regions. The numbers and pictures of the page
are not part of the Lean proofs.

### Requirements and commands

Use Linux (as in CI), Python 3.11+, Node.js 22+, elan, and a system C compiler
(`cc`, typically installed with `build-essential` on Ubuntu). The doc-gen4
dependencies build C bindings for SQLite and Unicode. The project's Lean-only
build works on Windows; a native documentation build additionally needs a
compatible C toolchain. WSL is an alternative for Windows users.

From the repository root:

```sh
lake exe cache get
lake build
python scripts/prepare_docs.py
cd docbuild
lake build Handbook:docs
cd ../website
npm ci
npm run build
npm run check
```

The site is emitted to `dist/`. Both Lake projects and the npm build have
committed dependency manifests. No dependency update is needed for reproduction.
The doc-gen4 Lake project shares `.lake/packages` with the proof project, while
its own build artifacts remain under `docbuild/.lake`.

CI caches compiled tools and reference data under the dependency pins. The
preparation script refreshes HTML and this project's declarations and source
links. Retiring a project module also clears the reference database, so removed
modules do not survive in cached navigation, search, or tactic indexes.

The finished API reference is cached under a fingerprint of everything the Lean
build reads: the Lean sources, `Papers/*/Source`, `examples/`, `scripts/`, the
pins, and the workflow itself. A push that changes none of these, such as an
edit of the handbook or of `website/`, reuses that reference: it runs the checks
that need no Lean, builds the site, and deploys within a few minutes. Its API
pages then link to the sources at the commit they were built from. To rebuild
regardless, start the workflow by hand with `full` set.

Only `main` saves caches, one per fingerprint; branches read them. GitHub drops a
cache that no run has read for seven days, so the workflow also runs twice a week.
Without its cache the reference takes hours. A build that fails or is cut off
keeps its progress, and the next run resumes from it.

The workflow builds the reference with `DOCGEN_SRC=file`, so that doc-gen4 takes
source locations from the file system and starts no git process inside Lake: on
the runner those calls fail once a package has no cached documentation.
`website/source-links.mjs` then turns the locations into the GitHub permalinks
doc-gen4 would have written, at the pinned revision of each dependency and at the
published commit for this repository. A local `lake build Handbook:docs` keeps
doc-gen4's default and needs none of this.

The default URL prefix is `/lean-verifications/`. For an HTTP preview at `/`,
set `SITE_BASE=/` for both build and check, then serve `dist`:

```sh
SITE_BASE=/ npm run build
SITE_BASE=/ npm run check
python -m http.server 8000 --directory ../dist
```

In PowerShell, set the environment variable with `$env:SITE_BASE = '/'`.
Use HTTP rather than opening HTML files directly: browser search needs fetch.
For a quick handbook-only preview, append `-- --handbook-only` to both npm
commands. This intentionally permits absent API files and is never used in
the publication workflow.

## Publication and provenance

`.github/workflows/website.yml` builds proofs, doc-gen4, and the handbook on
pushes to `main`, pull requests, its schedule, and manual dispatch. It runs
every check of `.github/workflows/lean.yml`, which therefore covers the other
branches only. Only branch builds can
deploy. GitHub Pages must use **GitHub Actions** as its source.

The deploy job receives only the Pages and OIDC permissions it needs; pull
requests build without publishing. A failed build or a missing generated
declaration prevents deployment. The checks also reject broken internal
handbook links and missing paper API modules.

The footer and `build-info.json` record the exact source commit. Paper pages
link to immutable source folders and include reproduction commands for that
commit. `docbuild/Handbook.lean` is a generated import index, not an article
proof module.

To update Lean, update the proof and documentation toolchains together and
select the matching doc-gen4 release. Review both Lake manifests. Do not use
doc-gen4's moving `main` branch for a pinned research supplement.
