# Kendall and Spearman bounds for Chatterjee's rank correlation under positive dependence

Marcus Rockel (2026). Preprint.

**Verification: complete for the results of the article.** Every theorem, lemma,
proposition and example statement is read from the LaTeX source and proved in Lean,
with the standard axioms only.

* [**Report**](Source/article.leanify.md): for every result, which sentences are read
  and how their claims are verified. All 43 claims are proved, all 26 definitions are
  well defined, and all 10 sets of hypotheses are satisfiable.
* [**Coverage map**](COVERAGE.md): each result with its Lean declarations; axiom
  reports in [Axioms.lean](Axioms.lean), notions in [Definitions.lean](Definitions.lean),
  entry point [Main.lean](Main.lean).
* [**Source folder**](Source/README.md): the checked source, the edits to its wording,
  what is not read, and how to reproduce the check.

## Main results

* **Theorem 1.1.** For every stochastically increasing copula, `ξ(C) ≤ τ(C)`; for every
  stochastically decreasing copula, `ξ(C) ≤ -τ(C)`. Both bounds are sharp: for every
  `x ∈ [0,1]` some SI copula has `ξ = τ = x`, and some SD copula has `ξ = -τ = x`.
* **Theorem 1.2.** If `C` is LTD and RTI, then `ξ(C) ≤ ρ(C)`, with equality exactly for
  `Π` and `M`. If `C` is LTI and RTD, then `ξ(C) ≤ -ρ(C)`, with equality exactly for
  `Π` and `W`.
* The examples show that each hypothesis is needed and that the bounds fail for the
  transpose.

## The formalization

| Module | Content |
| --- | --- |
| `Defs.lean` | Left-tail increasing (LTI) and right-tail decreasing (RTD) copulas. |
| `XiTauPairwise.lean`, `XiTauEta.lean`, `XiTauKernel.lean`, `XiTau.lean` | Theorem 1.1, proved directly from the pairwise order-violation bound. |
| `Sharpness.lean` | Sharpness of Theorem 1.1, from geometric ordinal sums and their reflections. |
| `XiRho.lean` | Theorem 1.2 and its equality cases. |
| `Pairwise.lean` | Theorem 3.1 and Lemma 3.2. |
| `OrdinalSum.lean` | Ordinal sums of product copulas (Proposition 4.3). |
| `SectionLemmas.lean` | The one-dimensional estimates of Section 5. |
| `CheckerboardsBasic.lean`, `Checkerboards.lean` | The checkerboard copulas of the examples and their exact `ρ`, `τ`, `ξ`. |
