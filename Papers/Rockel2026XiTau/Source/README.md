# Kendall and Spearman bounds for Chatterjee's xi, compiled from the LaTeX source

`article.tex` is the preprint *Kendall and Spearman bounds for Chatterjee's rank
correlation under positive dependence* (Marcus Rockel), with the wording edits listed
below. [Leanify](https://github.com/Corrram/leanify) compiles this file in Lean. No
formal statement is written by hand. This is the third article compiled this way, after
`Papers/Rockel2026ExactBlest/Source` and `Papers/AnsariRockelSteinmassl2026RhoGamma/Source`.

Every result is verified: both main theorems with their sharpness (every value
`x ∈ [0,1]` is attained with equality) and equality cases, the
pairwise order-violation theorem, the monotone-eta lemma, the kernel-regular
proposition, the ordinal-sum proposition, the two one-dimensional lemmas of Section 5,
and every value and property of the four checkerboard copulas in the examples.

| File | Role |
| --- | --- |
| `Compiled.lean` | `#leanify_article`: the kernel compiles `article.tex`. |
| `Article.lean` | `#leanify_semantics`: the notions of the article (`𝒞`, `Π`, `M`, `W`, `h_C`, SI, SD, LTD, RTI, LTI, RTD, `ρ`, `τ`, `ξ`, kernel regularity, the checkerboards `C_I`–`C_IV`) and the claims `claimK` with their definedness conditions. |
| `Bridge.lean` | The article's notions are those of the copula library: `ξ`, `τ`, `ρ` are `chatterjeeXi`, `kendallTau`, `spearmanRho`; SI, SD, LTD, RTI are `IsSI`, `IsSD`, `IsLTD`, `IsRTI`; LTI and RTD are `../Defs.lean`. Proves every definition well defined. |
| `Assembly.lean` | Each claim `claimK` from the proof modules of the parent folder. |
| `Satisfiable.lean` | The hypotheses of each result are satisfiable. |
| `Proofs.lean` | Proofs of every compiled claim and every definition's well-definedness. |
| `Certified.lean` | `#leanify_certify`: the certificate, `verifiedK`, and the reports. |

The proofs are in the parent folder:

| Module | Results |
| --- | --- |
| `XiTau.lean`, `XiTauEta.lean`, `XiTauPairwise.lean`, `XiTauKernel.lean` | Theorem 1.1 (`xi_le_tau_of_isSI`, `xi_le_neg_tau_of_isSD`) |
| `Sharpness.lean` | Sharpness in Theorem 1.1: SI copulas with `ξ = τ = x` and SD copulas with `ξ = -τ = x` for every `x ∈ [0,1]` |
| `XiRho.lean` | Theorem 1.2 with its equality cases |
| `Pairwise.lean` | Theorem 3.1 and Lemma 3.2 |
| `OrdinalSum.lean` | Propositions 4.2 and 4.3 and its proof steps |
| `SectionLemmas.lean` | Lemmas 5.1 and 5.2 |
| `CheckerboardsBasic.lean`, `Checkerboards.lean` | Examples 4.4, 4.5, 5.3, 5.4 and 5.5 |

## Coverage

The certificate (`Certified.lean`) and `article.leanify.json` give the following coverage.

| Sentences | compiled | not compiled | prose | total |
| --- | ---: | ---: | ---: | ---: |
| text | 4 | 3 | 148 | 155 |
| results | 73 | 1 | 57 | 131 |
| proofs | 8 | 19 | 195 | 222 |
| all | 85 | 23 | 400 | 508 |

* **Definitions.** 26 definitions, each with a proof that it is well defined.
* **Claims.** 43 claims (40 in statements of results, 3 proof steps, none in the
  running text). All 43 are verified by proofs from the companion development. None is
  refuted.
* **Hypotheses.** All 10 hypothesis sets of the results are shown to be satisfiable.
* **Taken as given.** The word "Markov kernel" (Definition 4.1) is not defined in the
  article. No result is quoted from the literature.
* **Printed proofs.** No printed proof is read in full, so each claim is proved by the
  companion development rather than by the argument printed in the article. In
  particular, Theorem 1.1 is proved directly from the pairwise bound, without the
  Gaussian smoothing of the printed proof.
* **Not compiled.** 23 sentences use a construction the grammar does not read yet. They
  assert nothing checked. They are at line 244 (text: `t`), 342–343 (text: the conditional
  laws and a product measure), 1870 (example: `I`), and in proofs at lines 597, 890, 926,
  946, 1062, 1083, 1085, 1086, 1371, 1421, 1436, 1455, 1460, 1467, 1550, 1583, 1593, 1597
  and 1738 (`ℙ`, the standard normal distribution function, `A_±`, `E_±`, and the
  integrals `h_v` of a copula, which the vocabulary reads as its conditional
  distribution function).
* **Axioms.** `propext`, `Classical.choice`, `Quot.sound`.

## Edits relative to the preprint

`article-edits.diff` is the exact diff. Each edit makes the text say precisely what it
means, and none changes the mathematics. The edits keep the wording of the preprint where
Leanify reads it, and otherwise add the form that is read after the natural one
("…, that is, …"):

* Theorems 1.1 and 1.2 quantify over the copula in each sentence ("Every stochastically
  increasing bivariate copula C satisfies …").
* Sharpness in Theorem 1.1 is stated with what it means: "This bound is sharp, that is,
  for every `x ∈ [0,1]` there is a stochastically increasing bivariate copula `C` with
  `ξ(C)=τ(C)=x`", and likewise with an SD copula and `ξ(C)=-τ(C)=x`. The proof (`../Sharpness.lean`) uses the ordinal sums of
  Proposition 4.3 with geometric blocks of lengths `(1-q)qⁿ`, `q = x/(2-x)`, `M` for
  `x = 1`, and their reflections in the second coordinate.
* An appendix, *The notions in formal terms*, defines `𝒞`, `λ`, `Π`, `M`, `W`, `h_C`, SI, SD, LTD, RTI,
  LTI, RTD, `ρ`, `τ` and `ξ`.
* Theorem 3.1 takes its hypotheses in separate sentences ("Suppose that …", "Suppose
  further that …", "Suppose moreover that …"). It keeps the independent `X ∼ F`, `Z ∼ G` and
  the bound for `ℙ(X>Z)` of the preprint, and restates each after "that is" in the form that
  is read: the joint distribution function `H(x,z)=F(x)G(z)`, and the bound with `P_H` and
  `E_H`.
* Definition 4.1 quantifies its items over `t ∈ T` and asks for continuity on `[0,1]`.
* Proposition 4.3 takes the sequences `a,b : ℕ → ℝ` and the copula `C` (given by its
  formula) as hypotheses. It also states that `∑(b_j-a_j)` converges, which "`=1`"
  already presupposes. The conclusion is split into two sentences.
* In Section 5 the function `g` is called bounded and Borel measurable, which the
  integrals `Q`, `B`, `P` need. The almost-everywhere statements are written as
  `λ(…)=1`.
* The checkerboard copulas are named `C_I`–`C_IV` (instead of `C_1`–`C_4`). Each example
  states the copula's formula, and Example 5.5 restates that of `C_II`.
* The figures are PNG files in `images/`.

## Check

```sh
lake build Papers.Rockel2026XiTau.Source.Certified
lake exe leanify check Papers/Rockel2026XiTau/Source/article.tex --vocab unitsquare --claims
```
