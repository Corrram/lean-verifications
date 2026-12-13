# Coverage

**Status: complete for stated scope.** Every theorem, lemma, proposition and example
statement of the article is read from its LaTeX source by Leanify and proved in Lean.

## Source and scope

The source is the author's preprint as certified in [Source/article.tex](Source/article.tex)
(Leanify pin `fnv1a64:bad5975ba987b67b`), with the wording edits listed in
[Source/article-edits.diff](Source/article-edits.diff). The edits change wording, not
mathematical content; the numbering below is that of the article.

The 43 claims Leanify reads are proved by the companion proofs
`Papers.Rockel2026XiTau.Source.Proofs.proofN` (and `companionN` for steps of printed
proofs); the certificate [Source/Certified.lean](Source/Certified.lean) checks that each
proof has exactly the type Leanify states, and its report is
[Source/article.leanify.md](Source/article.leanify.md). Where the formalization also has a
theorem in ordinary Lean notation, it is listed first.

Not in scope: sentences of printed proofs and examples that Leanify does not read
(listed in the report), the historical discussion, and figures.

## Result map

| Source result | Lean declaration | Status | Hypotheses, conventions, or gaps |
| --- | --- | --- | --- |
| Theorem 1.1 (SI: ξ ≤ τ; SD: ξ ≤ −τ) | `Papers.Rockel2026XiTau.xi_le_tau_of_isSI`, `Papers.Rockel2026XiTau.xi_le_neg_tau_of_isSD`, `Papers.Rockel2026XiTau.Source.Proofs.proof0`, `Papers.Rockel2026XiTau.Source.Proofs.proof2` | verified | As printed: claims 0 and 2 of the certificate. |
| Theorem 1.1 (sharpness: for every x ∈ [0,1] an SI copula with ξ = τ = x, an SD copula with ξ = −τ = x) | `Papers.Rockel2026XiTau.Sharpness.exists_isSI`, `Papers.Rockel2026XiTau.Sharpness.exists_isSD`, `Papers.Rockel2026XiTau.Source.Proofs.proof1`, `Papers.Rockel2026XiTau.Source.Proofs.proof3` | verified | Geometric ordinal sums of the product copula, `M` at x = 1, and their reflections. |
| Theorem 1.2 (LTD and RTI: ξ ≤ ρ, equality exactly for Π and M; LTI and RTD: ξ ≤ −ρ, equality exactly for Π and W) | `Papers.Rockel2026XiTau.xi_le_rho_of_isLTD_isRTI`, `Papers.Rockel2026XiTau.xi_eq_rho_iff_of_isLTD_isRTI`, `Papers.Rockel2026XiTau.xi_le_neg_rho_of_isLTI_isRTD`, `Papers.Rockel2026XiTau.xi_eq_neg_rho_iff_of_isLTI_isRTD`, `Papers.Rockel2026XiTau.Source.Proofs.proof4`, `Papers.Rockel2026XiTau.Source.Proofs.proof5`, `Papers.Rockel2026XiTau.Source.Proofs.proof6`, `Papers.Rockel2026XiTau.Source.Proofs.proof7` | verified | Claims 4–7 of the certificate. |
| Theorem 3.1 (sharp order-violation bound) | `Papers.Rockel2026XiTau.Source.Proofs.proof8` | verified |  |
| Lemma 3.2 | `Papers.Rockel2026XiTau.Source.Proofs.proof9` | verified |  |
| Proposition 4.2 (regular kernels) | `Papers.Rockel2026XiTau.Source.Proofs.proof10` | verified | Definition 4.1 is read as a definition and shown well defined. |
| Proposition 4.3 (ordinal sums of product copulas) | `Papers.Rockel2026XiTau.Source.Proofs.proof11`, `Papers.Rockel2026XiTau.Source.Proofs.proof12`, `Papers.Rockel2026XiTau.Source.Proofs.companion13`, `Papers.Rockel2026XiTau.Source.Proofs.companion14` | verified | Includes the two proof steps of the printed proof that Leanify reads. |
| Example 4.4 (LTD and RTI do not give ξ ≤ τ) | `Papers.Rockel2026XiTau.Source.Proofs.proof15`, `Papers.Rockel2026XiTau.Source.Proofs.proof16`, `Papers.Rockel2026XiTau.Source.Proofs.proof17`, `Papers.Rockel2026XiTau.Source.Proofs.proof18`, `Papers.Rockel2026XiTau.Source.Proofs.proof19`, `Papers.Rockel2026XiTau.Source.Proofs.proof20` | verified | The read sentences of the example. |
| Example 4.5 (the SI Kendall bound is directional) | `Papers.Rockel2026XiTau.Source.Proofs.proof21`, `Papers.Rockel2026XiTau.Source.Proofs.proof22`, `Papers.Rockel2026XiTau.Source.Proofs.proof23`, `Papers.Rockel2026XiTau.Source.Proofs.proof24` | verified | The read sentences of the example. |
| Lemma 5.1 (one-dimensional estimate) | `Papers.Rockel2026XiTau.Source.Proofs.proof25`, `Papers.Rockel2026XiTau.Source.Proofs.proof26` | verified |  |
| Lemma 5.2 (equality case) | `Papers.Rockel2026XiTau.Source.Proofs.proof27`, `Papers.Rockel2026XiTau.Source.Proofs.companion28` | verified | Includes one read step of the printed proof. |
| Example 5.3 (LTD alone does not give ξ ≤ ρ) | `Papers.Rockel2026XiTau.Source.Proofs.proof29`, `Papers.Rockel2026XiTau.Source.Proofs.proof30`, `Papers.Rockel2026XiTau.Source.Proofs.proof31`, `Papers.Rockel2026XiTau.Source.Proofs.proof32` | verified | The read sentences of the example. |
| Example 5.4 (RTI alone does not give ξ ≤ ρ) | `Papers.Rockel2026XiTau.Source.Proofs.proof33`, `Papers.Rockel2026XiTau.Source.Proofs.proof34`, `Papers.Rockel2026XiTau.Source.Proofs.proof35`, `Papers.Rockel2026XiTau.Source.Proofs.proof36`, `Papers.Rockel2026XiTau.Source.Proofs.proof37`, `Papers.Rockel2026XiTau.Source.Proofs.proof38` | verified | The read sentences of the example. |
| Example 5.5 (the Spearman bound is directional) | `Papers.Rockel2026XiTau.Source.Proofs.proof39`, `Papers.Rockel2026XiTau.Source.Proofs.proof40`, `Papers.Rockel2026XiTau.Source.Proofs.proof41`, `Papers.Rockel2026XiTau.Source.Proofs.proof42` | verified | The read sentences of the example. |

## Differences from the article

The certified source differs from the original preprint in wording only; see
[Source/README.md](Source/README.md) for every edit and its reason. Sharpness in
Theorem 1.1 is stated, as the author intends, as attainment of `ξ = τ = x` (respectively
`ξ = −τ = x`) for every `x ∈ [0,1]`.
