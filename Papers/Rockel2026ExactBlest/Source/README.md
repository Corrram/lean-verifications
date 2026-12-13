# Blest's rank correlation: the article, checked from its LaTeX source

`article.tex` is the manuscript *Rank weighting and asymmetry in Blest's rank
correlation: exact regions with Spearman's rho and with the symmetrized Blest coefficient*
(Marcus Rockel; revised version for *Fuzzy Sets and Systems*, first version
arXiv:2609.27634). [Leanify](https://github.com/Corrram/leanify) reads this file, states
its definitions and claims in Lean as they are printed, and Lean's kernel checks a proof of
each of them. No formal statement is written by hand, so what is verified is the text of
the article.

## What is verified

**[`article.leanify.md`](article.leanify.md) is the report**: it lists, result by result,
how many sentences are read, how many claims they make and how these are verified. Leanify
writes it with every certificate. In short:

| | |
| --- | --- |
| Definitions | 51, each shown to be well defined |
| Claims | 71: 67 proved through the formalization in the parent folder, 4 derived in the text from the claims they cite; none assumed, none unverified |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` (the standard axioms of Lean), nothing else |
| Sentences | 79 of 461 are read; the others are prose and assert nothing that is checked |

The statements of all lemmas, propositions, theorems and corollaries are read completely
and certified:

| In the article | Label | Claims |
| --- | --- | ---: |
| Lemma 2.1 | `lem:coupling` | 4 |
| Lemma 2.2 | `lem:symmetries` | 3 |
| Lemma 2.3 | `lem:rearrangement` | 2 |
| Theorem 3.1 | `thm:rho-nu` | 2 |
| Lemma 3.2 | `lem:rho-nu-values` | 3 |
| Corollary 3.3 | `cor:nu-rho` | 3 |
| Theorem 4.1 | `thm:eta-nu` | 2 |
| Lemma 4.2 | `lem:eta-nu-values` | 6 |
| Lemma 4.3 | `lem:dual-certificate` | 7 |
| Proposition 4.4 | `prop:dual-A` | 3 |
| Proposition 4.5 | `prop:dual-B` | 2 |
| Corollary 4.6 | `cor:asymmetry` | 5 |
| Corollary 4.8 | `cor:nu-transpose` | 8 |
| Remark 4.9 (b) | `rem:randomization` | 1 |

A further 13 claims are made in the running text (the definitions' side conditions, the
families `D_c`, `A_w`, `B_b` and the boundary functions), and 7 are steps of proofs.

**Not covered.** The printed proofs are, with few exceptions, not read sentence by
sentence: the claims are proved in Lean by the formalization, which does not always follow
the printed argument. Remark 3.4 (extreme-value copulas), Remark 4.7, the exchange argument
of Remark 4.9 (a) and the areas of Section 5 are prose and are not checked.

## Read it online

The [reader](https://corrram.github.io/lean-verifications/leanify/exact-blest-regions/)
shows the article with a marker at every sentence: what Leanify read there, the Lean
statement, and how it is verified.

## Files

| File | Role |
| --- | --- |
| `article.tex` | The source that is checked. `article.bbl`, `images/` and `reader.json` are for the online reader only. |
| `Compiled.lean` | `#leanify_article`: the kernel proves that the compiled document is the compilation of the file's contents, which the last string pins. |
| `Article.lean` | `#leanify_semantics`: every definition, claim (`claimK`) and definedness condition (`meaningfulK`, `wellDefinedI`) as a Lean statement, tied to the compiled document by kernel `rfl` theorems. |
| `Bridge.lean`, `Bridge2.lean`, `Bridge3.lean`, `Facts.lean` | The article's objects are those of the formalization: a copula of the article (a distribution function on the square) is a copula of the library (a probability measure with uniform marginals), and `rho`, `nu`, `eta`, the families and the boundary functions agree. |
| `Defined.lean`, `Examples.lean`, `Proofs.lean` | The proofs of the 51 definedness conditions and the 71 claims, from the theorems of `Papers/Rockel2026ExactBlest`. |
| `Certified.lean` | `#leanify_certify`: the kernel checks the certificate, and the command writes `article.leanify.md`, `article.leanify.json` (every sentence with its reading and Lean statement) and `article.leanify.tex` (the margin marks of `leanify.sty`). |

## Reproduce

```sh
lake exe cache get
lake build Papers.Rockel2026ExactBlest.Source.Certified
```

The build fails if the article does not match its pin, if a claim is not proved, or if a
proof uses an axiom beyond the three above. The site has this as a guide for a reader, step
by step, with what a success means and what it does not cover:
[Check it yourself](https://corrram.github.io/lean-verifications/leanify/exact-blest-regions/verify/). To see what Leanify reads without Lean's
proofs: `lake exe leanify check Papers/Rockel2026ExactBlest/Source/article.tex --claims`.
