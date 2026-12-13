import Papers.Rockel2026XiTau.Source.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `Papers.Rockel2026XiTau.Source.certificate`: every verified claim of `article.tex` holds and
every definition is well defined. `Papers.Rockel2026XiTau.Source.verifiedK : meaningfulK ∧ claimK` is then
claim `K`, as stated in the text. The command also writes
`article.leanify.json` (for the reader and the diagnostics) and `article.leanify.tex` (for the
margin marks of `leanify.sty`). -/

#leanify_certify Papers.Rockel2026XiTau.Source "article.tex" using Papers.Rockel2026XiTau.Source.Proofs
