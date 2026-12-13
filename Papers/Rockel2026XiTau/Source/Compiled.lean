import Leanify.Meta
import Leanify.Library.UnitSquare

/-! # `article.tex`, compiled

`Papers.Rockel2026XiTau.Source.doc` is the compilation of `Papers.Rockel2026XiTau.Source.source`, the contents of `article.tex`, by
`compileArticle Papers.Rockel2026XiTau.Source.vocab` (`leanify audit` has the kernel evaluate it). The last
string pins those contents: after editing the article, run

    lake exe leanify prepare Papers/Rockel2026XiTau/Source/article.tex --lean Papers/Rockel2026XiTau/Source\Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article Papers.Rockel2026XiTau.Source "article.tex" "fnv1a64:5f8ff5f49a0b029a" with Leanify.UnitSquare.withCore
