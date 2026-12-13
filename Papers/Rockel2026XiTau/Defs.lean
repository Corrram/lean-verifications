import Copula

/-! # Shared notions for the formalization of `Rockel2026XiTau`

Left-tail increasing and right-tail decreasing copulas, in the style of the library's
`IsLTD` and `IsRTI` (chord inequalities without division). -/

open scoped unitInterval

namespace Papers.Rockel2026XiTau

open ProbabilityTheory

/-- Left-tail increasing: `u ↦ C(u,v)/u` is nondecreasing on `(0,1]`. -/
def IsLTI (C : Copula 2) : Prop :=
  ∀ a b v : I, a ≤ b → (b : ℝ) * C.cdf ![a, v] ≤ (a : ℝ) * C.cdf ![b, v]

/-- Right-tail decreasing: `u ↦ (v - C(u,v))/(1-u)` is nondecreasing on `[0,1)`. -/
def IsRTD (C : Copula 2) : Prop :=
  ∀ a b v : I, a ≤ b →
    (1 - (b : ℝ)) * ((v : ℝ) - C.cdf ![a, v]) ≤ (1 - (a : ℝ)) * ((v : ℝ) - C.cdf ![b, v])

end Papers.Rockel2026XiTau
