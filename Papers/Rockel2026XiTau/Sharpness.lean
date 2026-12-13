import Papers.Rockel2026XiTau.OrdinalSum
import Papers.Rockel2026XiTau.Source.Bridge
import Copula

/-! # Sharpness of Theorem 1.1 (`thm:main`)

For every `x ∈ [0,1]` some SI copula has `ξ = τ = x`, and some SD copula has
`ξ = -τ = x`.

* For `x < 1`, take the ordinal sum of product copulas on the geometric blocks
  `[1 - qⁿ, 1 - qⁿ⁺¹]` with `q = x / (2 - x)`. Its block lengths are `(1 - q) qⁿ`, so
  `ξ = τ = 1 - ∑ₙ (1 - q)² q²ⁿ = 1 - (1 - q) / (1 + q) = x` (Proposition 4.3).
* For `x = 1`, take `M`.
* The SD copulas are the reflections of these in the second coordinate, which keep `ξ`
  and change the sign of `τ`.
-/

open ProbabilityTheory
open scoped unitInterval

namespace Papers.Rockel2026XiTau

namespace Sharpness

/-- The ordinal sum data with blocks `[1 - qⁿ, 1 - qⁿ⁺¹]`. -/
noncomputable def geomData (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : OrdinalSum.Data where
  a n := 1 - q ^ n
  b n := 1 - q ^ (n + 1)
  a_nonneg n := by have := pow_le_one₀ (n := n) h0 h1.le; linarith
  a_le_b n := by
    have : q ^ (n + 1) ≤ q ^ n := pow_le_pow_of_le_one h0 h1.le (Nat.le_succ n)
    linarith
  b_le_one n := by have := pow_nonneg h0 (n + 1); linarith
  disj n m hnm := by
    rcases lt_or_gt_of_ne hnm with h | h
    · left; have := pow_le_pow_of_le_one h0 h1.le (show n + 1 ≤ m from h); linarith
    · right; have := pow_le_pow_of_le_one h0 h1.le (show m + 1 ≤ n from h); linarith
  tsum_L := by
    have h : (fun n : ℕ => (1 - q ^ (n + 1)) - (1 - q ^ n)) = fun n => (1 - q) * q ^ n := by
      funext n; ring
    show ∑' n : ℕ, ((1 - q ^ (n + 1)) - (1 - q ^ n)) = 1
    rw [h, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
    field_simp [show (1 : ℝ) - q ≠ 0 by linarith]

theorem tsum_L_sq (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑' n, (geomData q h0 h1).L n ^ 2 = (1 - q) / (1 + q) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h : (fun n => (geomData q h0 h1).L n ^ 2) = fun n : ℕ => (1 - q) ^ 2 * (q ^ 2) ^ n := by
    funext n
    show ((1 - q ^ (n + 1)) - (1 - q ^ n)) ^ 2 = (1 - q) ^ 2 * (q ^ 2) ^ n
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq2]
  have : (1 : ℝ) - q ^ 2 = (1 - q) * (1 + q) := by ring
  rw [this]
  field_simp [show (1 : ℝ) - q ≠ 0 by linarith, show (1 : ℝ) + q ≠ 0 by linarith]

/-- For `x < 1` the geometric ordinal sum with `q = x / (2 - x)` has `ξ = τ = x`. -/
theorem geom_values {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1), 1 - ∑' n, (geomData q h0 h1).L n ^ 2 = x := by
  have h2 : (0 : ℝ) < 2 - x := by linarith
  refine ⟨x / (2 - x), div_nonneg hx0 h2.le, (div_lt_one h2).2 (by linarith), ?_⟩
  rw [tsum_L_sq]
  have h3 : (1 : ℝ) + x / (2 - x) ≠ 0 := by
    have := div_nonneg hx0 h2.le; linarith
  field_simp
  ring

/-- For every `x ∈ [0,1]` some SI copula has `ξ = τ = x`. -/
theorem exists_isSI (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ C : Copula 2, C.IsSI ∧ C.chatterjeeXi = x ∧ C.kendallTau = x := by
  rcases hx1.lt_or_eq with hx1 | rfl
  · obtain ⟨q, h0, h1, hq⟩ := geom_values hx0 hx1
    let D := geomData q h0 h1
    have hC : ∀ u v : I, (OrdinalSum.Data.copula D).cdf ![u, v] = D.G u v :=
      fun u v => OrdinalSum.Data.cdf_copula (D := D) u v
    refine ⟨OrdinalSum.Data.copula D, ?_, ?_, ?_⟩
    · refine (Source.Bridge.SI_toLF _).mp
        (OrdinalSum.stochasticallyIncreasing_of D _ fun u v => ?_)
      exact hC u v
    · rw [OrdinalSum.Data.chatterjeeXi_eq _ hC]; exact hq
    · rw [OrdinalSum.Data.kendallTau_eq _ hC]; exact hq
  · exact ⟨Copula.comonotonic 2, Copula.isSI_comonotonic, Copula.chatterjeeXi_comonotonic,
      Copula.kendallTau_comonotonic⟩

/-- For every `x ∈ [0,1]` some SD copula has `ξ = -τ = x`. -/
theorem exists_isSD (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ C : Copula 2, C.IsSD ∧ C.chatterjeeXi = x ∧ -C.kendallTau = x := by
  obtain ⟨C, hSI, hxi, htau⟩ := exists_isSI x hx0 hx1
  refine ⟨C.reflect {1}, (Copula.isSD_reflect_second_iff C).2 hSI, ?_, ?_⟩
  · rw [Copula.RankRegion.XiBlest.Support.xi_reflect_second, hxi]
  · rw [Copula.kendallTau_reflect_second, neg_neg, htau]

end Sharpness

end Papers.Rockel2026XiTau
