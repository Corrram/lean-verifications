import Papers.Rockel2026XiTau.CheckerboardsBasic

/-! # The checkerboard examples 5.2–5.5

* The claims that need no `ξ` or `τ`, as Leanify states them: `claimK_holds` for
  `K ∈ {15, 16, 17, 20, 21, 22, 29, 30, 32, 33, 34, 35, 37, 39, 41}`, and `copulas_CIII`,
  `copulas_CIV`, `copulas_CII25`.
* `ξ` and `τ` on the library: every `C : Copula 2` with the distribution function of an
  example is the library's checkerboard copula with its cell masses, and the library's
  checkerboard formulas give `CI_xi`, `CI_tau`, `CII_transpose_xi`, `CII_tau`, `CIII_xi`,
  `CIV_xi`.

Tail monotonicity: on each quarter `[k/4,(k+1)/4]` in the first variable, the distribution
function is affine, `C(u,v) = α + β u`. `u ↦ C(u,v)/u` is nonincreasing on a cell when
`α ≥ 0`, and `u ↦ (v - C(u,v))/(1-u)` is nonincreasing on a cell when `α + β ≥ v`; the cells
glue (`AntitoneOn.union_right`). -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval BigOperators
open Papers.Rockel2026XiTau.Source

namespace Papers.Rockel2026XiTau

open Checkerboard

/-! ## `ξ` and `τ` on the library -/

section Library

open Copula.RankRegion.XiBlest.Support

theorem CI_xi (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CI u v) :
    C.chatterjeeXi = 23 / 36 := by
  rw [eq_checkerboard (C := C) AI (fun u v => by rw [h, CI_eq]; rfl), Copula.CellMass.checkerboard,
    patchwork_xi_formula]
  simp [Copula.chatterjeeXi_independence, width_P4, cellPrefix, Fin.sum_univ_four, AI, mI]
  norm_num

theorem CI_tau (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CI u v) :
    C.kendallTau = 7 / 12 := by
  rw [eq_checkerboard (C := C) AI (fun u v => by rw [h, CI_eq]; rfl), Copula.CellMass.checkerboard,
    patchwork_tau_formula]
  simp [Copula.kendallTau_independence, orderHalf, Fin.sum_univ_four, AI, mI]
  norm_num

theorem CII_transpose_xi (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CII u v) :
    C.transpose.chatterjeeXi = 1 / 2 := by
  rw [eq_checkerboard (C := C.transpose) AIIt (fun u v => by rw [Copula.cdf_transpose, h, CII_swap]; rfl),
    Copula.CellMass.checkerboard, patchwork_xi_formula]
  simp [Copula.chatterjeeXi_independence, width_P4, cellPrefix, Fin.sum_univ_four, AIIt, mIIt]
  norm_num

theorem CII_tau (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CII u v) :
    C.kendallTau = 1 / 4 := by
  rw [eq_checkerboard (C := C) AII (fun u v => by rw [h, CII_eq]; rfl), Copula.CellMass.checkerboard,
    patchwork_tau_formula]
  simp [Copula.kendallTau_independence, orderHalf, Fin.sum_univ_four, AII, mII]
  norm_num

theorem CIII_xi (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CIII u v) :
    C.chatterjeeXi = 1 / 4 := by
  rw [eq_checkerboard (C := C) AIII (fun u v => by rw [h, CIII_eq]; rfl), Copula.CellMass.checkerboard,
    patchwork_xi_formula]
  simp [Copula.chatterjeeXi_independence, width_P4, cellPrefix, Fin.sum_univ_four, AIII, mIII]
  norm_num

theorem CIV_xi (C : Copula 2) (h : ∀ u v : I, C.cdf ![u, v] = CIV u v) :
    C.chatterjeeXi = 1 / 4 := by
  rw [eq_checkerboard (C := C) AIV (fun u v => by rw [h, CIV_eq]; rfl), Copula.CellMass.checkerboard,
    patchwork_xi_formula]
  simp [Copula.chatterjeeXi_independence, width_P4, cellPrefix, Fin.sum_univ_four, AIV, mIV]
  norm_num

end Library

/-! ## The examples are copulas -/

theorem claim15_holds : Source.claim15 := by
  show copulas CI
  rw [CI_eq]; exact copulas_cb AI

theorem claim21_holds : Source.claim21 := by
  show copulas CII
  rw [CII_eq]; exact copulas_cb AII

theorem copulas_CII25 : copulas CII25 := by
  rw [CII25_eq]; exact copulas_cb AII

theorem copulas_CIII : copulas CIII := by
  rw [CIII_eq]; exact copulas_cb AIII

theorem copulas_CIV : copulas CIV := by
  rw [CIV_eq]; exact copulas_cb AIV

/-! ## Spearman's rho -/

theorem claim20_holds : Source.claim20 := by
  show rho CI = 13 / 16
  rw [CI_eq, rho_cb]
  simp [mI, a, Fin.sum_univ_four]
  norm_num

theorem claim32_holds : Source.claim32 := by
  show rho CIII = 3 / 16
  rw [CIII_eq, rho_cb]
  simp [mIII, a, Fin.sum_univ_four]
  norm_num

theorem claim37_holds : Source.claim37 := by
  show rho CIV = 3 / 16
  rw [CIV_eq, rho_cb]
  simp [mIV, a, Fin.sum_univ_four]
  norm_num

theorem claim41_holds : Source.claim41 := by
  show rho CII25 = 3 / 8
  rw [CII25_eq, rho_cb]
  simp [mII, a, Fin.sum_univ_four]
  norm_num

/-! ## Tail monotonicity of a function that is affine on the four quarters -/

namespace Checkerboard

theorem antitoneOn_ltd_cell {g : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Ioi 0) (α β : ℝ) (hα : 0 ≤ α)
    (hg : ∀ u ∈ s, g u = α + β * u) : AntitoneOn (fun u => g u / u) s := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hs hx
  have hy0 : 0 < y := hs hy
  simp only
  rw [hg x hx, hg y hy, div_le_div_iff₀ hy0 hx0]
  nlinarith [mul_le_mul_of_nonneg_left hxy hα]

theorem antitoneOn_rti_cell {g : ℝ → ℝ} {s : Set ℝ} (hs : s ⊆ Iio 1) (c α β : ℝ) (hα : c ≤ α + β)
    (hg : ∀ u ∈ s, g u = α + β * u) : AntitoneOn (fun u => (c - g u) / (1 - u)) s := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := sub_pos.2 (hs hx)
  have hy1 : 0 < 1 - y := sub_pos.2 (hs hy)
  simp only
  rw [hg x hx, hg y hy, div_le_div_iff₀ hy1 hx1]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hα)]

/-- A function on `[0,1]`, affine on each quarter with a nonnegative intercept: `g(u)/u` is
nonincreasing on `(0,1]`. -/
theorem ltd_of_cells (g : ℝ → ℝ) (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : ℝ)
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃) (h₄ : 0 ≤ α₄)
    (g₁ : ∀ u, 0 ≤ u → u ≤ 1 / 4 → g u = α₁ + β₁ * u)
    (g₂ : ∀ u, 1 / 4 ≤ u → u ≤ 1 / 2 → g u = α₂ + β₂ * u)
    (g₃ : ∀ u, 1 / 2 ≤ u → u ≤ 3 / 4 → g u = α₃ + β₃ * u)
    (g₄ : ∀ u, 3 / 4 ≤ u → u ≤ 1 → g u = α₄ + β₄ * u)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) : g y / y ≤ g x / x := by
  have A1 : AntitoneOn (fun u => g u / u) (Ioc 0 (1 / 4)) :=
    antitoneOn_ltd_cell (fun u hu => hu.1) α₁ β₁ h₁ (fun u hu => g₁ u hu.1.le hu.2)
  have A2 : AntitoneOn (fun u => g u / u) (Icc (1 / 4) (1 / 2)) :=
    antitoneOn_ltd_cell (fun u hu => lt_of_lt_of_le (by norm_num) hu.1) α₂ β₂ h₂
      (fun u hu => g₂ u hu.1 hu.2)
  have A3 : AntitoneOn (fun u => g u / u) (Icc (1 / 2) (3 / 4)) :=
    antitoneOn_ltd_cell (fun u hu => lt_of_lt_of_le (by norm_num) hu.1) α₃ β₃ h₃
      (fun u hu => g₃ u hu.1 hu.2)
  have A4 : AntitoneOn (fun u => g u / u) (Icc (3 / 4) 1) :=
    antitoneOn_ltd_cell (fun u hu => lt_of_lt_of_le (by norm_num) hu.1) α₄ β₄ h₄
      (fun u hu => g₄ u hu.1 hu.2)
  have A12 := A1.union_right A2 (isGreatest_Ioc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Ioc_union_Icc_eq_Ioc (by norm_num) (by norm_num)] at A12
  have A123 := A12.union_right A3 (isGreatest_Ioc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Ioc_union_Icc_eq_Ioc (by norm_num) (by norm_num)] at A123
  have A := A123.union_right A4 (isGreatest_Ioc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Ioc_union_Icc_eq_Ioc (by norm_num) (by norm_num)] at A
  exact A ⟨hx, hxy.trans hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy

/-- A function on `[0,1]`, affine on each quarter, `g(u) = α + β u` with `α + β ≥ c`:
`(c - g(u))/(1-u)` is nonincreasing on `[0,1)`. -/
theorem rti_of_cells (g : ℝ → ℝ) (c α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : ℝ)
    (h₁ : c ≤ α₁ + β₁) (h₂ : c ≤ α₂ + β₂) (h₃ : c ≤ α₃ + β₃) (h₄ : c ≤ α₄ + β₄)
    (g₁ : ∀ u, 0 ≤ u → u ≤ 1 / 4 → g u = α₁ + β₁ * u)
    (g₂ : ∀ u, 1 / 4 ≤ u → u ≤ 1 / 2 → g u = α₂ + β₂ * u)
    (g₃ : ∀ u, 1 / 2 ≤ u → u ≤ 3 / 4 → g u = α₃ + β₃ * u)
    (g₄ : ∀ u, 3 / 4 ≤ u → u ≤ 1 → g u = α₄ + β₄ * u)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (c - g y) / (1 - y) ≤ (c - g x) / (1 - x) := by
  have A1 : AntitoneOn (fun u => (c - g u) / (1 - u)) (Icc 0 (1 / 4)) :=
    antitoneOn_rti_cell (fun u hu => lt_of_le_of_lt hu.2 (by norm_num)) c α₁ β₁ h₁
      (fun u hu => g₁ u hu.1 hu.2)
  have A2 : AntitoneOn (fun u => (c - g u) / (1 - u)) (Icc (1 / 4) (1 / 2)) :=
    antitoneOn_rti_cell (fun u hu => lt_of_le_of_lt hu.2 (by norm_num)) c α₂ β₂ h₂
      (fun u hu => g₂ u hu.1 hu.2)
  have A3 : AntitoneOn (fun u => (c - g u) / (1 - u)) (Icc (1 / 2) (3 / 4)) :=
    antitoneOn_rti_cell (fun u hu => lt_of_le_of_lt hu.2 (by norm_num)) c α₃ β₃ h₃
      (fun u hu => g₃ u hu.1 hu.2)
  have A4 : AntitoneOn (fun u => (c - g u) / (1 - u)) (Ico (3 / 4) 1) :=
    antitoneOn_rti_cell (fun u hu => hu.2) c α₄ β₄ h₄ (fun u hu => g₄ u hu.1 hu.2.le)
  have A12 := A1.union_right A2 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at A12
  have A123 := A12.union_right A3 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at A123
  have A := A123.union_right A4 (isGreatest_Icc (by norm_num)) (isLeast_Ico (by norm_num))
  rw [Icc_union_Ico_eq_Ico (by norm_num) (by norm_num)] at A
  exact A ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans hxy, hy⟩ hxy

end Checkerboard

/-! ## Left tail decreasing, right tail increasing -/

theorem claim16_holds : Source.claim16 := by
  have hv' : ∀ v : ℝ, 0 < v ∧ v < 1 → 0 ≤ v ∧ v ≤ 1 := fun v hv => ⟨hv.1.le, hv.2.le⟩
  constructor
  · intro v hv x hx y hy hxy
    obtain ⟨r12, r23, r34, r4, -⟩ := ramps (hv' v hv).1 (hv' v hv).2
    refine ltd_of_cells (fun u => CI (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
      0 (ellR 1 v)
      ((ellR 1 v - ellR 2 v / 3 - 2 * ellR 3 v / 3) / 4) (ellR 2 v / 3 + 2 * ellR 3 v / 3)
      ((ellR 1 v - ellR 2 v) / 4) (2 * ellR 2 v / 3 + ellR 3 v / 3)
      ((ellR 1 v + ellR 2 v + ellR 3 v - 3 * ellR 4 v) / 4) (ellR 4 v)
      le_rfl (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ hx.1 hxy hy.2
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell1 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell2 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell3 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell4 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
  · intro v hv x hx y hy hxy
    obtain ⟨r12, r23, r34, r4, rs⟩ := ramps (hv' v hv).1 (hv' v hv).2
    refine rti_of_cells (fun u => CI (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
      v 0 (ellR 1 v)
      ((ellR 1 v - ellR 2 v / 3 - 2 * ellR 3 v / 3) / 4) (ellR 2 v / 3 + 2 * ellR 3 v / 3)
      ((ellR 1 v - ellR 2 v) / 4) (2 * ellR 2 v / 3 + ellR 3 v / 3)
      ((ellR 1 v + ellR 2 v + ellR 3 v - 3 * ellR 4 v) / 4) (ellR 4 v)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ hx.1 hxy hy.2
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell1 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell2 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell3 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring
    · intro u h0 h1
      obtain ⟨e1, e2, e3, e4⟩ := cell4 h0 h1
      simp only [CI, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
        ell_proj (hv' v hv).1 (hv' v hv).2, e1, e2, e3, e4]
      ring

/-- The cell computation in the tail monotonicity proofs: on the quarter of `u`, the
distribution function `F` is `α + β u`. -/
local macro "cell_tac " F:ident c:ident hv0:ident hv1:ident : tactic =>
  `(tactic| (intro u h0 h1
             obtain ⟨e1, e2, e3, e4⟩ := $c h0 h1
             simp only [$F:ident, ell_proj (by linarith : (0 : ℝ) ≤ u) (by linarith : u ≤ 1),
               ell_proj $hv0 $hv1, e1, e2, e3, e4]
             ring))

theorem claim29_holds : Source.claim29 := by
  intro v hv x hx y hy hxy
  have hv0 : 0 ≤ v := hv.1.le
  have hv1 : v ≤ 1 := hv.2.le
  obtain ⟨r12, r23, r34, r4, -⟩ := ramps hv0 hv1
  refine ltd_of_cells (fun u => CIII (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
    0 ((ellR 1 v + ellR 2 v) / 2)
    ((ellR 1 v + ellR 2 v - ellR 3 v - ellR 4 v) / 8) ((ellR 3 v + ellR 4 v) / 2)
    0 ((ellR 1 v + ellR 2 v + ellR 3 v + ellR 4 v) / 4)
    0 ((ellR 1 v + ellR 2 v + ellR 3 v + ellR 4 v) / 4)
    le_rfl (by linarith) le_rfl le_rfl ?_ ?_ ?_ ?_ hx.1 hxy hy.2
  · cell_tac CIII cell1 hv0 hv1
  · cell_tac CIII cell2 hv0 hv1
  · cell_tac CIII cell3 hv0 hv1
  · cell_tac CIII cell4 hv0 hv1

theorem claim33_holds : Source.claim33 := by
  intro v hv x hx y hy hxy
  have hv0 : 0 ≤ v := hv.1.le
  have hv1 : v ≤ 1 := hv.2.le
  obtain ⟨r12, r23, r34, r4, rs⟩ := ramps hv0 hv1
  refine rti_of_cells (fun u => CIV (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
    v 0 ((ellR 1 v + ellR 2 v + ellR 3 v + ellR 4 v) / 4)
    0 ((ellR 1 v + ellR 2 v + ellR 3 v + ellR 4 v) / 4)
    ((ellR 3 v + ellR 4 v - ellR 1 v - ellR 2 v) / 8) ((ellR 1 v + ellR 2 v) / 2)
    ((ellR 1 v + ellR 2 v - ellR 3 v - ellR 4 v) / 4) ((ellR 3 v + ellR 4 v) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ hx.1 hxy hy.2
  · cell_tac CIV cell1 hv0 hv1
  · cell_tac CIV cell2 hv0 hv1
  · cell_tac CIV cell3 hv0 hv1
  · cell_tac CIV cell4 hv0 hv1

theorem claim39_holds : Source.claim39 := by
  constructor
  · intro v hv x hx y hy hxy
    have hv0 : 0 ≤ v := hv.1.le
    have hv1 : v ≤ 1 := hv.2.le
    obtain ⟨r12, r23, r34, r4, -⟩ := ramps hv0 hv1
    refine ltd_of_cells
      (fun u => CII25 (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
      0 ((ellR 1 v + ellR 3 v) / 2) 0 ((ellR 1 v + ellR 3 v) / 2)
      ((ellR 1 v + ellR 3 v - ellR 2 v - ellR 4 v) / 4) ((ellR 2 v + ellR 4 v) / 2)
      ((ellR 1 v + ellR 3 v - ellR 2 v - ellR 4 v) / 4) ((ellR 2 v + ellR 4 v) / 2)
      le_rfl le_rfl (by linarith) (by linarith) ?_ ?_ ?_ ?_ hx.1 hxy hy.2
    · cell_tac CII25 cell1 hv0 hv1
    · cell_tac CII25 cell2 hv0 hv1
    · cell_tac CII25 cell3 hv0 hv1
    · cell_tac CII25 cell4 hv0 hv1
  · intro v hv x hx y hy hxy
    have hv0 : 0 ≤ v := hv.1.le
    have hv1 : v ≤ 1 := hv.2.le
    obtain ⟨r12, r23, r34, r4, rs⟩ := ramps hv0 hv1
    refine rti_of_cells
      (fun u => CII25 (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one v))
      v 0 ((ellR 1 v + ellR 3 v) / 2) 0 ((ellR 1 v + ellR 3 v) / 2)
      ((ellR 1 v + ellR 3 v - ellR 2 v - ellR 4 v) / 4) ((ellR 2 v + ellR 4 v) / 2)
      ((ellR 1 v + ellR 3 v - ellR 2 v - ellR 4 v) / 4) ((ellR 2 v + ellR 4 v) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ hx.1 hxy hy.2
    · cell_tac CII25 cell1 hv0 hv1
    · cell_tac CII25 cell2 hv0 hv1
    · cell_tac CII25 cell3 hv0 hv1
    · cell_tac CII25 cell4 hv0 hv1

/-! ## The counterexamples to tail monotonicity -/

theorem claim30_holds : Source.claim30 := by
  intro h
  have := h (1 / 2) (by norm_num) (1 / 4) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num [CIII, ell, Set.coe_projIcc] at this

theorem claim34_holds : Source.claim34 := by
  intro h
  have := h (1 / 2) (by norm_num) (1 / 2) (by norm_num) (3 / 4) (by norm_num) (by norm_num)
  norm_num [CIV, ell, Set.coe_projIcc] at this

theorem claim35_holds : Source.claim35 := claim34_holds

/-! ## Stochastic monotonicity -/

/-- If `u ↦ CI(u,v)` were `∫₀ᵘ h(t,v) dt` with `h(·,v)` nonincreasing, it would be concave;
at `v = 1/2` its increments over `[1/4,1/2]` and `[1/2,3/4]` are `1/12 < 1/6`. -/
theorem claim17_holds : Source.claim17 := by
  rintro ⟨h, -, hint, hmono⟩
  let v : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := fun t => (h (Set.projIcc 0 1 zero_le_one t) v : ℝ)
  have hanti : AntitoneOn k (Icc 0 1) := by
    intro x _ y _ hxy
    refine hmono _ _ v ⟨?_, by norm_num [v], by norm_num [v]⟩
    simp only [Set.coe_projIcc]
    exact max_le_max le_rfl (min_le_min le_rfl hxy)
  have hii : ∀ b c : ℝ, 0 ≤ b → b ≤ c → c ≤ 1 → IntervalIntegrable k volume b c := by
    intro b c hb hbc hc
    refine (hanti.mono ?_).intervalIntegrable
    rw [uIcc_of_le hbc]
    exact Icc_subset_Icc hb hc
  have hF : ∀ u : I, CI u v = ∫ t in (0 : ℝ)..(u : ℝ), k t := fun u => hint u v
  have v1 := hF ⟨1 / 4, by norm_num, by norm_num⟩
  have v2 := hF ⟨1 / 2, by norm_num, by norm_num⟩
  have v3 := hF ⟨3 / 4, by norm_num, by norm_num⟩
  norm_num [CI, ell, v] at v1 v2 v3
  have d1 : ∫ t in (1 / 4 : ℝ)..(1 / 2), k t = 1 / 12 := by
    rw [← intervalIntegral.integral_interval_sub_left (hii 0 (1 / 2) le_rfl (by norm_num) (by norm_num))
      (hii 0 (1 / 4) le_rfl (by norm_num) (by norm_num)), ← v1, ← v2]
    norm_num
  have d2 : ∫ t in (1 / 2 : ℝ)..(3 / 4), k t = 1 / 6 := by
    rw [← intervalIntegral.integral_interval_sub_left (hii 0 (3 / 4) le_rfl (by norm_num) (by norm_num))
      (hii 0 (1 / 2) le_rfl (by norm_num) (by norm_num)), ← v2, ← v3]
    norm_num
  have b1 : ∫ _ in (1 / 4 : ℝ)..(1 / 2), k (1 / 2) ≤ ∫ t in (1 / 4 : ℝ)..(1 / 2), k t :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hii _ _ (by norm_num) (by norm_num) (by norm_num))
      (fun t ht => hanti ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2)
  have b2 : ∫ t in (1 / 2 : ℝ)..(3 / 4), k t ≤ ∫ _ in (1 / 2 : ℝ)..(3 / 4), k (1 / 2) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hii _ _ (by norm_num) (by norm_num) (by norm_num)) intervalIntegrable_const
      (fun t ht => hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1)
  rw [d1, intervalIntegral.integral_const, smul_eq_mul] at b1
  rw [d2, intervalIntegral.integral_const, smul_eq_mul] at b2
  linarith

namespace Checkerboard

/-- The conditional distribution function of `CII`: `(ℓ₁+ℓ₃)(v)/2` for `u ≤ 1/2`, and
`(ℓ₂+ℓ₄)(v)/2` for `u > 1/2`. -/
noncomputable def hII (x v : I) : I :=
  Set.projIcc 0 1 zero_le_one
    (if (x : ℝ) ≤ 1 / 2 then (ell 1 v + ell 3 v) / 2 else (ell 2 v + ell 4 v) / 2)

theorem coe_hII (x v : I) : (hII x v : ℝ) =
    if (x : ℝ) ≤ 1 / 2 then (ell 1 v + ell 3 v) / 2 else (ell 2 v + ell 4 v) / 2 := by
  have h0 : ∀ k, 0 ≤ ell k v := fun k => ellR_nonneg k v
  have h1 : ∀ k, ell k v ≤ 1 := fun k => ellR_le_one k v
  have hm : 0 ≤ (if (x : ℝ) ≤ 1 / 2 then (ell 1 v + ell 3 v) / 2 else (ell 2 v + ell 4 v) / 2) ∧
      (if (x : ℝ) ≤ 1 / 2 then (ell 1 v + ell 3 v) / 2 else (ell 2 v + ell 4 v) / 2) ≤ 1 := by
    split_ifs
    · constructor <;> linarith [h0 1, h0 3, h1 1, h1 3]
    · constructor <;> linarith [h0 2, h0 4, h1 2, h1 4]
  unfold hII
  rw [Set.projIcc_of_mem _ hm]

theorem ramps_I (v : I) : ell 2 v ≤ ell 1 v ∧ ell 4 v ≤ ell 3 v :=
  ⟨(ramps v.2.1 v.2.2).1, (ramps v.2.1 v.2.2).2.2.1⟩

end Checkerboard

theorem claim22_holds : Source.claim22 := by
  refine ⟨hII, ?_, ?_, ?_⟩
  · show Measurable fun p : I × I => (hII p.1 p.2 : ℝ)
    simp_rw [coe_hII]
    refine Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_fst)
      measurable_const) ?_ ?_
    · exact ((((continuous_ell 1).comp continuous_snd).add
        ((continuous_ell 3).comp continuous_snd)).div_const 2).measurable
    · exact ((((continuous_ell 2).comp continuous_snd).add
        ((continuous_ell 4).comp continuous_snd)).div_const 2).measurable
  · intro u v
    show CII u v = ∫ t in (0 : ℝ)..(u : ℝ), (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ)
    obtain ⟨r12, r34⟩ := ramps_I v
    have hk : ∀ t, 0 ≤ t → t ≤ 1 → (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ) =
        if t ≤ 1 / 2 then (ell 1 v + ell 3 v) / 2 else (ell 2 v + ell 4 v) / 2 := by
      intro t h0 h1
      rw [coe_hII, Set.projIcc_of_mem _ ⟨h0, h1⟩]
    have hanti : Antitone fun t : ℝ => (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ) := by
      intro x y hxy
      have hp := Set.monotone_projIcc (zero_le_one' ℝ) hxy
      change ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) ≤ Set.projIcc 0 1 zero_le_one y at hp
      simp only [coe_hII]
      split_ifs <;> linarith
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    rcases le_total (u : ℝ) (1 / 2) with hu | hu
    · have hc : ∫ t in (0 : ℝ)..(u : ℝ), (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ) =
          ∫ _ in (0 : ℝ)..(u : ℝ), (ell 1 v + ell 3 v) / 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hu0] at ht
        dsimp only
        rw [hk t ht.1 (ht.2.trans hu1)]
        split_ifs with h'
        · rfl
        · exact absurd (ht.2.trans hu) h'
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      have hs : ellR 1 u + ellR 2 u = 4 * u ∧ ellR 3 u = 0 ∧ ellR 4 u = 0 := by
        rcases le_total (u : ℝ) (1 / 4) with h' | h'
        · obtain ⟨e1, e2, e3, e4⟩ := cell1 hu0 h'
          exact ⟨by rw [e1, e2]; ring, e3, e4⟩
        · obtain ⟨e1, e2, e3, e4⟩ := cell2 h' hu
          exact ⟨by rw [e1, e2]; ring, e3, e4⟩
      simp only [CII, ell_eq_ellR, hs.2.1, hs.2.2]
      linear_combination (1 / 8 * (ellR 1 v + ellR 3 v)) * hs.1
    · have hii : ∀ b c : ℝ, IntervalIntegrable
          (fun t : ℝ => (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ)) volume b c :=
        fun b c => hanti.intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (1 / 2)) (hii (1 / 2) u)]
      have hc1 : ∫ t in (0 : ℝ)..(1 / 2), (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ) =
          ∫ _ in (0 : ℝ)..(1 / 2), (ell 1 v + ell 3 v) / 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        dsimp only
        rw [hk t ht.1 (by linarith [ht.2])]
        split_ifs with h'
        · rfl
        · exact absurd ht.2 h'
      have hc2 : ∫ t in (1 / 2 : ℝ)..(u : ℝ), (hII (Set.projIcc 0 1 zero_le_one t) v : ℝ) =
          ∫ _ in (1 / 2 : ℝ)..(u : ℝ), (ell 2 v + ell 4 v) / 2 := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall (fun t ht => ?_)
        rw [uIoc_of_le hu] at ht
        rw [hk t (by linarith [ht.1]) (ht.2.trans hu1)]
        split_ifs with h'
        · linarith [ht.1]
        · rfl
      rw [hc1, hc2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
        smul_eq_mul]
      have hs : ellR 1 u = 1 ∧ ellR 2 u = 1 ∧ ellR 3 u + ellR 4 u = 4 * u - 2 := by
        rcases le_total (u : ℝ) (3 / 4) with h' | h'
        · obtain ⟨e1, e2, e3, e4⟩ := cell3 hu h'
          exact ⟨e1, e2, by rw [e3, e4]; ring⟩
        · obtain ⟨e1, e2, e3, e4⟩ := cell4 h' hu1
          exact ⟨e1, e2, by rw [e3, e4]; ring⟩
      simp only [CII, ell_eq_ellR, hs.1, hs.2.1]
      linear_combination (1 / 8 * (ellR 2 v + ellR 4 v)) * hs.2.2
  · intro x y v ⟨hxy, _, _⟩
    obtain ⟨r12, r34⟩ := ramps_I v
    simp only [coe_hII]
    split_ifs <;> linarith

end Papers.Rockel2026XiTau
