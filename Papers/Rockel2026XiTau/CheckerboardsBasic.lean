import Papers.Rockel2026XiTau.Source.Article
import Copula

/-! # The checkerboard copulas of Examples 5.2–5.5: the basic facts

The copulas `CI`, `CII`, `CII25`, `CIII`, `CIV` of the article are `4 × 4` checkerboard
copulas. Here:

* `ell k t = ellR k t` is the distribution function of the uniform law on the `k`-th quarter,
  and the cell values of `ellR` on the four quarters;
* `cb m u v = ∑ i j, m i j * ell (i+1) u * ell (j+1) v`, and every example is `cb m` for its
  matrix of cell masses `m`;
* the checkerboard copulas of the library (`CellMass.checkerboard` on the uniform partition
  `P4` into four cells) have distribution function `cb m`; so the examples are copulas of the
  article, and their `ξ` and `τ` follow from the library's checkerboard formulas
  (`patchwork_xi_formula`, `patchwork_tau_formula`);
* Spearman's `rho` of `cb m` is `12 ∑ m i j a i a j - 3` with `a i = ∫ ell (i+1)`. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval BigOperators
open Papers.Rockel2026XiTau.Source

namespace Papers.Rockel2026XiTau

namespace Checkerboard

/-! ## The ramps `ell` -/

/-- `ell k` on the real line. -/
noncomputable def ellR (k t : ℝ) : ℝ := min (max (4 * t - k + 1) 0) 1

theorem ell_eq_ellR (k : ℝ) (t : I) : ell k t = ellR k t := rfl

theorem ell_proj {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℝ) (h : (0 : ℝ) ≤ 1) :
    ell k (Set.projIcc 0 1 h t) = ellR k t := by
  rw [ell_eq_ellR, Set.projIcc_of_mem h ⟨h0, h1⟩]

theorem continuous_ellR (k : ℝ) : Continuous (ellR k) := by
  unfold ellR; fun_prop

theorem continuous_ell (k : ℝ) : Continuous (ell k) :=
  (continuous_ellR k).comp continuous_subtype_val

theorem ellR_of_le {k t : ℝ} (h : 4 * t ≤ k - 1) : ellR k t = 0 := by
  unfold ellR
  rw [max_eq_right (by linarith), min_eq_left zero_le_one]

theorem ellR_of_ge {k t : ℝ} (h : k ≤ 4 * t) : ellR k t = 1 := by
  unfold ellR
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

theorem ellR_of_mem {k t : ℝ} (h1 : k - 1 ≤ 4 * t) (h2 : 4 * t ≤ k) : ellR k t = 4 * t - k + 1 := by
  unfold ellR
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem ellR_nonneg (k t : ℝ) : 0 ≤ ellR k t :=
  le_min (le_max_right _ _) zero_le_one

theorem ellR_le_one (k t : ℝ) : ellR k t ≤ 1 := min_le_right _ _

theorem ellR_succ_le (k t : ℝ) : ellR (k + 1) t ≤ ellR k t := by
  unfold ellR
  exact min_le_min_right _ (max_le_max_right _ (by linarith))

/-- The values of the four ramps on the first quarter. -/
theorem cell1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    ellR 1 t = 4 * t ∧ ellR 2 t = 0 ∧ ellR 3 t = 0 ∧ ellR 4 t = 0 := by
  refine ⟨?_, ellR_of_le (by linarith), ellR_of_le (by linarith), ellR_of_le (by linarith)⟩
  rw [ellR_of_mem (by linarith) (by linarith)]; ring

theorem cell2 {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t ≤ 1 / 2) :
    ellR 1 t = 1 ∧ ellR 2 t = 4 * t - 1 ∧ ellR 3 t = 0 ∧ ellR 4 t = 0 := by
  refine ⟨ellR_of_ge (by linarith), ?_, ellR_of_le (by linarith), ellR_of_le (by linarith)⟩
  rw [ellR_of_mem (by linarith) (by linarith)]; ring

theorem cell3 {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 3 / 4) :
    ellR 1 t = 1 ∧ ellR 2 t = 1 ∧ ellR 3 t = 4 * t - 2 ∧ ellR 4 t = 0 := by
  refine ⟨ellR_of_ge (by linarith), ellR_of_ge (by linarith), ?_, ellR_of_le (by linarith)⟩
  rw [ellR_of_mem (by linarith) (by linarith)]; ring

theorem cell4 {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t ≤ 1) :
    ellR 1 t = 1 ∧ ellR 2 t = 1 ∧ ellR 3 t = 1 ∧ ellR 4 t = 4 * t - 3 := by
  refine ⟨ellR_of_ge (by linarith), ellR_of_ge (by linarith), ellR_of_ge (by linarith), ?_⟩
  rw [ellR_of_mem (by linarith) (by linarith)]; ring

/-- The four ramps add up to `4 t` on `[0,1]`. -/
theorem ellR_sum {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ellR 1 t + ellR 2 t + ellR 3 t + ellR 4 t = 4 * t := by
  rcases le_total t (1 / 4) with ha | ha
  · obtain ⟨e1, e2, e3, e4⟩ := cell1 h0 ha; rw [e1, e2, e3, e4]; ring
  rcases le_total t (1 / 2) with hb | hb
  · obtain ⟨e1, e2, e3, e4⟩ := cell2 ha hb; rw [e1, e2, e3, e4]; ring
  rcases le_total t (3 / 4) with hc | hc
  · obtain ⟨e1, e2, e3, e4⟩ := cell3 hb hc; rw [e1, e2, e3, e4]; ring
  · obtain ⟨e1, e2, e3, e4⟩ := cell4 hc h1; rw [e1, e2, e3, e4]; ring

/-- The facts about the four ramps at one point of `[0,1]` used for the tail monotonicity. -/
theorem ramps {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ellR 2 t ≤ ellR 1 t ∧ ellR 3 t ≤ ellR 2 t ∧ ellR 4 t ≤ ellR 3 t ∧ 0 ≤ ellR 4 t ∧
      ellR 1 t + ellR 2 t + ellR 3 t + ellR 4 t = 4 * t := by
  refine ⟨?_, ?_, ?_, ellR_nonneg _ _, ellR_sum h0 h1⟩
  · simpa [one_add_one_eq_two] using ellR_succ_le 1 t
  · simpa [show (2 : ℝ) + 1 = 3 by norm_num] using ellR_succ_le 2 t
  · simpa [show (3 : ℝ) + 1 = 4 by norm_num] using ellR_succ_le 3 t

/-- `∫₀¹ ell k = 9/8 - k/4` for `1 ≤ k ≤ 4`. -/
theorem integral_ellR {k : ℝ} (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    ∫ t in (0 : ℝ)..1, ellR k t = 9 / 8 - k / 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (ellR k) volume a b :=
    fun a b => (continuous_ellR k).intervalIntegrable a b
  have ha : (0 : ℝ) ≤ (k - 1) / 4 := by linarith
  have hb : (k - 1) / 4 ≤ k / 4 := by linarith
  have hc : k / 4 ≤ 1 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((k - 1) / 4)) (hi ((k - 1) / 4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ((k - 1) / 4) (k / 4)) (hi (k / 4) 1)]
  have e1 : ∫ t in (0 : ℝ)..((k - 1) / 4), ellR k t = ∫ _ in (0 : ℝ)..((k - 1) / 4), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha] at ht
    exact ellR_of_le (by linarith [ht.2])
  have e2 : ∫ t in ((k - 1) / 4)..(k / 4), ellR k t =
      ∫ t in ((k - 1) / 4)..(k / 4), (4 * t - k + 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    exact ellR_of_mem (by linarith [ht.1]) (by linarith [ht.2])
  have e3 : ∫ t in (k / 4)..1, ellR k t = ∫ _ in (k / 4)..1, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc] at ht
    exact ellR_of_ge (by linarith [ht.1])
  have e4 : ∫ t in ((k - 1) / 4)..(k / 4), (4 * t - k + 1) = 1 / 8 := by
    have hd : ∀ t ∈ uIcc ((k - 1) / 4) (k / 4),
        HasDerivAt (fun t : ℝ => 2 * t ^ 2 - (k - 1) * t) (4 * t - k + 1) t := by
      intro t _
      have h := ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).sub ((hasDerivAt_id t).const_mul (k - 1))
      convert h using 1
      · funext y; simp
      · push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => 4 * t - k + 1).intervalIntegrable _ _)]
    ring
  rw [e1, e2, e3, e4]
  simp
  ring

/-! ## The checkerboard distribution functions -/

/-- The four ramps. -/
noncomputable def e : Fin 4 → I → ℝ := ![ell 1, ell 2, ell 3, ell 4]

theorem continuous_e (i : Fin 4) : Continuous (e i) := by
  fin_cases i <;> exact continuous_ell _

/-- The distribution function of the `4 × 4` checkerboard copula with cell masses `m`. -/
noncomputable def cb (m : Fin 4 → Fin 4 → ℝ) (u v : I) : ℝ := ∑ i, ∑ j, m i j * (e i u * e j v)

/-- The integrals of the four ramps. -/
noncomputable def a : Fin 4 → ℝ := ![7 / 8, 5 / 8, 3 / 8, 1 / 8]

theorem integral_e (i : Fin 4) : ∫ u : I, e i u = a i := by
  have h : ∀ k : ℝ, (∫ u : I, ell k u) = ∫ t in (0 : ℝ)..1, ellR k t :=
    fun k => Copula.integral_unitInterval (ellR k)
  fin_cases i <;> simp only [e, a, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    rw [h, integral_ellR (by norm_num) (by norm_num)] <;> norm_num

theorem integrable_of_continuous {f : I → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_cb_fst (m : Fin 4 → Fin 4 → ℝ) (v : I) :
    ∫ u : I, cb m u v = ∑ i, ∑ j, m i j * (a i * e j v) := by
  unfold cb
  have h1 : ∀ i, Integrable (fun u => ∑ j, m i j * (e i u * e j v)) := fun i =>
    integrable_of_continuous
      (continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_e i).mul continuous_const)))
  have h2 : ∀ i j, Integrable (fun u => m i j * (e i u * e j v)) := fun i j =>
    integrable_of_continuous (continuous_const.mul ((continuous_e i).mul continuous_const))
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => h2 i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_mul_const, integral_e]

theorem integral_cb (m : Fin 4 → Fin 4 → ℝ) :
    ∫ v : I, ∫ u : I, cb m u v = ∑ i, ∑ j, m i j * (a i * a j) := by
  simp_rw [integral_cb_fst]
  have h1 : ∀ i, Integrable (fun v => ∑ j, m i j * (a i * e j v)) := fun i =>
    integrable_of_continuous
      (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_const.mul (continuous_e j))))
  have h2 : ∀ i j, Integrable (fun v => m i j * (a i * e j v)) := fun i j =>
    integrable_of_continuous (continuous_const.mul (continuous_const.mul (continuous_e j)))
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => h2 i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_const_mul, integral_e]

theorem rho_cb (m : Fin 4 → Fin 4 → ℝ) : rho (cb m) = 12 * ∑ i, ∑ j, m i j * (a i * a j) - 3 := by
  unfold rho
  rw [integral_cb]

/-! ## The library's checkerboard copulas -/

/-- The uniform partition of `[0,1]` into four cells. -/
noncomputable def P4 : Copula.IntervalPartition 4 := Copula.IntervalPartition.uniform 4 (by norm_num)

theorem width_P4 (i : Fin 4) : P4.width i = 1 / 4 := by
  simp [P4]

theorem max_min_eq (x : ℝ) : max 0 (min 1 x) = min (max x 0) 1 := by
  rcases le_total x 0 with h | h
  · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, max_eq_right h, min_eq_left zero_le_one]
  · rcases le_total x 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, max_eq_left h, min_eq_left h']
    · rw [min_eq_left h', max_eq_right zero_le_one, max_eq_left h, min_eq_right h']

theorem coord_eq (i : Fin 4) (u : I) : (P4.coord i u : ℝ) = e i u := by
  simp only [Copula.IntervalPartition.coord, Set.coe_projIcc, width_P4, max_min_eq]
  fin_cases i <;> simp [P4, Copula.IntervalPartition.uniform, e, ell] <;> ring_nf

theorem cdf_checkerboard (A : Copula.CellMass P4 P4) (u v : I) :
    A.checkerboard.cdf ![u, v] = cb A.mass u v := by
  rw [Copula.CellMass.cdf_checkerboard]
  simp [cb, coord_eq]

theorem pair_preimage_Iic (u v : I) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → I) ≃ᵐ I × I) ⁻¹' (Set.Iic u ×ˢ Set.Iic v) =
      Set.Iic ![u, v] := by
  ext x
  simp [MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]

/-- The distribution function of a library copula is a copula of the article. -/
theorem copulas_cdf (K : Copula 2) : copulas (fun u v => K.cdf ![u, v]) := by
  let f : (Fin 2 → I) ≃ᵐ I × I := MeasurableEquiv.finTwoArrow
  refine ⟨⟨K.toMeasure.map f, inferInstance, fun u v => ?_⟩, fun u => ?_, fun v => ?_⟩
  · rw [Measure.map_apply f.measurable (measurableSet_Iic.prod measurableSet_Iic), pair_preimage_Iic]
    rfl
  · exact Copula.cdf_two_one_right K u
  · exact Copula.cdf_two_one_left K v

theorem copulas_cb (A : Copula.CellMass P4 P4) : copulas (cb A.mass) := by
  have h : cb A.mass = fun u v => A.checkerboard.cdf ![u, v] := by
    funext u v; rw [cdf_checkerboard]
  rw [h]
  exact copulas_cdf _

/-- A copula with the distribution function `cb A.mass` is the checkerboard copula of `A`. -/
theorem eq_checkerboard {C : Copula 2} (A : Copula.CellMass P4 P4)
    (h : ∀ u v : I, C.cdf ![u, v] = cb A.mass u v) : C = A.checkerboard :=
  Copula.ext_cdf_two fun u v => by rw [h, cdf_checkerboard]

/-! ## The cell masses of the examples -/

noncomputable def mI : Fin 4 → Fin 4 → ℝ :=
  ![![1/4, 0, 0, 0], ![0, 1/12, 1/6, 0], ![0, 1/6, 1/12, 0], ![0, 0, 0, 1/4]]

noncomputable def mII : Fin 4 → Fin 4 → ℝ :=
  ![![1/8, 0, 1/8, 0], ![1/8, 0, 1/8, 0], ![0, 1/8, 0, 1/8], ![0, 1/8, 0, 1/8]]

noncomputable def mIIt : Fin 4 → Fin 4 → ℝ :=
  ![![1/8, 1/8, 0, 0], ![0, 0, 1/8, 1/8], ![1/8, 1/8, 0, 0], ![0, 0, 1/8, 1/8]]

noncomputable def mIII : Fin 4 → Fin 4 → ℝ :=
  ![![1/8, 1/8, 0, 0], ![0, 0, 1/8, 1/8], ![1/16, 1/16, 1/16, 1/16], ![1/16, 1/16, 1/16, 1/16]]

noncomputable def mIV : Fin 4 → Fin 4 → ℝ :=
  ![![1/16, 1/16, 1/16, 1/16], ![1/16, 1/16, 1/16, 1/16], ![1/8, 1/8, 0, 0], ![0, 0, 1/8, 1/8]]

theorem CI_eq : CI = cb mI := by
  funext u v
  simp [cb, mI, e, Fin.sum_univ_four, CI]
  ring

theorem CII_eq : CII = cb mII := by
  funext u v
  simp [cb, mII, e, Fin.sum_univ_four, CII]
  ring

theorem CII25_eq : CII25 = cb mII := by
  funext u v
  simp [cb, mII, e, Fin.sum_univ_four, CII25]
  ring

theorem CII_swap (u v : I) : CII v u = cb mIIt u v := by
  simp [cb, mIIt, e, Fin.sum_univ_four, CII]
  ring

theorem CIII_eq : CIII = cb mIII := by
  funext u v
  simp [cb, mIII, e, Fin.sum_univ_four, CIII]
  ring

theorem CIV_eq : CIV = cb mIV := by
  funext u v
  simp [cb, mIV, e, Fin.sum_univ_four, CIV]
  ring

noncomputable def AI : Copula.CellMass P4 P4 where
  mass := mI
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mI]
  row_sum i := by fin_cases i <;> simp [mI, Fin.sum_univ_four, width_P4] <;> norm_num
  col_sum j := by fin_cases j <;> simp [mI, Fin.sum_univ_four, width_P4] <;> norm_num

noncomputable def AII : Copula.CellMass P4 P4 where
  mass := mII
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mII]
  row_sum i := by fin_cases i <;> simp [mII, Fin.sum_univ_four, width_P4] <;> norm_num
  col_sum j := by fin_cases j <;> simp [mII, Fin.sum_univ_four, width_P4] <;> norm_num

noncomputable def AIIt : Copula.CellMass P4 P4 where
  mass := mIIt
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mIIt]
  row_sum i := by fin_cases i <;> simp [mIIt, Fin.sum_univ_four, width_P4] <;> norm_num
  col_sum j := by fin_cases j <;> simp [mIIt, Fin.sum_univ_four, width_P4] <;> norm_num

noncomputable def AIII : Copula.CellMass P4 P4 where
  mass := mIII
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mIII]
  row_sum i := by fin_cases i <;> simp [mIII, Fin.sum_univ_four, width_P4] <;> norm_num
  col_sum j := by fin_cases j <;> simp [mIII, Fin.sum_univ_four, width_P4] <;> norm_num

noncomputable def AIV : Copula.CellMass P4 P4 where
  mass := mIV
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [mIV]
  row_sum i := by fin_cases i <;> simp [mIV, Fin.sum_univ_four, width_P4] <;> norm_num
  col_sum j := by fin_cases j <;> simp [mIV, Fin.sum_univ_four, width_P4] <;> norm_num

end Checkerboard

end Papers.Rockel2026XiTau
