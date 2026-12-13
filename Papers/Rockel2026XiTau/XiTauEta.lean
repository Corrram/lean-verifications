import Copula

/-! # Lemma 3.2 of `Rockel2026XiTau`: monotone maps below the identity

For a nondecreasing `η : [0,1] → ℝ` with `0 ≤ η(w) ≤ w`,
`∫ η ≤ 3 ∫ w η(w) dw - (3/2) ∫ η²`, which is equivalent to
`∫ (w - η)² ≤ (2/3) ∫ (w - η)`.

The proof is by Fubini on the region `R = {(t, y) : η(t) < y ≤ t}`: the integral of
`1 + y - 2t` over `R` is nonnegative because each horizontal section of `R` is an
initial segment `[y, a)` of `[y, 1]`, on which the integral equals `(a - y)(1 - a) ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval

namespace Papers.Rockel2026XiTau

/-- A bounded measurable real function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (M : ℝ) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

/-- Integral of an affine function over a subinterval `(p, q]` of the unit interval. -/
theorem integral_unit_affine_Ioc (p q c d : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∫ u : I, if p < (u : ℝ) ∧ (u : ℝ) ≤ q then c + d * (u : ℝ) else 0) =
      c * (q - p) + d * (q ^ 2 - p ^ 2) / 2 := by
  have h := Copula.integral_unitInterval (fun r => if p < r ∧ r ≤ q then c + d * r else 0)
  beta_reduce at h
  rw [h, intervalIntegral.integral_of_le zero_le_one]
  have he : (fun r : ℝ => if p < r ∧ r ≤ q then c + d * r else 0) =
      (Ioc p q).indicator (fun r => c + d * r) := by
    funext r
    simp only [indicator, mem_Ioc]
  rw [he, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right hp,
    min_eq_right hq, ← intervalIntegral.integral_of_le hpq,
    intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul d),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- The `y`-sections of the region: integrating `1 + y - 2t` over `(η(t), t]`. -/
theorem integral_section_y (e t : ℝ) (he : 0 ≤ e) (het : e ≤ t) (ht : t ≤ 1) :
    (∫ y : I, if e < (y : ℝ) ∧ (y : ℝ) ≤ t then 1 + (y : ℝ) - 2 * t else 0) =
      (1 - 2 * t) * (t - e) + (t ^ 2 - e ^ 2) / 2 := by
  have h := integral_unit_affine_Ioc e t (1 - 2 * t) 1 he het ht
  have hc : (fun y : I => if e < (y : ℝ) ∧ (y : ℝ) ≤ t then 1 + (y : ℝ) - 2 * t else 0) =
      fun y : I => if e < (y : ℝ) ∧ (y : ℝ) ≤ t then (1 - 2 * t) + 1 * (y : ℝ) else 0 := by
    funext y
    split_ifs <;> ring
  rw [hc, h]
  ring

/-- The `t`-sections of the region have nonnegative integral of `1 + y - 2t`. -/
theorem integral_section_t_nonneg (η : I → ℝ) (hm : Monotone η) (y : I) :
    0 ≤ ∫ t : I, if η t < (y : ℝ) ∧ (y : ℝ) ≤ (t : ℝ) then 1 + (y : ℝ) - 2 * (t : ℝ) else 0 := by
  classical
  let S : Set I := {t | η t < (y : ℝ) ∧ (y : ℝ) ≤ (t : ℝ)}
  let a : I := sSup (insert y S)
  have hya : y ≤ a := le_sSup (mem_insert y S)
  have hya' : (y : ℝ) ≤ (a : ℝ) := hya
  have ha1 : (a : ℝ) ≤ 1 := a.property.2
  have hae : (fun t : I => if η t < (y : ℝ) ∧ (y : ℝ) ≤ (t : ℝ) then
        1 + (y : ℝ) - 2 * (t : ℝ) else 0) =ᵐ[volume]
      fun t : I => if (y : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (a : ℝ) then
        (1 + (y : ℝ)) + (-2) * (t : ℝ) else 0 := by
    have h1 : ∀ᵐ t : I, t ≠ a := by simp [ae_iff]
    have h2 : ∀ᵐ t : I, t ≠ y := by simp [ae_iff]
    filter_upwards [h1, h2] with t hta hty
    have hiff : (η t < (y : ℝ) ∧ (y : ℝ) ≤ (t : ℝ)) ↔
        ((y : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (a : ℝ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h2 (fun h => hty (Subtype.ext h).symm), ?_⟩
        exact (le_sSup (mem_insert_of_mem y ⟨h1, h2⟩) : t ≤ a)
      · rintro ⟨h1, h2⟩
        have hlt : t < a := lt_of_le_of_ne (show t ≤ a from h2) hta
        obtain ⟨s, hs, hts⟩ := lt_sSup_iff.mp hlt
        rcases hs with rfl | hs
        · exact absurd h1 (not_lt.mpr (le_of_lt (show (t : ℝ) < (s : ℝ) from hts)))
        · exact ⟨(hm (le_of_lt hts)).trans_lt hs.1, h1.le⟩
    split_ifs with hA hB hB
    · ring
    · exact absurd (hiff.mp hA) hB
    · exact absurd (hiff.mpr hB) hA
    · rfl
  rw [integral_congr_ae hae, integral_unit_affine_Ioc _ _ _ _ y.property.1 hya' ha1]
  nlinarith

/-- Lemma 3.2 of the article, in the form used for the pairwise bound. -/
theorem eta_integral_le (η : I → ℝ) (hm : Monotone η) (h0 : ∀ w, 0 ≤ η w)
    (h1 : ∀ w, η w ≤ (w : ℝ)) :
    (∫ w : I, η w) ≤ 3 * (∫ w : I, (w : ℝ) * η w) - 3 / 2 * (∫ w : I, η w ^ 2) := by
  have hηm : Measurable η := hm.measurable
  have hb (w : I) : |η w| ≤ 1 := by
    rw [abs_of_nonneg (h0 w)]; exact (h1 w).trans w.property.2
  -- the region integrand
  let g : I → I → ℝ := fun t y =>
    if η t < (y : ℝ) ∧ (y : ℝ) ≤ (t : ℝ) then 1 + (y : ℝ) - 2 * (t : ℝ) else 0
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt (hηm.comp measurable_fst) (measurable_subtype_coe.comp measurable_snd)).inter
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
        (measurable_subtype_coe.comp measurable_fst))
  have hgi : Integrable (Function.uncurry g) ((volume : Measure I).prod volume) := by
    refine integrable_of_abs_le hgm 3 (fun p => ?_)
    simp only [Function.uncurry, g]
    split_ifs
    · have ha := p.1.property; have hb := p.2.property
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · simp
  have hswap := integral_integral_swap hgi
  have hR : 0 ≤ ∫ t : I, ∫ y : I, g t y := by
    rw [hswap]
    exact integral_nonneg fun y => integral_section_t_nonneg η hm y
  have hX : (fun t : I => ∫ y : I, g t y) = fun t : I =>
      (1 - 2 * (t : ℝ)) * ((t : ℝ) - η t) + ((t : ℝ) ^ 2 - η t ^ 2) / 2 := by
    funext t
    exact integral_section_y (η t) t (h0 t) (h1 t) t.property.2
  rw [hX] at hR
  have hc : Continuous (fun w : I => (w : ℝ)) := continuous_subtype_val
  have iη : Integrable η := integrable_of_abs_le hηm 1 hb
  have iη2 : Integrable (fun w : I => η w ^ 2) := integrable_of_abs_le (hηm.pow_const 2) 1
    (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h0 w, (h1 w).trans w.property.2])
  have iwη : Integrable (fun w : I => (w : ℝ) * η w) := integrable_of_abs_le
    (measurable_subtype_coe.mul hηm) 1 (fun w => by
      rw [abs_mul, abs_of_nonneg w.property.1]
      nlinarith [hb w, w.property.1, w.property.2, abs_nonneg (η w)])
  have iX : Integrable (fun t : I =>
      (1 - 2 * (t : ℝ)) * ((t : ℝ) - η t) + ((t : ℝ) ^ 2 - η t ^ 2) / 2) := by
    rw [← hX]
    exact hgi.integral_prod_left
  have iP : Integrable (fun t : I => η t * ((t : ℝ) - η t)) :=
    (iwη.sub iη2).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have iQ : Integrable (fun t : I => 3 / 2 * (t : ℝ) ^ 2 - (t : ℝ)) :=
    Copula.integrable_continuous_unit volume (by fun_prop)
  have hP : 0 ≤ ∫ t : I, η t * ((t : ℝ) - η t) :=
    integral_nonneg fun t => mul_nonneg (h0 t) (sub_nonneg.mpr (h1 t))
  have hQ : (∫ t : I, 3 / 2 * (t : ℝ) ^ 2 - (t : ℝ)) = 0 := by
    rw [integral_sub (Copula.integrable_continuous_unit volume (by fun_prop))
      (Copula.integrable_continuous_unit volume hc), integral_const_mul,
      Copula.integral_unit_pow, Copula.integral_unit_id]
    norm_num
  have hsum : (∫ t : I, 3 * ((t : ℝ) * η t) - 3 / 2 * η t ^ 2 - η t) =
      (∫ t : I, η t * ((t : ℝ) - η t)) +
        (∫ t : I, (1 - 2 * (t : ℝ)) * ((t : ℝ) - η t) + ((t : ℝ) ^ 2 - η t ^ 2) / 2) +
        (∫ t : I, 3 / 2 * (t : ℝ) ^ 2 - (t : ℝ)) := by
    have iPX : Integrable (fun t : I => η t * ((t : ℝ) - η t) +
        ((1 - 2 * (t : ℝ)) * ((t : ℝ) - η t) + ((t : ℝ) ^ 2 - η t ^ 2) / 2)) := iP.add iX
    rw [← integral_add iP iX, ← integral_add iPX iQ]
    congr 1
    funext t
    ring
  have hsplit : (∫ t : I, 3 * ((t : ℝ) * η t) - 3 / 2 * η t ^ 2 - η t) =
      3 * (∫ w : I, (w : ℝ) * η w) - 3 / 2 * (∫ w : I, η w ^ 2) - ∫ w : I, η w := by
    have i3 : Integrable (fun t : I => 3 * ((t : ℝ) * η t)) := iwη.const_mul 3
    have i4 : Integrable (fun t : I => 3 / 2 * η t ^ 2) := iη2.const_mul (3 / 2)
    have i5 : Integrable (fun t : I => 3 * ((t : ℝ) * η t) - 3 / 2 * η t ^ 2) := i3.sub i4
    rw [integral_sub i5 iη, integral_sub i3 i4, integral_const_mul, integral_const_mul]
  linarith

end Papers.Rockel2026XiTau
