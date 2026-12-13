import Papers.Rockel2026XiTau.XiTauEta

/-! # The pairwise order-violation bound (generalizing Theorem 3.1 of `Rockel2026XiTau`)

For laws `μ, ν` on `[0,1]` with `ν(-∞, x) ≤ μ(-∞, x)` for all `x` and such that `μ`-almost
no point is an atom of `ν`,
`∫ ν(-∞, x) dμ(x) ≤ 3/2 (∫ F(1-F) dν + ∫ G(1-G) dμ)` where `F, G` are the distribution
functions of `μ, ν`. The left side is `P(X > Z)` for independent `X ~ μ`, `Z ~ ν`.

The proof uses the quantile transform `Q` of `μ` and `η(w) = ν(-∞, Q(w))`, and reduces to
`eta_integral_le`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval

namespace Papers.Rockel2026XiTau

/-- Layer-cake identity for `c(1-c)`. -/
theorem mul_one_sub_eq_integral (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (1 - c) = ∫ w : I, if (w : ℝ) ≤ c then 1 - 2 * (w : ℝ) else 0 := by
  have hae : (fun w : I => if (w : ℝ) ≤ c then 1 - 2 * (w : ℝ) else 0) =ᵐ[volume]
      fun w : I => if 0 < (w : ℝ) ∧ (w : ℝ) ≤ c then 1 + (-2) * (w : ℝ) else 0 := by
    have h0 : ∀ᵐ w : I, w ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with w hw
    have hw' : 0 < (w : ℝ) := lt_of_le_of_ne w.property.1
      (fun h => hw (Subtype.ext h.symm))
    split_ifs with hA hB hB
    · ring
    · exact absurd ⟨hw', hA⟩ hB
    · exact absurd hB.2 hA
    · rfl
  rw [integral_congr_ae hae, integral_unit_affine_Ioc 0 c 1 (-2) le_rfl hc0 hc1]
  ring

theorem measurable_measureReal_Iio (ν : Measure I) [IsFiniteMeasure ν] :
    Measurable (fun x : I => ν.real (Iio x)) :=
  Monotone.measurable fun _ _ hab => measureReal_mono (Iio_subset_Iio hab)

theorem measurable_measureReal_Iic (ν : Measure I) [IsFiniteMeasure ν] :
    Measurable (fun x : I => ν.real (Iic x)) :=
  Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)

/-- The pairwise bound. -/
theorem pairwise_bound (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hle : ∀ x, ν (Iio x) ≤ μ (Iio x)) (hatom : ∀ᵐ x ∂μ, ν {x} = 0) :
    (∫ x, ν.real (Iio x) ∂μ) ≤
      3 / 2 * ((∫ z, μ.real (Iic z) * (1 - μ.real (Iic z)) ∂ν) +
        ∫ x, ν.real (Iic x) * (1 - ν.real (Iic x)) ∂μ) := by
  set Q := unitQuantile μ with hQdef
  have hQm : Measurable Q := measurable_unitQuantile μ
  have hQmap : volume.map Q = μ := map_unitQuantile μ
  set η : I → ℝ := fun w => ν.real (Iio (Q w)) with hηdef
  have hηm : Measurable η := (measurable_measureReal_Iio ν).comp hQm
  have hmono : Monotone η := fun a b hab =>
    measureReal_mono (Iio_subset_Iio (monotone_unitQuantile μ hab))
  have h0 (w : I) : 0 ≤ η w := measureReal_nonneg
  have h1 (w : I) : η w ≤ (w : ℝ) := by
    have hμ : μ (Iio (Q w)) ≤ ENNReal.ofReal (w : ℝ) := by
      rw [← hQmap, Measure.map_apply hQm measurableSet_Iio, ← unitInterval.volume_Iio]
      apply measure_mono
      intro w' hw'
      simp only [mem_preimage, mem_Iio] at hw' ⊢
      by_contra h
      exact (not_le.mpr hw') (monotone_unitQuantile μ (not_lt.mp h))
    have h := (hle (Q w)).trans hμ
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal w.property.1] at this
  have hb (w : I) : |η w| ≤ 1 := by
    rw [abs_of_nonneg (h0 w)]; exact measureReal_le_one
  have hη := eta_integral_le η hmono h0 h1
  -- integrals against `μ` become integrals against Lebesgue measure
  have hpush (f : I → ℝ) (hf : Measurable f) : (∫ x, f x ∂μ) = ∫ w, f (Q w) := by
    conv_lhs => rw [← hQmap]
    exact integral_map hQm.aemeasurable hf.aestronglyMeasurable
  have hP : (∫ x, ν.real (Iio x) ∂μ) = ∫ w, η w := hpush _ (measurable_measureReal_Iio ν)
  have hB : (∫ x, ν.real (Iic x) * (1 - ν.real (Iic x)) ∂μ) = ∫ w, η w * (1 - η w) := by
    have he : (fun x => ν.real (Iic x) * (1 - ν.real (Iic x))) =ᵐ[μ]
        fun x => ν.real (Iio x) * (1 - ν.real (Iio x)) := by
      filter_upwards [hatom] with x hx
      have hu : Iic x = Iio x ∪ {x} := Iio_union_right.symm
      have hd : Disjoint (Iio x) {x} := by
        rw [disjoint_singleton_right]
        exact lt_irrefl x
      have hx' : ν.real {x} = 0 := by simp [Measure.real, hx]
      have hr : ν.real (Iic x) = ν.real (Iio x) := by
        rw [hu, measureReal_union hd (measurableSet_singleton x), hx', add_zero]
      rw [hr]
    rw [integral_congr_ae he]
    exact hpush _ ((measurable_measureReal_Iio ν).mul (measurable_const.sub
      (measurable_measureReal_Iio ν)))
  -- the layer-cake computation of the first dispersion term
  have hA : (∫ z, μ.real (Iic z) * (1 - μ.real (Iic z)) ∂ν) =
      2 * (∫ w : I, (w : ℝ) * η w) - ∫ w : I, η w := by
    let φ : I → I → ℝ := fun z w => if Q w ≤ z then 1 - 2 * (w : ℝ) else 0
    have hφ (z : I) : μ.real (Iic z) * (1 - μ.real (Iic z)) = ∫ w : I, φ z w := by
      rw [mul_one_sub_eq_integral _ measureReal_nonneg measureReal_le_one]
      congr 1
      funext w
      simp only [φ, hQdef, unitQuantile_le_iff]
    have hφm : Measurable (Function.uncurry φ) := by
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact measurableSet_le (hQm.comp measurable_snd) measurable_fst
    have hφi : Integrable (Function.uncurry φ) (ν.prod volume) := by
      refine integrable_of_abs_le hφm 1 (fun p => ?_)
      simp only [Function.uncurry, φ]
      split_ifs
      · have := p.2.property
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · simp
    have hin (w : I) : (∫ z, φ z w ∂ν) = (1 - 2 * (w : ℝ)) * (1 - η w) := by
      have he : (fun z => φ z w) = (Ici (Q w)).indicator (fun _ => 1 - 2 * (w : ℝ)) := by
        funext z
        simp only [φ, indicator, mem_Ici]
      rw [he, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
        ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
      ring
    simp_rw [hφ]
    rw [integral_integral_swap hφi]
    simp_rw [hin]
    have iη : Integrable η := integrable_of_abs_le hηm 1 hb
    have iwη : Integrable (fun w : I => (w : ℝ) * η w) := integrable_of_abs_le
      (measurable_subtype_coe.mul hηm) 1 (fun w => by
        rw [abs_mul, abs_of_nonneg w.property.1]
        nlinarith [hb w, w.property.1, w.property.2, abs_nonneg (η w)])
    have il : Integrable (fun w : I => 1 - 2 * (w : ℝ)) :=
      ProbabilityTheory.Copula.integrable_continuous_unit volume (by fun_prop)
    have i2 : Integrable (fun w : I => 2 * ((w : ℝ) * η w)) := iwη.const_mul 2
    have i3 : Integrable (fun w : I => 1 - 2 * (w : ℝ) - η w) := il.sub iη
    have he : (fun w : I => (1 - 2 * (w : ℝ)) * (1 - η w)) =
        fun w : I => (1 - 2 * (w : ℝ) - η w) + 2 * ((w : ℝ) * η w) := by
      funext w; ring
    rw [he, integral_add i3 i2, integral_sub il iη, integral_sub (integrable_const 1)
      ((ProbabilityTheory.Copula.integrable_continuous_unit volume continuous_subtype_val).const_mul 2),
      integral_const_mul, integral_const_mul, ProbabilityTheory.Copula.integral_unit_id]
    simp
    ring
  have hB' : (∫ w : I, η w * (1 - η w)) = (∫ w : I, η w) - ∫ w : I, η w ^ 2 := by
    have iη : Integrable η := integrable_of_abs_le hηm 1 hb
    have iη2 : Integrable (fun w : I => η w ^ 2) := integrable_of_abs_le (hηm.pow_const 2) 1
      (fun w => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h0 w, (h1 w).trans w.property.2])
    rw [← integral_sub iη iη2]
    congr 1
    funext w
    ring
  rw [hP, hA, hB, hB']
  linarith

end Papers.Rockel2026XiTau
