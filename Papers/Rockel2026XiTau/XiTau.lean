import Papers.Rockel2026XiTau.XiTauKernel

/-! # Theorem 1.1 of `Rockel2026XiTau`: `ξ ≤ τ` under SI, `ξ ≤ -τ` under SD

The proof works directly with a regular conditional distribution `μ_u` of `V` given
`U = u`, with no approximation. Writing `E(s, u)` for the probability that independent
draws from `μ_s` and `μ_u` are discordant with `(s, u)`,
`P(discordant) = ∫∫ E(s, u) ds du`. For almost every `(s, u)` the pairwise bound
(`pairwise_bound`) applies to `μ_{min(s,u)}` and `μ_{max(s,u)}` (SI gives the stochastic
order, uniform marginals exclude common atoms), and integrating over `(s, u)` gives
`P(discordant) ≤ 3 ∫∫ h(1 - h)`, i.e. `τ ≥ 1 - 6 ∫∫ h(1 - h) = ξ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval

namespace Papers.Rockel2026XiTau

/-- Averaging a kernel integral over the conditioning coordinate gives Lebesgue measure,
because the second marginal of a copula is uniform. -/
theorem integral_integral_conditionalKernel (C : Copula 2) (g : I → ℝ) (hg : Measurable g)
    (M : ℝ) (hb : ∀ z, |g z| ≤ M) :
    (∫ u : I, ∫ z, g z ∂C.conditionalKernel u) = ∫ z : I, g z := by
  have hi : Integrable (fun p : I × I => g p.2) ((volume : Measure I) ⊗ₘ C.conditionalKernel) :=
    integrable_of_abs_le (hg.comp measurable_snd) M (fun p => hb p.2)
  rw [← Measure.integral_compProd hi]
  have hsnd : ((volume : Measure I) ⊗ₘ C.conditionalKernel).map Prod.snd = volume := by
    change ((volume : Measure I) ⊗ₘ C.conditionalKernel).snd = volume
    rw [Measure.snd_compProd, C.conditionalKernel_comp_volume]
  conv_rhs => rw [← hsnd]
  exact (integral_map measurable_snd.aemeasurable (hsnd ▸ hg.aestronglyMeasurable)).symm

/-- Bounds for the integral of a `[0,1]`-valued function against a probability measure. -/
theorem integral_mem_unit {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : |∫ x, f x ∂m| ≤ 1 := by
  have hi : Integrable f m := integrable_of_abs_le hf 1 (fun x => by
    rw [abs_of_nonneg (h0 x)]; exact h1 x)
  have hle := integral_mono hi (integrable_const 1) h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
  rw [abs_of_nonneg (integral_nonneg h0)]
  exact hle

/-- Main theorem, SI case. -/
theorem xi_le_tau_of_isSI (C : Copula 2) (hC : C.IsSI) : C.chatterjeeXi ≤ C.kendallTau := by
  set κ := C.conditionalKernel with hκ
  -- the dispersion integrand
  let φ : I → I → ℝ := fun s t => C.conditionalCDF s t * (1 - C.conditionalCDF s t)
  have hφ0 (s t : I) : 0 ≤ φ s t :=
    mul_nonneg (C.conditionalCDF_nonneg s t) (sub_nonneg.mpr (C.conditionalCDF_le_one s t))
  have hφ1 (s t : I) : φ s t ≤ 1 := by
    have := C.conditionalCDF_nonneg s t; have := C.conditionalCDF_le_one s t
    simp only [φ]; nlinarith
  have hφb (s t : I) : |φ s t| ≤ 1 := by rw [abs_of_nonneg (hφ0 s t)]; exact hφ1 s t
  have hhm : Measurable (fun p : I × I => C.conditionalCDF p.1 p.2) :=
    C.measurable_conditionalCDF.comp measurable_swap
  have hφm : Measurable (Function.uncurry φ) := hhm.mul (measurable_const.sub hhm)
  -- the two kernel-averaged dispersions
  let Φ1 : I × I → ℝ := fun r => ∫ z, φ r.1 z ∂κ r.2
  let Φ2 : I × I → ℝ := fun r => ∫ z, φ r.2 z ∂κ r.1
  have hΦ1m : Measurable Φ1 := by
    have h := StronglyMeasurable.integral_kernel_prod_right
      (κ := κ.comap Prod.snd measurable_snd) (f := fun (r : I × I) (z : I) => φ r.1 z)
      (hφm.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
    exact h.measurable
  have hΦ2m : Measurable Φ2 := by
    have h := StronglyMeasurable.integral_kernel_prod_right
      (κ := κ.comap Prod.fst measurable_fst) (f := fun (r : I × I) (z : I) => φ r.2 z)
      (hφm.comp (measurable_fst.snd.prodMk measurable_snd)).stronglyMeasurable
    exact h.measurable
  have iΦ1 : Integrable Φ1 ((volume : Measure I).prod (volume : Measure I)) := integrable_of_abs_le hΦ1m 1
    fun r => integral_mem_unit _ (hφm.comp (measurable_const.prodMk measurable_id))
      (hφ0 r.1) (hφ1 r.1)
  have iΦ2 : Integrable Φ2 ((volume : Measure I).prod (volume : Measure I)) := integrable_of_abs_le hΦ2m 1
    fun r => integral_mem_unit _ (hφm.comp (measurable_const.prodMk measurable_id))
      (hφ0 r.2) (hφ1 r.2)
  -- the pairwise discordance probabilities
  let S : Set ((I × I) × (I × I)) := {x | ((x.1.1 : ℝ) - x.1.2) * ((x.2.1 : ℝ) - x.2.2) < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  let E : I × I → ℝ := fun r => (pairKernel C r).real
    {q : I × I | ((r.1 : ℝ) - r.2) * ((q.1 : ℝ) - q.2) < 0}
  have hEm : Measurable E :=
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := pairKernel C) hS).ennreal_toReal
  have iE : Integrable E ((volume : Measure I).prod (volume : Measure I)) := integrable_of_abs_le hEm 1
    fun r => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  -- the pointwise bound
  obtain ⟨good, hgood, hmono⟩ := exists_good_of_isSI C hC
  have g1 : ∀ᵐ r ∂((volume : Measure I).prod (volume : Measure I)), good r.1 :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have g2 : ∀ᵐ r ∂((volume : Measure I).prod (volume : Measure I)), good r.2 :=
    Measure.quasiMeasurePreserving_snd.ae hgood
  have hne : ∀ᵐ r ∂((volume : Measure I).prod (volume : Measure I)), r.1 ≠ r.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun r : I × I => r.1 ≠ r.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (Eventually.of_forall fun x => ?_)
    have h : ∀ᵐ y : I, y ≠ x := by simp [ae_iff]
    exact h.mono fun y hy h' => hy h'.symm
  have hpt : ∀ᵐ r ∂((volume : Measure I).prod (volume : Measure I)), E r ≤ 3 / 2 * (Φ1 r + Φ2 r) := by
    filter_upwards [g1, g2, hne, ae_pairKernel_diag C] with r h1 h2 hne hd
    rw [pairKernel_apply] at hd
    obtain ⟨hat1, hat2⟩ := ae_atom_of_diag _ _ hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : (r.1 : ℝ) < r.2 := hlt
      have hset : {q : I × I | ((r.1 : ℝ) - r.2) * ((q.1 : ℝ) - q.2) < 0} =
          {q : I × I | q.2 < q.1} := by
        ext q
        simp only [mem_ofPred_eq]
        constructor
        · intro h
          have : 0 < (q.1 : ℝ) - q.2 := by nlinarith
          exact show (q.2 : ℝ) < q.1 by linarith
        · intro h
          have h' : (q.2 : ℝ) < q.1 := h
          nlinarith
      have hE : E r = ∫ x, (κ r.2).real (Iio x) ∂κ r.1 := by
        simp only [E]
        rw [pairKernel_apply, hset, prod_real_snd_lt]
      have hb := pairwise_bound (κ r.1) (κ r.2) (hmono r.1 r.2 h1 h2 hlt.le) hat1
      rw [hE]
      exact hb
    · have hgt' : (r.2 : ℝ) < r.1 := hgt
      have hset : {q : I × I | ((r.1 : ℝ) - r.2) * ((q.1 : ℝ) - q.2) < 0} =
          {q : I × I | q.1 < q.2} := by
        ext q
        simp only [mem_ofPred_eq]
        constructor
        · intro h
          have : (q.1 : ℝ) - q.2 < 0 := by nlinarith
          exact show (q.1 : ℝ) < q.2 by linarith
        · intro h
          have h' : (q.1 : ℝ) < q.2 := h
          nlinarith
      have hE : E r = ∫ z, (κ r.1).real (Iio z) ∂κ r.2 := by
        simp only [E]
        rw [pairKernel_apply, hset, prod_real_fst_lt]
      have hb := pairwise_bound (κ r.2) (κ r.1) (hmono r.2 r.1 h2 h1 hgt.le) hat2
      rw [hE]
      have he : 3 / 2 * (Φ1 r + Φ2 r) = 3 / 2 * ((∫ z, (κ r.2).real (Iic z) *
          (1 - (κ r.2).real (Iic z)) ∂κ r.1) +
          ∫ x, (κ r.1).real (Iic x) * (1 - (κ r.1).real (Iic x)) ∂κ r.2) := by
        simp only [Φ1, Φ2, φ, Copula.conditionalCDF, κ]
        ring
      rw [he]
      exact hb
  -- integrate
  have hdisc := discordant_eq_integral C
  have iΦ12 : Integrable (fun r => Φ1 r + Φ2 r) ((volume : Measure I).prod (volume : Measure I)) :=
    iΦ1.add iΦ2
  have hint := integral_mono_ae iE (iΦ12.const_mul (3 / 2)) hpt
  rw [integral_const_mul, integral_add iΦ1 iΦ2] at hint
  let J : ℝ := ∫ s : I, ∫ t : I, φ s t
  have hJ1 : (∫ r, Φ1 r ∂((volume : Measure I).prod (volume : Measure I))) = J := by
    rw [integral_prod _ iΦ1]
    exact integral_congr_ae (Eventually.of_forall fun s =>
      integral_integral_conditionalKernel C (φ s)
        (hφm.comp (measurable_const.prodMk measurable_id)) 1 (hφb s))
  have hJ2 : (∫ r, Φ2 r ∂((volume : Measure I).prod (volume : Measure I))) = J := by
    rw [integral_prod_symm _ iΦ2]
    exact integral_congr_ae (Eventually.of_forall fun u =>
      integral_integral_conditionalKernel C (φ u)
        (hφm.comp (measurable_const.prodMk measurable_id)) 1 (hφb u))
  have hJ : J = 1 / 2 - ∫ t : I, ∫ u : I, C.conditionalCDF u t ^ 2 := by
    have iφ : Integrable (Function.uncurry φ) ((volume : Measure I).prod (volume : Measure I)) :=
      integrable_of_abs_le hφm 1 fun p => hφb p.1 p.2
    simp only [J]
    rw [integral_integral_swap iφ]
    have hin (t : I) : (∫ s : I, φ s t) = (t : ℝ) - ∫ u : I, C.conditionalCDF u t ^ 2 := by
      have he : (fun s : I => φ s t) =
          fun s => C.conditionalCDF s t - C.conditionalCDF s t ^ 2 := by
        funext s; simp only [φ]; ring
      rw [he, integral_sub (C.integrable_conditionalCDF t) (C.integrable_conditionalCDF_sq t),
        C.integral_conditionalCDF]
    simp_rw [hin]
    rw [integral_sub (ProbabilityTheory.Copula.integrable_continuous_unit volume
      continuous_subtype_val) C.integrable_integral_conditionalCDF_sq,
      ProbabilityTheory.Copula.integral_unit_id]
  have htau : C.kendallTau = 1 - 2 * (C.toMeasure.prod C.toMeasure).real
      Copula.discordantPairs := by
    have h1 := Copula.kendallTau_eq_concordant_sub_discordant C
    have h2 := Copula.measureReal_concordant_add_discordant C C
    linarith
  have hxi : C.chatterjeeXi = 6 * (∫ t : I, ∫ u : I, C.conditionalCDF u t ^ 2) - 2 := rfl
  rw [hJ1, hJ2] at hint
  rw [htau, hxi, hdisc]
  linarith

/-- Main theorem, SD case, by reflecting the second coordinate. -/
theorem xi_le_neg_tau_of_isSD (C : Copula 2) (hC : C.IsSD) :
    C.chatterjeeXi ≤ -C.kendallTau := by
  have h := xi_le_tau_of_isSI (C.reflect {1}) ((Copula.isSI_reflect_second_iff C).mpr hC)
  rwa [Copula.RankRegion.XiBlest.Support.xi_reflect_second,
    Copula.kendallTau_reflect_second] at h

end Papers.Rockel2026XiTau
