import Papers.Rockel2026XiTau.Source.Article
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The pairwise order-violation bound (Lemma 3.2 and Theorem 3.1)

`claim9_holds`: for nondecreasing `η` with `0 ≤ η(t) ≤ t`,
`∫ (t - η t)² ≤ 2/3 ∫ (t - η t)`.

Proof: with `δ = t - η`, the kernel `K(t,u) = (t - η u) 1[η u ≤ t ≤ u]` has
`∫ K(·,u) = δ(u)²/2` and, since `η` is nondecreasing, `∫ K(t,·) ≤ δ(t)(1 - t)`.
By Fubini `∫ δ²/2 ≤ ∫ δ(1-t)`, and `δ² + δ(1-t) = δ(1-η) ≤ δ`.

`claim8_holds`: the law of an observation is `(vol.map F⁻¹) ⊗ μ_G`, and the three
quantities become `∫ η`, `∫ (2t-1) η` and `∫ η(1-η)` with `η = G ∘ F⁻¹`. -/

open MeasureTheory Set
open scoped unitInterval

namespace Papers.Rockel2026XiTau

/-- An integral over `[0,1]` is the interval integral. -/
theorem integral_unitInterval (f : ℝ → ℝ) : ∫ t : I, f t = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

/-- The integral over `[0,1]` of a function restricted to `[a,b] ⊆ [0,1]`. -/
theorem integral_unitInterval_indicator (f : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : ∫ t : I, (Icc a b).indicator f t = ∫ t in a..b, f t := by
  rw [integral_unitInterval, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Icc_subset_Icc ha hb), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

theorem integrable_bdd {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  Leanify.UnitSquare.integrable_of_bounded hf 1 h

theorem claim9_holds : Papers.Rockel2026XiTau.Source.claim9 := by
  intro η ⟨hmono, hb⟩
  have hη0 : ∀ t : I, 0 ≤ η t := fun t => by
    have := (hb t ⟨t.2.1, t.2.2⟩).1
    rwa [Set.projIcc_val] at this
  have hηt : ∀ t : I, η t ≤ t := fun t => by
    have := (hb t ⟨t.2.1, t.2.2⟩).2
    rwa [Set.projIcc_val] at this
  have hm : Measurable η := Monotone.measurable (fun x y h => hmono x y h)
  -- the kernel
  set K : I → I → ℝ := fun t u => if η u ≤ t ∧ (t : ℝ) ≤ u then (t : ℝ) - η u else 0 with hK
  have hKm : Measurable (Function.uncurry K) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le (hm.comp measurable_snd) (measurable_subtype_coe.comp measurable_fst)).inter
        (measurableSet_le (measurable_subtype_coe.comp measurable_fst)
          (measurable_subtype_coe.comp measurable_snd))
    · exact (measurable_subtype_coe.comp measurable_fst).sub (hm.comp measurable_snd)
  have hKb : ∀ t u : I, |K t u| ≤ 1 := fun t u => by
    simp only [hK]
    split_ifs with h
    · have := hη0 u; have := t.2.2; rw [abs_le]; constructor <;> linarith [h.1]
    · simp
  have hKi : Integrable (Function.uncurry K) ((volume : Measure I).prod volume) :=
    integrable_bdd hKm (fun p => hKb p.1 p.2)
  -- integrating in `t`
  have h1 : ∀ u : I, ∫ t : I, K t u = ((u : ℝ) - η u) ^ 2 / 2 := fun u => by
    have e : (fun t : I => K t u) = fun t : I => (Icc (η u) u).indicator (fun s => s - η u) t := by
      funext t
      simp only [hK, Set.indicator_apply, Set.mem_Icc]
    rw [e, integral_unitInterval_indicator _ (hη0 u) (hηt u) u.2.2]
    simp only [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- integrating in `u`
  have h2 : ∀ t : I, ∫ u : I, K t u ≤ ((t : ℝ) - η t) * (1 - t) := fun t => by
    have e : ∫ u : I, (Icc (t : ℝ) 1).indicator (fun _ => (t : ℝ) - η t) u
        = ((t : ℝ) - η t) * (1 - t) := by
      rw [integral_unitInterval_indicator _ t.2.1 t.2.2 le_rfl]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono (integrable_bdd (hKm.comp measurable_prodMk_left) (fun u => hKb t u))
      (integrable_bdd ((Measurable.indicator measurable_const measurableSet_Icc).comp
        measurable_subtype_coe) (fun u => ?_)) (fun u => ?_)
    · simp only [Set.indicator_apply]
      split_ifs
      · have := hη0 t; have := hηt t; have := t.2.2; rw [abs_le]; constructor <;> linarith
      · simp
    · simp only [hK, Set.indicator_apply, Set.mem_Icc]
      split_ifs with hA hB hB
      · have := hmono t u hA.2; linarith
      · exact absurd ⟨hA.2, u.2.2⟩ hB
      · linarith [hηt t]
      · exact le_rfl
  have hsw := integral_integral_swap hKi
  
  -- integrability of the pieces
  have hd : Measurable fun t : I => (t : ℝ) - η t := measurable_subtype_coe.sub hm
  have hdb : ∀ t : I, 0 ≤ (t : ℝ) - η t ∧ (t : ℝ) - η t ≤ 1 := fun t =>
    ⟨by linarith [hηt t], by linarith [hη0 t, t.2.2]⟩
  have iA : Integrable (fun t : I => ((t : ℝ) - η t) ^ 2) := integrable_bdd (hd.pow_const 2)
    (fun t => by
      have := hdb t; rw [abs_le]; constructor <;> nlinarith)
  have iB : Integrable (fun t : I => (t : ℝ) - η t) := integrable_bdd hd
    (fun t => by have := hdb t; rw [abs_le]; constructor <;> linarith)
  have iC : Integrable (fun t : I => ((t : ℝ) - η t) * (1 - t)) := integrable_bdd
    (hd.mul (measurable_const.sub measurable_subtype_coe))
    (fun t => by
      have := hdb t; have := t.2.1; have := t.2.2; rw [abs_le]; constructor <;> nlinarith)
  have hAC : ∫ t : I, ((t : ℝ) - η t) ^ 2 / 2 ≤ ∫ t : I, ((t : ℝ) - η t) * (1 - t) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall h1), ← hsw]
    exact integral_mono hKi.integral_prod_left iC h2
  have hsum : ∫ t : I, (((t : ℝ) - η t) ^ 2 + ((t : ℝ) - η t) * (1 - t))
      ≤ ∫ t : I, ((t : ℝ) - η t) := by
    refine integral_mono (iA.add iC) iB (fun t => ?_)
    have := hdb t; have := hη0 t
    show ((t : ℝ) - η t) ^ 2 + ((t : ℝ) - η t) * (1 - t) ≤ (t : ℝ) - η t
    nlinarith
  rw [integral_add iA iC] at hsum
  rw [integral_div] at hAC
  linarith

/-- The final step of Theorem 3.1: Lemma 3.2 gives
`∫ η ≤ 3/2 (∫ (2t-1) η + ∫ η(1-η))`. -/
theorem pairwise_of_eta (η : I → ℝ) (hm : Measurable η) (hb : ∀ t : I, 0 ≤ η t ∧ η t ≤ t)
    (h9 : ∫ t : I, ((t : ℝ) - η t) ^ 2 ≤ 2 / 3 * ∫ t : I, ((t : ℝ) - η t)) :
    ∫ t : I, η t ≤ 3 / 2 * ((∫ t : I, (2 * (t : ℝ) - 1) * η t) + ∫ t : I, η t * (1 - η t)) := by
  have hc : Measurable fun t : I => (t : ℝ) := measurable_subtype_coe
  have hb' : ∀ t : I, 0 ≤ η t ∧ η t ≤ 1 ∧ 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := fun t =>
    ⟨(hb t).1, (hb t).2.trans t.2.2, t.2.1, t.2.2⟩
  have i1 : Integrable η := integrable_bdd hm (fun t => by
    obtain ⟨a, b, c, d⟩ := hb' t; rw [abs_le]; constructor <;> linarith)
  have i2 : Integrable fun t : I => (2 * (t : ℝ) - 1) * η t :=
    integrable_bdd ((measurable_const.mul hc).sub measurable_const |>.mul hm) (fun t => by
      obtain ⟨a, b, c, d⟩ := hb' t; rw [abs_le]; constructor <;> nlinarith)
  have i3 : Integrable fun t : I => η t * (1 - η t) :=
    integrable_bdd (hm.mul (measurable_const.sub hm)) (fun t => by
      obtain ⟨a, b, c, d⟩ := hb' t; rw [abs_le]; constructor <;> nlinarith)
  have i4 : Integrable fun t : I => (t : ℝ) - η t := integrable_bdd (hc.sub hm) (fun t => by
    obtain ⟨a, b, c, d⟩ := hb' t; have := (hb t).2; rw [abs_le]; constructor <;> linarith)
  have i5 : Integrable fun t : I => ((t : ℝ) - η t) ^ 2 :=
    integrable_bdd ((hc.sub hm).pow_const 2) (fun t => by
      obtain ⟨a, b, c, d⟩ := hb' t; have := (hb t).2; rw [abs_le]; constructor <;> nlinarith)
  have i6 : Integrable fun t : I => 3 / 2 * (t : ℝ) ^ 2 - t :=
    integrable_bdd ((measurable_const.mul (hc.pow_const 2)).sub hc) (fun t => by
      obtain ⟨a, b, c, d⟩ := hb' t; rw [abs_le]; constructor <;> nlinarith)
  have h6 : ∫ t : I, (3 / 2 * (t : ℝ) ^ 2 - t) = 0 := by
    rw [integral_unitInterval (fun x => 3 / 2 * x ^ 2 - x),
      intervalIntegral.integral_sub (f := fun x => 3 / 2 * x ^ 2) (g := fun x => x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  have hid : ∫ t : I, (3 / 2 * ((2 * (t : ℝ) - 1) * η t) + 3 / 2 * (η t * (1 - η t)) - η t)
      = ∫ t : I, (1 * ((t : ℝ) - η t) - 3 / 2 * ((t : ℝ) - η t) ^ 2
          + (3 / 2 * (t : ℝ) ^ 2 - t)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  have j1 : Integrable fun t : I =>
      3 / 2 * ((2 * (t : ℝ) - 1) * η t) + 3 / 2 * (η t * (1 - η t)) :=
    (i2.const_mul _).add (i3.const_mul _)
  have j2 : Integrable fun t : I => 1 * ((t : ℝ) - η t) - 3 / 2 * ((t : ℝ) - η t) ^ 2 :=
    (i4.const_mul _).sub (i5.const_mul _)
  rw [integral_sub j1 i1,
    integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
    integral_add j2 i6,
    integral_sub (i4.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul,
    h6] at hid
  linarith

open Leanify.UnitSquare in
theorem claim8_holds : Papers.Rockel2026XiTau.Source.claim8 := by
  intro F hFc G ⟨⟨hGc, hF0, hG0⟩, hF1, hG1⟩ H ⟨hH, hHFG⟩ ⟨hFm, hGm⟩ hFs hGF
  have e0 : Set.projIcc (0:ℝ) 1 zero_le_one 0 = 0 := by ext; simp [Set.projIcc]
  have e1 : Set.projIcc (0:ℝ) 1 zero_le_one 1 = 1 := by ext; simp [Set.projIcc]
  rw [e0] at hF0 hG0
  rw [e1] at hF1 hG1
  have hF1' : F 1 = 1 := hF1.trans hG1
  have hFG : ∀ u v : I, H u v = F u * G v := fun u v => by
    have := hHFG u ⟨u.2.1, u.2.2⟩ v ⟨v.2.1, v.2.2⟩
    simpa only [Set.projIcc_val] using this
  have hGF' : ∀ t : I, G t ≤ F t := fun t => by
    have := hGF t ⟨t.2.1, t.2.2⟩
    simpa only [Set.projIcc_val] using this
  have hFb : ∀ t : I, 0 ≤ F t ∧ F t ≤ 1 := fun t =>
    ⟨(hF0.trans hG0).symm.le.trans (hFm 0 t t.2.1), hF1' ▸ hFm t 1 t.2.2⟩
  have hGb : ∀ t : I, 0 ≤ G t ∧ G t ≤ 1 := fun t =>
    ⟨hG0.symm.le.trans (hGm 0 t t.2.1), hG1 ▸ hGm t 1 t.2.2⟩
  -- `F` as an order isomorphism of `[0,1]`
  set F' : I → I := fun x => ⟨F x, hFb x⟩ with hF'
  have hF'c : Continuous F' := hFc.subtype_mk _
  have hF'm : StrictMono F' := fun x y h => by
    show F x < F y
    exact hFs x y h
  have hF'0 : F' 0 = 0 := Subtype.ext (hF0.trans hG0)
  have hF'1 : F' 1 = 1 := Subtype.ext hF1'
  have hF's : Function.Surjective F' := fun t => by
    have := intermediate_value_univ (0 : I) 1 hF'c
    rw [hF'0, hF'1] at this
    exact this ⟨unitInterval.nonneg' (t := t), unitInterval.le_one' (t := t)⟩
  set e : I ≃o I := StrictMono.orderIsoOfSurjective F' hF'm hF's with he_def
  have he : ∀ x : I, ((e x : I) : ℝ) = F x := fun x => rfl
  have hΦ : ∀ t : I, F (e.symm t) = t := fun t => by
    rw [← he, e.apply_symm_apply]
  have hem : Measurable e := e.continuous.measurable
  have hΦm : Measurable e.symm := e.symm.continuous.measurable
  -- the law of an observation
  have := measureOf_prob hH
  set μ := measureOf H with hμ_def
  set μG : Measure I := μ.map Prod.snd with hμG_def
  have : IsProbabilityMeasure μG := inferInstance
  have hμG : ∀ v : I, (μG (Iic v)).toReal = G v := fun v => by
    rw [hμG_def, Measure.map_apply measurable_snd measurableSet_Iic]
    have : Prod.snd ⁻¹' Iic v = Iic (1 : I) ×ˢ Iic v := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic]
      exact ⟨fun h => ⟨unitInterval.le_one', h⟩, fun h => h.2⟩
    rw [this, ← measureOf_apply hH, hFG, hF1', one_mul]
  set ν : Measure (I × I) := (volume : Measure I).prod μG with hν_def
  set T : I × I → I × I := fun q => (e.symm q.1, q.2) with hT_def
  have hTm : Measurable T := (hΦm.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure (ν.map T) := inferInstance
  have hμ : μ = ν.map T := by
    refine measureOf_eq (fun u v => ?_)
    rw [Measure.map_apply hTm (measurableSet_Iic.prod measurableSet_Iic)]
    have : T ⁻¹' (Iic u ×ˢ Iic v) = Iic (e u) ×ˢ Iic v := by
      ext q
      simp only [hT_def, Set.mem_preimage, Set.mem_prod, Set.mem_Iic]
      rw [OrderIso.symm_apply_le]
    rw [this, hν_def, Measure.prod_prod, ENNReal.toReal_mul, hμG, unitInterval.volume_Iic,
      ENNReal.toReal_ofReal (e u).2.1, he, hFG]
  have hS : sampleLaw H = Measure.infinitePi (fun _ : ℕ => μ) := by
    unfold sampleLaw
    split
    · rfl
    · rename_i hn
      exact absurd (measureOf_prob hH) hn
  have hmap1 : (sampleLaw H).map (fun ω => ω 1) = μ := by
    rw [hS]
    exact Measure.infinitePi_map_eval _ 1
  have hE : ∀ g : I × I → ℝ, Measurable g →
      ∫ ω, g (ω 1) ∂(sampleLaw H) = ∫ q, g (T q) ∂ν := fun g hg => by
    rw [← integral_map (measurable_pi_apply 1).aemeasurable hg.aestronglyMeasurable, hmap1, hμ,
      integral_map hTm.aemeasurable hg.aestronglyMeasurable]
  -- the quantile transform `η = G ∘ F⁻¹`
  set η : I → ℝ := fun t => G (e.symm t) with hη_def
  have hηm : Measurable η := hGc.measurable.comp hΦm
  have hηb : ∀ t : I, 0 ≤ η t ∧ η t ≤ t := fun t =>
    ⟨(hGb _).1, (hGF' _).trans (hΦ t).le⟩
  have hηG : ∀ t : I, η t = μG.real {z | e z ≤ t} := fun t => by
    rw [measureReal_def]
    show G (e.symm t) = _
    rw [← hμG]
    congr 2
    ext z
    simp only [Set.mem_Iic, Set.mem_ofPred_eq]
    exact OrderIso.le_symm_apply e
  -- Fubini against `η`
  have key : ∀ w : ℝ → ℝ, Continuous w → (∀ t : I, |w t| ≤ 1) →
      ∫ t : I, w t * η t = ∫ z, (∫ s in (F z)..1, w s) ∂μG := fun w hw hwb => by
    set k : I → I → ℝ := fun t z => if e z ≤ t then w t else 0 with hk
    have hkm : Measurable (Function.uncurry k) :=
      Measurable.ite (measurableSet_le (hem.comp measurable_snd) measurable_fst)
        (hw.measurable.comp (measurable_subtype_coe.comp measurable_fst)) measurable_const
    have hki : Integrable (Function.uncurry k) ((volume : Measure I).prod μG) :=
      integrable_bdd hkm (fun p => by
        simp only [Function.uncurry, hk]
        split_ifs
        · exact hwb _
        · simp)
    have h1 : ∀ t : I, ∫ z, k t z ∂μG = w t * η t := fun t => by
      have : (fun z => k t z) = {z | e z ≤ t}.indicator (fun _ => w t) := by
        funext z
        simp only [hk, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [this, integral_indicator_const _ (measurableSet_le hem measurable_const), hηG,
        smul_eq_mul, mul_comm]
    have h2 : ∀ z : I, ∫ t : I, k t z = ∫ s in (F z)..1, w s := fun z => by
      have : (fun t : I => k t z) = fun t : I => (Icc (F z) 1).indicator w t := by
        funext t
        simp only [hk, Set.indicator_apply, Set.mem_Icc]
        have : e z ≤ t ↔ F z ≤ (t : ℝ) := Subtype.coe_le_coe.symm
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨this.1 h1, t.2.2⟩ h2
        · exact absurd (this.2 h2.1) h1
        · rfl
      rw [this, integral_unitInterval_indicator _ (hFb z).1 (hFb z).2 le_rfl]
    rw [← integral_congr_ae (Filter.Eventually.of_forall h1), integral_integral_swap hki]
    exact integral_congr_ae (Filter.Eventually.of_forall h2)
  have k1 := key (fun _ => 1) continuous_const (fun t => by simp)
  have k2 := key (fun s => 2 * s - 1) (by fun_prop) (fun t => by
    have := t.2.1; have := t.2.2; rw [abs_le]; constructor <;> linarith)
  simp only [one_mul] at k1
  have k1' : ∀ z : I, ∫ s in (F z)..1, (fun _ : ℝ => (1:ℝ)) s = 1 - F z := fun z => by
    simp
  have k2' : ∀ z : I, ∫ s in (F z)..1, (fun s : ℝ => 2 * s - 1) s = F z * (1 - F z) := fun z => by
    simp only
    rw [intervalIntegral.integral_sub
        (intervalIntegral.intervalIntegrable_id.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall k1')] at k1
  rw [integral_congr_ae (Filter.Eventually.of_forall k2')] at k2
  -- the three quantities
  have hint2 : ∀ g : I → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      ∫ q, g q.2 ∂ν = ∫ z, g z ∂μG := fun g hg hgb => by
    rw [hν_def, integral_prod (fun q : I × I => g q.2)
      (integrable_bdd (hg.comp measurable_snd) (fun q => hgb q.2))]
    simp
  have hint1 : ∀ g : I → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
      ∫ q, g q.1 ∂ν = ∫ t, g t := fun g hg hgb => by
    rw [hν_def, integral_prod (fun q : I × I => g q.1)
      (integrable_bdd (hg.comp measurable_fst) (fun q => hgb q.1))]
    simp
  have hP : (sampleLaw H {ω : ℕ → I × I | ((sampleV ω 1 : I) : ℝ) < ((sampleU ω 1 : I) : ℝ)}).toReal
      = ∫ z, (1 - F z) ∂μG := by
    have hS0 : MeasurableSet {p : I × I | (p.2 : ℝ) < p.1} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
        (measurable_subtype_coe.comp measurable_fst)
    have hpre : {ω : ℕ → I × I | ((sampleV ω 1 : I) : ℝ) < ((sampleU ω 1 : I) : ℝ)}
        = (fun ω => ω 1) ⁻¹' {p : I × I | (p.2 : ℝ) < p.1} := by
      ext ω
      simp only [sampleU, sampleV, Nat.floor_one, Set.mem_preimage, Set.mem_ofPred_eq]
    have hS1 : MeasurableSet {q : I × I | e q.2 < q.1} :=
      measurableSet_lt (hem.comp measurable_snd) measurable_fst
    have hpre2 : T ⁻¹' {p : I × I | (p.2 : ℝ) < p.1} = {q : I × I | e q.2 < q.1} := by
      ext q
      simp only [hT_def, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [Subtype.coe_lt_coe]
      exact OrderIso.lt_symm_apply e
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hS0, hmap1, hμ,
      Measure.map_apply hTm hS0, hpre2, ← measureReal_def, ← integral_indicator_one hS1, hν_def,
      integral_prod_symm ({q : I × I | e q.2 < q.1}.indicator 1)
        (integrable_bdd ((measurable_const.indicator hS1)) (fun q => by
        simp only [Set.indicator_apply]
        split_ifs <;> simp))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have : (fun t : I => {q : I × I | e q.2 < q.1}.indicator (1 : I × I → ℝ) (t, z))
        = (Ioi (e z)).indicator 1 := by
      funext t
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, Pi.one_apply]
    show ∫ t : I, {q : I × I | e q.2 < q.1}.indicator (1 : I × I → ℝ) (t, z) = 1 - F z
    rw [this, integral_indicator_one measurableSet_Ioi, measureReal_def, unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (by linarith [(e z).2.2]), he]
  have hE1 : ∫ ω, F (sampleV ω 1) * (1 - F (sampleV ω 1)) ∂(sampleLaw H)
      = ∫ z, F z * (1 - F z) ∂μG := by
    simp only [sampleV, Nat.floor_one]
    refine (hE (fun p : I × I => F p.2 * (1 - F p.2)) ?_).trans ?_
    · exact (hFc.measurable.comp measurable_snd).mul
        (measurable_const.sub (hFc.measurable.comp measurable_snd))
    · refine hint2 (fun z => F z * (1 - F z)) ?_ (fun z => ?_)
      · exact hFc.measurable.mul (measurable_const.sub hFc.measurable)
      · obtain ⟨a, b⟩ := hFb z; rw [abs_le]; constructor <;> nlinarith
  have hE2 : ∫ ω, G (sampleU ω 1) * (1 - G (sampleU ω 1)) ∂(sampleLaw H)
      = ∫ t, η t * (1 - η t) := by
    simp only [sampleU, Nat.floor_one]
    refine (hE (fun p : I × I => G p.1 * (1 - G p.1)) ?_).trans ?_
    · exact (hGc.measurable.comp measurable_fst).mul
        (measurable_const.sub (hGc.measurable.comp measurable_fst))
    · refine hint1 (fun t => η t * (1 - η t)) ?_ (fun t => ?_)
      · exact hηm.mul (measurable_const.sub hηm)
      · obtain ⟨a, b⟩ := hGb (e.symm t); rw [abs_le]; constructor <;> nlinarith
  have h9 := claim9_holds η ⟨fun x y h => hGm _ _ (e.symm.monotone h), fun x hx => by
    obtain ⟨a, b⟩ := hηb (Set.projIcc 0 1 zero_le_one x)
    refine ⟨a, b.trans_eq ?_⟩
    rw [Set.projIcc_of_mem _ ⟨hx.1, hx.2⟩]⟩
  have hfin := pairwise_of_eta η hηm hηb h9
  unfold sampleProbability sampleExpectation
  rw [hP, hE1, hE2, ← k1, ← k2]
  exact hfin

end Papers.Rockel2026XiTau
