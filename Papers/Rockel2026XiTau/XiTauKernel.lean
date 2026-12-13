import Papers.Rockel2026XiTau.XiTauPairwise

/-! # Disintegrating two independent copies of a copula, and SI monotonicity of kernels

* `prod_toMeasure_eq_lintegral`: the law of two independent copies `(U,V)`, `(U',V')` of a
  bivariate copula is the mixture over `(U, U')` of the products of the conditional laws.
* `exists_good_of_isSI`: for an SI copula, outside a null set of conditioning points the
  conditional laws are stochastically increasing (stated on the open lower rays).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval

namespace Papers.Rockel2026XiTau

/-- The kernel `(s, u) ↦ μ_s ⊗ μ_u` of independent conditional laws. -/
noncomputable def pairKernel (C : Copula 2) : ProbabilityTheory.Kernel (I × I) (I × I) :=
  (C.conditionalKernel.comap Prod.fst measurable_fst) ×ₖ
    (C.conditionalKernel.comap Prod.snd measurable_snd)

instance (C : Copula 2) : IsMarkovKernel (pairKernel C) := by
  unfold pairKernel; infer_instance

theorem pairKernel_apply (C : Copula 2) (r : I × I) :
    pairKernel C r = (C.conditionalKernel r.1).prod (C.conditionalKernel r.2) := by
  rw [pairKernel, ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.comap_apply]

theorem map_pair_eq_compProd (C : Copula 2) :
    C.toMeasure.map (fun x : Fin 2 → I => (x 0, x 1)) =
      (volume : Measure I) ⊗ₘ C.conditionalKernel := by
  have hm := compProd_map_condDistrib (μ := C.toMeasure) (mα := inferInstance)
    (mβ := inferInstance) (X := fun x : Fin 2 → I => x 0) (Y := fun x => x 1)
    (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
  rw [C.map_eval] at hm
  change (volume : Measure I) ⊗ₘ C.conditionalKernel = _ at hm
  exact hm.symm

/-- Disintegration of two independent copies of a copula. A set is described in the
coordinates `((U, U'), (V, V'))`. -/
theorem prod_toMeasure_eq_lintegral (C : Copula 2) {S : Set ((I × I) × (I × I))}
    (hS : MeasurableSet S) :
    (C.toMeasure.prod C.toMeasure) {p | ((p.1 0, p.2 0), (p.1 1, p.2 1)) ∈ S} =
      ∫⁻ r, pairKernel C r (Prod.mk r ⁻¹' S) ∂((volume : Measure I).prod volume) := by
  set κ := C.conditionalKernel with hκ
  let e1 : (Fin 2 → I) → I × I := fun x => (x 0, x 1)
  let sw : (I × I) × (I × I) → (I × I) × (I × I) := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hsw : Measurable sw := by fun_prop
  have he1 : Measurable e1 := by fun_prop
  have hswS : MeasurableSet (sw ⁻¹' S) := hsw hS
  have hset : {p : (Fin 2 → I) × (Fin 2 → I) | ((p.1 0, p.2 0), (p.1 1, p.2 1)) ∈ S} =
      Prod.map e1 e1 ⁻¹' (sw ⁻¹' S) := rfl
  have hK : Measurable fun r : I × I => pairKernel C r (Prod.mk r ⁻¹' S) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  rw [hset, ← Measure.map_apply (he1.prodMap he1) hswS, ← Measure.map_prod_map _ _ he1 he1,
    map_pair_eq_compProd, Measure.prod_apply hswS,
    Measure.lintegral_compProd (measurable_measure_prodMk_left hswS),
    lintegral_prod _ hK.aemeasurable]
  refine lintegral_congr fun s => ?_
  have hinner (a : I) : ((volume : Measure I) ⊗ₘ κ) (Prod.mk (s, a) ⁻¹' (sw ⁻¹' S)) =
      ∫⁻ u, κ u {b | ((s, u), (a, b)) ∈ S} := by
    rw [Measure.compProd_apply (measurable_prodMk_left hswS)]
    rfl
  refine (lintegral_congr fun a => hinner a).trans ?_
  let T : Set ((I × I) × I) := {x | ((s, x.1.2), (x.1.1, x.2)) ∈ S}
  have hT : MeasurableSet T := (by fun_prop : Measurable fun x : (I × I) × I =>
    (((s, x.1.2), (x.1.1, x.2)) : (I × I) × (I × I))) hS
  have hmeas := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap Prod.snd measurable_snd) hT
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [pairKernel_apply, Measure.prod_apply (measurable_prodMk_left hS)]
  rfl

/-- The discordance probability as an integral of pairwise discordance probabilities. -/
theorem discordant_eq_integral (C : Copula 2) :
    (C.toMeasure.prod C.toMeasure).real Copula.discordantPairs =
      ∫ r, (pairKernel C r).real
        {q : I × I | ((r.1 : ℝ) - r.2) * ((q.1 : ℝ) - q.2) < 0}
        ∂((volume : Measure I).prod volume) := by
  let S : Set ((I × I) × (I × I)) := {x | ((x.1.1 : ℝ) - x.1.2) * ((x.2.1 : ℝ) - x.2.2) < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have h := prod_toMeasure_eq_lintegral C hS
  have hK : Measurable fun r : I × I => pairKernel C r (Prod.mk r ⁻¹' S) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  unfold Measure.real
  have h2 := integral_toReal (μ := (volume : Measure I).prod volume) hK.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)
  exact (congrArg ENNReal.toReal h).trans h2.symm

/-- Almost no pair of conditional laws shares an atom. -/
theorem ae_pairKernel_diag (C : Copula 2) :
    ∀ᵐ r ∂((volume : Measure I).prod volume), pairKernel C r {q : I × I | q.1 = q.2} = 0 := by
  let S : Set ((I × I) × (I × I)) := {x | x.2.1 = x.2.2}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h := prod_toMeasure_eq_lintegral C hS
  have hK : Measurable fun r : I × I => pairKernel C r (Prod.mk r ⁻¹' S) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  have h0 : (C.toMeasure.prod C.toMeasure) {p | ((p.1 0, p.2 0), (p.1 1, p.2 1)) ∈ S} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [Copula.ae_prod_eval_ne C C 1] with p hp
    exact hp
  rw [h0] at h
  exact (lintegral_eq_zero_iff hK).mp h.symm

/-- Product measures of the two strict order regions. -/
theorem prod_real_snd_lt (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).real {q : I × I | q.2 < q.1} = ∫ x, ν.real (Iio x) ∂μ := by
  have hs : MeasurableSet {q : I × I | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  have hm : Measurable fun x : I => ν (Prod.mk x ⁻¹' {q : I × I | q.2 < q.1}) :=
    measurable_measure_prodMk_left hs
  unfold Measure.real
  rw [Measure.prod_apply hs, ← integral_toReal hm.aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

theorem prod_real_fst_lt (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).real {q : I × I | q.1 < q.2} = ∫ z, μ.real (Iio z) ∂ν := by
  have hs : MeasurableSet {q : I × I | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hm : Measurable fun z : I => μ ((fun x => (x, z)) ⁻¹' {q : I × I | q.1 < q.2}) :=
    measurable_measure_prodMk_right hs
  unfold Measure.real
  rw [Measure.prod_apply_symm hs, ← integral_toReal hm.aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

/-- No common atoms, from the null diagonal. -/
theorem ae_atom_of_diag (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : (μ.prod ν) {q : I × I | q.1 = q.2} = 0) :
    (∀ᵐ x ∂μ, ν {x} = 0) ∧ (∀ᵐ z ∂ν, μ {z} = 0) := by
  have hs : MeasurableSet {q : I × I | q.1 = q.2} := measurableSet_eq_fun measurable_fst measurable_snd
  constructor
  · rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h
    filter_upwards [h] with x hx
    have he : {x} = Prod.mk x ⁻¹' {q : I × I | q.1 = q.2} := by
      ext y; simp [eq_comm]
    rw [he]; exact hx
  · rw [Measure.prod_apply_symm hs,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)] at h
    filter_upwards [h] with z hz
    have he : {z} = (fun x => (x, z)) ⁻¹' {q : I × I | q.1 = q.2} := by
      ext y; simp
    rw [he]; exact hz

/-- Comparing open lower rays from comparisons of closed rays at rational points. -/
theorem measure_Iio_le_of_rat (μ ν : Measure I)
    (h : ∀ q : ℚ, ν (Iic (projIcc 0 1 zero_le_one (q : ℝ))) ≤
      μ (Iic (projIcc 0 1 zero_le_one (q : ℝ)))) (x : I) : ν (Iio x) ≤ μ (Iio x) := by
  let ι := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < (x : ℝ)}
  let s : ι → Set I := fun q => Iic (projIcc 0 1 zero_le_one (q.1 : ℝ))
  have hU : Iio x = ⋃ q : ι, s q := by
    ext z
    simp only [mem_Iio, mem_iUnion, mem_Iic, s]
    constructor
    · intro hz
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (z : ℝ) < (x : ℝ) from hz)
      have hq0 : 0 ≤ (q : ℝ) := z.property.1.trans hq1.le
      refine ⟨⟨q, hq0, hq2⟩, ?_⟩
      have hmem : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq2.le.trans x.property.2⟩
      change (z : ℝ) ≤ (projIcc 0 1 zero_le_one (q : ℝ) : ℝ)
      rw [projIcc_of_mem zero_le_one hmem]
      exact hq1.le
    · rintro ⟨q, hq⟩
      have hle : (z : ℝ) ≤ (projIcc 0 1 zero_le_one (q.1 : ℝ) : ℝ) := hq
      have hmem : (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨q.2.1, q.2.2.le.trans x.property.2⟩
      rw [projIcc_of_mem zero_le_one hmem] at hle
      exact show (z : ℝ) < (x : ℝ) from hle.trans_lt q.2.2
  have hmono : Monotone s := by
    intro a b hab
    exact Iic_subset_Iic.mpr (monotone_projIcc zero_le_one (Rat.cast_le.mpr hab))
  have hd : Directed (fun x1 x2 => x1 ⊆ x2) s := hmono.directed_le
  rw [hU, hd.measure_iUnion, hd.measure_iUnion]
  exact iSup_mono fun q => h q.1

/-- SI gives stochastically increasing conditional laws outside a null set. -/
theorem exists_good_of_isSI (C : Copula 2) (hC : C.IsSI) :
    ∃ good : I → Prop, (∀ᵐ s : I, good s) ∧ ∀ s u : I, good s → good u → s ≤ u →
      ∀ x, C.conditionalKernel u (Iio x) ≤ C.conditionalKernel s (Iio x) := by
  choose g hg _ he using fun q : ℚ =>
    Copula.RankRegion.XiBlest.Support.conditionalCDF_antitone_version C hC
      (projIcc 0 1 zero_le_one (q : ℝ))
  refine ⟨fun s => ∀ q : ℚ, C.conditionalCDF s (projIcc 0 1 zero_le_one (q : ℝ)) = g q s,
    ae_all_iff.2 fun q => he q, ?_⟩
  intro s u hs hu hsu x
  apply measure_Iio_le_of_rat
  intro q
  have hr : C.conditionalCDF u (projIcc 0 1 zero_le_one (q : ℝ)) ≤
      C.conditionalCDF s (projIcc 0 1 zero_le_one (q : ℝ)) := by
    rw [hs q, hu q]; exact hg q hsu
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hr

end Papers.Rockel2026XiTau
