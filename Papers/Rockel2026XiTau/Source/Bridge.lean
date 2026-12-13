import Papers.Rockel2026XiTau.Source.Article
import Papers.Rockel2026XiTau.Defs
import Copula

/-! # The article's notions and the copula library

The article is read by Leanify with the field `unitsquare`: a copula is a function
`[0,1] → [0,1] → ℝ` that is the distribution function of a probability measure on the square
with uniform marginals. The library `Copula` has a copula as a probability measure on
`Fin 2 → [0,1]` with uniform marginals. This file relates the two: `toLF C` is the
distribution function of `C`, every copula of the article is one, and the quantities and
dependence notions of the article are those of the library. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval Topology
open Leanify.UnitSquare
open Papers.Rockel2026XiTau.Source

namespace Papers.Rockel2026XiTau.Source.Bridge

/-- The distribution function of a copula, as the article's copulas are read. -/
noncomputable def toLF (C : Copula 2) : I → I → ℝ := fun u v => C.cdf ![u, v]

theorem Iic_two (u v : I) : (Iic ![u, v] : Set (Fin 2 → I)) =
    MeasurableEquiv.finTwoArrow ⁻¹' (Iic u ×ˢ Iic v) := by
  ext x
  simp only [mem_Iic, Pi.le_def, Fin.forall_fin_two, mem_preimage, mem_prod,
    MeasurableEquiv.finTwoArrow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The measure of a copula on the square. -/
noncomputable def sqMeasure (C : Copula 2) : Measure (I × I) :=
  C.toMeasure.map MeasurableEquiv.finTwoArrow

instance (C : Copula 2) : IsProbabilityMeasure (sqMeasure C) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.finTwoArrow.measurable.aemeasurable).mpr inferInstance

theorem toLF_apply (C : Copula 2) (u v : I) :
    toLF C u v = ((sqMeasure C) (Iic u ×ˢ Iic v)).toReal := by
  unfold toLF sqMeasure Copula.cdf
  rw [MeasurableEquiv.map_apply, Iic_two]
  rfl

theorem update_one_zero (u : I) : Function.update (fun _ : Fin 2 => (1 : I)) 0 u = ![u, 1] := by
  ext i; fin_cases i <;> simp

theorem update_one_one (v : I) : Function.update (fun _ : Fin 2 => (1 : I)) 1 v = ![1, v] := by
  ext i; fin_cases i <;> simp

/-- The distribution function of a copula is a copula of the article. -/
theorem copulas_toLF (C : Copula 2) : copulas (toLF C) := by
  refine ⟨⟨sqMeasure C, inferInstance, toLF_apply C⟩, fun u => ?_, fun v => ?_⟩
  · have h := C.cdf_update_one 0 u
    rw [update_one_zero] at h
    exact h
  · have h := C.cdf_update_one 1 v
    rw [update_one_one] at h
    exact h

/-- The measure of the article's copula `toLF C` is the measure of `C` on the square. -/
theorem measureOf_toLF (C : Copula 2) : measureOf (toLF C) = sqMeasure C :=
  measureOf_eq (toLF_apply C)

/-- The copula with a given distribution function of the article. -/
noncomputable def ofLF (F : I → I → ℝ) (h : copulas F) : Copula 2 where
  measure := ⟨(measureOf F).map MeasurableEquiv.finTwoArrow.symm, by
    have := measureOf_prob h.1
    exact (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.finTwoArrow.symm.measurable.aemeasurable).mpr inferInstance⟩
  marginal_eq := by
    intro i
    have := measureOf_prob h.1
    show ((measureOf F).map MeasurableEquiv.finTwoArrow.symm).map (fun x => x i) = volume
    rw [Measure.map_map (measurable_pi_apply i) MeasurableEquiv.finTwoArrow.symm.measurable]
    fin_cases i
    · exact measureOf_map_fst h
    · exact measureOf_map_snd h

theorem toLF_ofLF (F : I → I → ℝ) (h : copulas F) : toLF (ofLF F h) = F := by
  funext u v
  have := measureOf_prob h.1
  rw [toLF_apply, measureOf_apply h.1 u v]
  unfold sqMeasure
  show (((((measureOf F).map MeasurableEquiv.finTwoArrow.symm).map MeasurableEquiv.finTwoArrow)) (Iic u ×ˢ Iic v)).toReal = _
  rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable MeasurableEquiv.finTwoArrow.symm.measurable]
  have hid : ((MeasurableEquiv.finTwoArrow : (Fin 2 → I) ≃ᵐ I × I) ∘ MeasurableEquiv.finTwoArrow.symm) = id := by
    funext p
    exact MeasurableEquiv.apply_symm_apply _ p
  rw [hid, Measure.map_id]

/-- Every copula of the article is the distribution function of a copula. -/
theorem exists_toLF {F : I → I → ℝ} (h : copulas F) : ∃ C : Copula 2, toLF C = F :=
  ⟨ofLF F h, toLF_ofLF F h⟩

theorem toLF_injective : Function.Injective toLF := by
  intro C D h
  exact Copula.ext_cdf_two fun u v => congrFun (congrFun h u) v

/-- A statement about all copulas of the article is a statement about all copulas. -/
theorem forall_copulas {P : (I → I → ℝ) → Prop} : (∀ F, copulas F → P F) ↔ ∀ C : Copula 2, P (toLF C) :=
  ⟨fun h C => h _ (copulas_toLF C), fun h F hF => by obtain ⟨C, rfl⟩ := exists_toLF hF; exact h C⟩

theorem exists_copulas {P : (I → I → ℝ) → Prop} : (∃ F, copulas F ∧ P F) ↔ ∃ C : Copula 2, P (toLF C) :=
  ⟨fun ⟨F, hF, hP⟩ => by obtain ⟨C, rfl⟩ := exists_toLF hF; exact ⟨C, hP⟩, fun ⟨C, hP⟩ => ⟨_, copulas_toLF C, hP⟩⟩

/-! ## Spearman's rho and the transpose -/

theorem rho_toLF (C : Copula 2) : rho (toLF C) = C.spearmanRho := by
  rw [Copula.spearmanRho_eq_integral_cdf]
  have hi : Integrable (fun p : I × I => C.cdf ![p.1, p.2]) ((volume : Measure I).prod volume) :=
    (show Continuous (fun p : I × I => C.cdf ![p.1, p.2]) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod := (measurePreserving_finTwoArrow (volume : Measure I)).integral_comp
    MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : I × I => C.cdf ![p.1, p.2])
  have hx (x : Fin 2 → I) : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  simp only [MeasurableEquiv.finTwoArrow_apply, hx] at hprod
  rw [Copula.toMeasure_independence, hprod, integral_prod (f := fun p : I × I => C.cdf ![p.1, p.2]) hi,
    integral_integral_swap hi]
  rfl

theorem transpose_toLF (C : Copula 2) : transpose (toLF C) = toLF C.transpose := by
  funext u v
  exact (Copula.cdf_transpose C u v).symm

/-! ## The basic copulas -/

theorem M_eq : M = toLF (Copula.comonotonic 2) := by
  funext u v
  exact (Copula.cdf_comonotonic_two ![u, v]).symm

theorem W_eq : W = toLF Copula.countermonotonic := by
  funext u v
  show max ((u : ℝ) + v - 1) 0 = _
  rw [toLF, Copula.cdf_countermonotonic, max_comm]
  rfl

theorem Pi_eq : Pi = toLF (Copula.independence 2) := by
  funext u v
  show (u : ℝ) * v = _
  rw [toLF, Copula.cdf_independence, Fin.prod_univ_two]
  rfl

theorem copulas_M : copulas M := M_eq ▸ copulas_toLF _
theorem copulas_W : copulas W := W_eq ▸ copulas_toLF _
theorem copulas_Pi : copulas Pi := Pi_eq ▸ copulas_toLF _

theorem copulas_transpose {F : I → I → ℝ} (h : copulas F) : copulas (transpose F) := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [transpose_toLF]
  exact copulas_toLF _

/-! ## Chatterjee's xi -/

theorem fst_measureOf_toLF (C : Copula 2) : (measureOf (toLF C)).fst = volume :=
  measureOf_map_fst (copulas_toLF C)

theorem n1_toLF (C : Copula 2) (u t : I) :
    n1 (toLF C) u t = (((measureOf (toLF C)).condKernel u) (Iic t)).toReal := rfl

theorem n1_nonneg (C : Copula 2) (u t : I) : 0 ≤ n1 (toLF C) u t := by
  rw [n1_toLF]; exact ENNReal.toReal_nonneg

theorem n1_le_one (C : Copula 2) (u t : I) : n1 (toLF C) u t ≤ 1 := by
  rw [n1_toLF]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem measurable_n1_toLF (C : Copula 2) (t : I) : Measurable (fun u => n1 (toLF C) u t) := by
  simp_rw [n1_toLF]
  exact ((measureOf (toLF C)).condKernel.measurable_coe measurableSet_Iic).ennreal_toReal

theorem integrable_n1_toLF (C : Copula 2) (t : I) : Integrable (fun u => n1 (toLF C) u t) := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_n1_toLF C t).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (n1_nonneg C u t)]
    exact n1_le_one C u t

theorem setIntegral_n1_toLF (C : Copula 2) (u t : I) :
    (∫ s in Iic u, n1 (toLF C) s t) = C.cdf ![u, t] := by
  simp_rw [n1_toLF]
  rw [integral_toReal ((measureOf (toLF C)).condKernel.measurable_coe measurableSet_Iic).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  have h := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := measureOf (toLF C)) measurableSet_Iic
    (measurableSet_Iic (a := t)) (s := Iic u)
  rw [fst_measureOf_toLF] at h
  rw [h, ← measureOf_apply (copulas_toLF C).1 u t]
  rfl

/-- The article's conditional distribution function is a version of the library's. -/
theorem n1_ae_eq (C : Copula 2) (t : I) :
    (fun u => n1 (toLF C) u t) =ᵐ[volume] fun u => C.conditionalCDF u t :=
  (C.conditionalCDF_ae_eq_of_integral t (integrable_n1_toLF C t) (fun u => n1_nonneg C u t)
    (fun u => setIntegral_n1_toLF C u t)).symm

theorem xi_toLF (C : Copula 2) : xi (toLF C) = C.chatterjeeXi := by
  show 6 * (∫ t : I, ∫ u : I, n1 (toLF C) u t ^ 2) - 2 = 6 * (∫ t : I, ∫ u : I, C.conditionalCDF u t ^ 2) - 2
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [n1_ae_eq C t] with u hu
  simp only [hu]

/-! ## Kendall's tau -/

/-- Two distinct coordinates of an i.i.d. sequence are an independent pair. -/
theorem infinitePi_map_pair {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {i j : ℕ} (hij : i ≠ j) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => (ω i, ω j)) = μ.prod μ := by
  classical
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have he : (fun ω : ℕ → X => (ω i, ω j)) ⁻¹' (s ×ˢ t) =
      Set.pi ({i, j} : Finset ℕ) (fun k => if k = i then s else t) := by
    ext ω
    simp [hij.symm]
  rw [he]
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => μ) (fun k _ => by split_ifs <;> assumption)).trans ?_
  rw [Finset.prod_pair hij]
  simp [hij.symm]

theorem sampleLaw_eq {F : I → I → ℝ} (h : distFn2 F) :
    sampleLaw F = (haveI := measureOf_prob h; Measure.infinitePi (fun _ : ℕ => measureOf F)) := by
  unfold sampleLaw
  split
  · rfl
  · exact absurd (measureOf_prob h) ‹_›

/-- The pair of the observations `1` and `2`, as points of `Fin 2 → I`. -/
noncomputable def pairOneTwo (ω : ℕ → I × I) : (Fin 2 → I) × (Fin 2 → I) :=
  (MeasurableEquiv.finTwoArrow.symm (ω 1), MeasurableEquiv.finTwoArrow.symm (ω 2))

theorem measurable_pairOneTwo : Measurable pairOneTwo := by
  unfold pairOneTwo
  exact (MeasurableEquiv.finTwoArrow.symm.measurable.comp (measurable_pi_apply 1)).prodMk
    (MeasurableEquiv.finTwoArrow.symm.measurable.comp (measurable_pi_apply 2))

theorem map_pairOneTwo (μ : Measure (I × I)) [IsProbabilityMeasure μ] (ν : Measure (Fin 2 → I))
    [IsProbabilityMeasure ν] (h : μ = ν.map MeasurableEquiv.finTwoArrow) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map pairOneTwo = ν.prod ν := by
  subst h
  have hp : pairOneTwo = Prod.map MeasurableEquiv.finTwoArrow.symm MeasurableEquiv.finTwoArrow.symm ∘
      (fun ω : ℕ → I × I => (ω 1, ω 2)) := rfl
  rw [hp, ← Measure.map_map (by fun_prop) (by fun_prop), infinitePi_map_pair _ (by norm_num),
    ← Measure.map_prod_map _ _ MeasurableEquiv.finTwoArrow.symm.measurable
      MeasurableEquiv.finTwoArrow.symm.measurable,
    Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable MeasurableEquiv.finTwoArrow.measurable]
  have hid : ((MeasurableEquiv.finTwoArrow.symm : I × I ≃ᵐ (Fin 2 → I)) ∘ MeasurableEquiv.finTwoArrow) = id := by
    funext p
    exact MeasurableEquiv.symm_apply_apply _ p
  rw [hid, Measure.map_id]

theorem sampleU_one (ω : ℕ → I × I) : sampleU ω 1 = (ω 1).1 := by simp [sampleU]
theorem sampleU_two (ω : ℕ → I × I) : sampleU ω 2 = (ω 2).1 := by simp [sampleU]
theorem sampleV_one (ω : ℕ → I × I) : sampleV ω 1 = (ω 1).2 := by simp [sampleV]
theorem sampleV_two (ω : ℕ → I × I) : sampleV ω 2 = (ω 2).2 := by simp [sampleV]

theorem concordant_set_eq :
    {ω : ℕ → I × I | 0 < (((sampleU ω 1 : I) : ℝ) - (sampleU ω 2 : I)) *
        (((sampleV ω 1 : I) : ℝ) - (sampleV ω 2 : I))} =
      pairOneTwo ⁻¹' Copula.concordantPairs := by
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Copula.concordantPairs, pairOneTwo, sampleU_one,
    sampleU_two, sampleV_one, sampleV_two]
  rfl

theorem discordant_set_eq :
    {ω : ℕ → I × I | (((sampleU ω 1 : I) : ℝ) - (sampleU ω 2 : I)) *
        (((sampleV ω 1 : I) : ℝ) - (sampleV ω 2 : I)) < 0} =
      pairOneTwo ⁻¹' Copula.discordantPairs := by
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Copula.discordantPairs, pairOneTwo, sampleU_one,
    sampleU_two, sampleV_one, sampleV_two]
  rfl

theorem sampleLaw_map_pairOneTwo (C : Copula 2) :
    (sampleLaw (toLF C)).map pairOneTwo = C.toMeasure.prod C.toMeasure := by
  have := measureOf_prob (copulas_toLF C).1
  rw [sampleLaw_eq (copulas_toLF C).1]
  exact map_pairOneTwo _ _ (measureOf_toLF C)

theorem sampleLaw_preimage (C : Copula 2) {s : Set ((Fin 2 → I) × (Fin 2 → I))} (hs : MeasurableSet s) :
    sampleLaw (toLF C) (pairOneTwo ⁻¹' s) = (C.toMeasure.prod C.toMeasure) s := by
  rw [← sampleLaw_map_pairOneTwo, Measure.map_apply measurable_pairOneTwo hs]

theorem tau_toLF (C : Copula 2) : tau (toLF C) = C.kendallTau := by
  rw [Copula.kendallTau_eq_concordant_sub_discordant]
  show ((sampleLaw (toLF C)) {ω | _}).toReal - ((sampleLaw (toLF C)) {ω | _}).toReal = _
  rw [concordant_set_eq, discordant_set_eq, sampleLaw_preimage C Copula.measurableSet_concordantPairs,
    sampleLaw_preimage C Copula.measurableSet_discordantPairs]
  rfl

/-! ## Tail monotonicity -/

theorem projIcc_coe (u : I) (h : (0 : ℝ) ≤ 1) : Set.projIcc (0 : ℝ) 1 h (u : ℝ) = u :=
  Set.projIcc_val h u

theorem coe_projIcc {x : ℝ} (h : (0 : ℝ) ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 h x : I) : ℝ) = x := by
  rw [Set.projIcc_of_mem h ⟨hx0, hx1⟩]

theorem I_cases (v : I) : v = 0 ∨ v = 1 ∨ (0 < (v : ℝ) ∧ (v : ℝ) < 1) := by
  rcases eq_or_lt_of_le v.2.1 with h0 | h0
  · exact Or.inl (Subtype.ext h0.symm)
  rcases eq_or_lt_of_le v.2.2 with h1 | h1
  · exact Or.inr (Or.inl (Subtype.ext h1))
  · exact Or.inr (Or.inr ⟨h0, h1⟩)

theorem LTD_toLF (C : Copula 2) : leftTailDecreasing (toLF C) ↔ C.IsLTD := by
  unfold leftTailDecreasing
  constructor
  · intro h a b v hab
    have hab' : (a : ℝ) ≤ b := hab
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]; nlinarith
    rcases eq_or_lt_of_le a.2.1 with ha | ha
    · rw [← ha, zero_mul]
      exact mul_nonneg b.2.1 (C.cdf_nonneg _)
    have hb : 0 < (b : ℝ) := ha.trans_le hab'
    have h' := h v ⟨hv0, hv1⟩ a ⟨ha, a.2.2⟩ b ⟨hb, b.2.2⟩ hab'
    simp only [projIcc_coe, toLF] at h'
    rw [div_le_div_iff₀ hb ha] at h'
    linarith
  · intro h x hx y hy z hz hyz
    have h' := h (Set.projIcc 0 1 zero_le_one y) (Set.projIcc 0 1 zero_le_one z)
      (Set.projIcc 0 1 zero_le_one x) (Set.monotone_projIcc _ hyz)
    simp only [toLF]
    rw [coe_projIcc _ hy.1.le hy.2, coe_projIcc _ hz.1.le hz.2] at h'
    rw [div_le_div_iff₀ hz.1 hy.1]
    linarith

theorem LTI_toLF (C : Copula 2) : leftTailIncreasing (toLF C) ↔ Papers.Rockel2026XiTau.IsLTI C := by
  unfold leftTailIncreasing Papers.Rockel2026XiTau.IsLTI
  constructor
  · intro h a b v hab
    have hab' : (a : ℝ) ≤ b := hab
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]; nlinarith
    rcases eq_or_lt_of_le a.2.1 with ha | ha
    · have h0 : a = 0 := Subtype.ext ha.symm
      subst h0
      simp
    have hb : 0 < (b : ℝ) := ha.trans_le hab'
    have h' := h v ⟨hv0, hv1⟩ a ⟨ha, a.2.2⟩ b ⟨hb, b.2.2⟩ hab'
    simp only [projIcc_coe, toLF] at h'
    rw [div_le_div_iff₀ ha hb] at h'
    linarith
  · intro h x hx y hy z hz hyz
    have h' := h (Set.projIcc 0 1 zero_le_one y) (Set.projIcc 0 1 zero_le_one z)
      (Set.projIcc 0 1 zero_le_one x) (Set.monotone_projIcc _ hyz)
    simp only [toLF]
    rw [coe_projIcc _ hy.1.le hy.2, coe_projIcc _ hz.1.le hz.2] at h'
    rw [div_le_div_iff₀ hy.1 hz.1]
    linarith

theorem RTI_toLF (C : Copula 2) : rightTailIncreasing (toLF C) ↔ C.IsRTI := by
  unfold rightTailIncreasing
  constructor
  · intro h a b v hab
    have hab' : (a : ℝ) ≤ b := hab
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]
      change (1 - (a : ℝ)) * (1 - b) ≤ (1 - b) * (1 - a)
      nlinarith
    rcases eq_or_lt_of_le b.2.2 with hb | hb
    · have h1 : b = 1 := Subtype.ext hb
      subst h1
      simp
    have ha : (a : ℝ) < 1 := hab'.trans_lt hb
    have h' := h v ⟨hv0, hv1⟩ a ⟨a.2.1, ha⟩ b ⟨b.2.1, hb⟩ hab'
    simp only [projIcc_coe, toLF] at h'
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)] at h'
    linarith
  · intro h x hx y hy z hz hyz
    have h' := h (Set.projIcc 0 1 zero_le_one y) (Set.projIcc 0 1 zero_le_one z)
      (Set.projIcc 0 1 zero_le_one x) (Set.monotone_projIcc _ hyz)
    simp only [toLF]
    rw [coe_projIcc _ hy.1 hy.2.le, coe_projIcc _ hz.1 hz.2.le,
      coe_projIcc _ hx.1.le hx.2.le] at h'
    rw [div_le_div_iff₀ (sub_pos.mpr hz.2) (sub_pos.mpr hy.2)]
    linarith

theorem RTD_toLF (C : Copula 2) : rightTailDecreasing (toLF C) ↔ Papers.Rockel2026XiTau.IsRTD C := by
  unfold rightTailDecreasing Papers.Rockel2026XiTau.IsRTD
  constructor
  · intro h a b v hab
    have hab' : (a : ℝ) ≤ b := hab
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]
      change (1 - (b : ℝ)) * (1 - a) ≤ (1 - a) * (1 - b)
      nlinarith
    rcases eq_or_lt_of_le b.2.2 with hb | hb
    · have h1 : b = 1 := Subtype.ext hb
      subst h1
      simp only [Copula.cdf_two_one_left, Set.Icc.coe_one, sub_self, zero_mul, mul_zero, le_refl]
    have ha : (a : ℝ) < 1 := hab'.trans_lt hb
    have h' := h v ⟨hv0, hv1⟩ a ⟨a.2.1, ha⟩ b ⟨b.2.1, hb⟩ hab'
    simp only [projIcc_coe, toLF] at h'
    rw [div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)] at h'
    linarith
  · intro h x hx y hy z hz hyz
    have h' := h (Set.projIcc 0 1 zero_le_one y) (Set.projIcc 0 1 zero_le_one z)
      (Set.projIcc 0 1 zero_le_one x) (Set.monotone_projIcc _ hyz)
    simp only [toLF]
    rw [coe_projIcc _ hy.1 hy.2.le, coe_projIcc _ hz.1 hz.2.le,
      coe_projIcc _ hx.1.le hx.2.le] at h'
    rw [div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hz.2)]
    linarith

/-! ## Stochastic monotonicity

The article's SI: `C(u,v) = ∫₀ᵘ h(t,v) dt` for a measurable `h` with `h(·,v)` nonincreasing.
The library's `IsSI`: concavity of `u ↦ C(u,v)`. From concavity, `h` is the right derivative
of `u ↦ C(u,v)` inside `(0,1)` (with the values `1` at `0` and `0` at `1`). -/

theorem cdfSection_mono_lip (C : Copula 2) (v : I) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ Copula.cdfSection C v y - Copula.cdfSection C v x ∧
      Copula.cdfSection C v y - Copula.cdfSection C v x ≤ y - x := by
  constructor
  · rw [sub_nonneg]
    apply C.monotone_cdf
    intro i
    fin_cases i
    · exact Set.monotone_projIcc zero_le_one hxy
    · exact le_rfl
  · have h := C.abs_cdf_sub_le_sum_abs ![Set.projIcc 0 1 zero_le_one y, v]
      ![Set.projIcc 0 1 zero_le_one x, v]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      abs_zero, add_zero] at h
    have hp : |((Set.projIcc (0 : ℝ) 1 zero_le_one y : I) : ℝ) - (Set.projIcc (0 : ℝ) 1 zero_le_one x : I)|
        ≤ |y - x| := Set.abs_projIcc_sub_projIcc zero_le_one
    have := (le_abs_self _).trans (h.trans hp)
    rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at this

theorem slope_cdfSection_mem (C : Copula 2) (v : I) {x y : ℝ} (hxy : x < y) :
    0 ≤ slope (Copula.cdfSection C v) x y ∧ slope (Copula.cdfSection C v) x y ≤ 1 := by
  rw [slope_def_field]
  have h := cdfSection_mono_lip C v hxy.le
  have hp : 0 < y - x := sub_pos.mpr hxy
  exact ⟨div_nonneg h.1 hp.le, (div_le_one hp).mpr h.2⟩

theorem rightDeriv_mem (C : Copula 2) (v : I) {x d : ℝ}
    (hd : HasDerivWithinAt (Copula.cdfSection C v) d (Ioi x) x) : 0 ≤ d ∧ d ≤ 1 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  have hev : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope (Copula.cdfSection C v) x y ∧
      slope (Copula.cdfSection C v) x y ≤ 1 :=
    eventually_nhdsWithin_of_forall fun y hy => slope_cdfSection_mem C v hy
  exact ⟨ge_of_tendsto ht (hev.mono fun _ h => h.1), le_of_tendsto ht (hev.mono fun _ h => h.2)⟩

/-- The right derivative of every section `u ↦ C(u,v)` exists inside `(0,1)`. -/
def HasRightDerivs (C : Copula 2) : Prop :=
  ∀ v : I, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (Copula.cdfSection C v)
    (derivWithin (Copula.cdfSection C v) (Ioi x) x) (Ioi x) x

/-- The right derivative of `u ↦ C(u,v)` inside `(0,1)`, `e0` at `0` and `e1` at `1`. -/
noncomputable def rdens (C : Copula 2) (e0 e1 : ℝ) (u v : I) : ℝ :=
  if (u : ℝ) ∈ Ioo (0 : ℝ) 1 then derivWithin (Copula.cdfSection C v) (Ioi (u : ℝ)) u
  else if (u : ℝ) = 0 then e0 else e1

theorem continuous_cdfSection (C : Copula 2) :
    Continuous (fun q : ℝ × I => Copula.cdfSection C q.2 q.1) := by
  unfold Copula.cdfSection
  have h1 : Continuous (fun q : ℝ × I => (Set.projIcc (0 : ℝ) 1 zero_le_one q.1 : I)) :=
    continuous_projIcc.comp continuous_fst
  have h : Continuous (fun q : ℝ × I => (![Set.projIcc (0 : ℝ) 1 zero_le_one q.1, q.2] : Fin 2 → I)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h1
    · exact continuous_snd
  exact C.continuous_cdf.comp h

/-- Difference quotients approximating `rdens`. -/
noncomputable def rapprox (C : Copula 2) (e0 e1 : ℝ) (n : ℕ) (p : I × I) : ℝ :=
  if (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 then
    (Copula.cdfSection C p.2 ((p.1 : ℝ) + 1 / ((n : ℝ) + 1)) - Copula.cdfSection C p.2 (p.1 : ℝ)) /
      ((p.1 : ℝ) + 1 / ((n : ℝ) + 1) - p.1)
  else if (p.1 : ℝ) = 0 then e0 else e1

theorem measurable_rapprox (C : Copula 2) (e0 e1 : ℝ) (n : ℕ) : Measurable (rapprox C e0 e1 n) := by
  have hm1 : Measurable (fun p : I × I => (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  have h1 : Measurable (fun p : I × I => Copula.cdfSection C p.2 ((p.1 : ℝ) + 1 / ((n : ℝ) + 1))) :=
    (continuous_cdfSection C).measurable.comp
      (f := fun p : I × I => ((p.1 : ℝ) + 1 / ((n : ℝ) + 1), p.2)) ((hm1.add_const _).prodMk measurable_snd)
  have h2 : Measurable (fun p : I × I => Copula.cdfSection C p.2 (p.1 : ℝ)) :=
    (continuous_cdfSection C).measurable.comp (f := fun p : I × I => ((p.1 : ℝ), p.2))
      (hm1.prodMk measurable_snd)
  unfold rapprox
  exact Measurable.ite (measurableSet_Ioo.preimage hm1) ((h1.sub h2).div ((hm1.add_const _).sub hm1))
    (Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hm1) measurable_const measurable_const)

theorem measurable_rdens (C : Copula 2) (e0 e1 : ℝ) (hR : HasRightDerivs C) :
    Measurable (fun p : I × I => rdens C e0 e1 p.1 p.2) := by
  refine measurable_of_tendsto_metrizable (measurable_rapprox C e0 e1)
    (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · have he : (fun n => rapprox C e0 e1 n p) =
        (slope (Copula.cdfSection C p.2) p.1) ∘ (fun n : ℕ => (p.1 : ℝ) + 1 / ((n : ℝ) + 1)) := by
      funext n
      simp only [rapprox, hp, ↓reduceIte, Function.comp, slope_def_field]
    rw [he]
    simp only [rdens, hp, ↓reduceIte]
    have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hR p.2 _ hp)
    refine ht.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have := (tendsto_const_nhds (x := (p.1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    · exact Eventually.of_forall fun n => by
        show (p.1 : ℝ) < p.1 + 1 / ((n : ℝ) + 1)
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  · have he : (fun n => rapprox C e0 e1 n p) = fun _ => rdens C e0 e1 p.1 p.2 := by
      funext n
      simp only [rapprox, rdens, hp, ↓reduceIte]
    rw [he]
    exact tendsto_const_nhds

/-- The clamped right-derivative density, a function into `[0,1]`. -/
noncomputable def sdens (C : Copula 2) (e0 e1 : ℝ) (u v : I) : I :=
  Set.projIcc 0 1 zero_le_one (rdens C e0 e1 u v)

theorem measurableSq_sdens (C : Copula 2) (e0 e1 : ℝ) (hR : HasRightDerivs C) :
    measurableSq (fun u v => ((sdens C e0 e1 u v : I) : ℝ)) :=
  measurable_subtype_coe.comp (continuous_projIcc.measurable.comp (measurable_rdens C e0 e1 hR))

theorem cdf_eq_integral_sdens (C : Copula 2) (e0 e1 : ℝ) (hR : HasRightDerivs C) (u v : I) :
    C.cdf ![u, v] = ∫ x in (0 : ℝ)..u, ((sdens C e0 e1 (Set.projIcc 0 1 zero_le_one x) v : I) : ℝ) := by
  set g : ℝ → ℝ := fun x => ((sdens C e0 e1 (Set.projIcc 0 1 zero_le_one x) v : I) : ℝ) with hg
  have hmeas : Measurable g :=
    (measurableSq_sdens C e0 e1 hR).comp
      ((continuous_projIcc (h := zero_le_one)).measurable.prodMk measurable_const)
  have hint : IntervalIntegrable g volume 0 u := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sdens C e0 e1 _ v).2.1]
      exact (sdens C e0 e1 _ v).2.2
  have hc : Continuous (Copula.cdfSection C v) :=
    (continuous_cdfSection C).comp (f := fun x : ℝ => (x, v)) (continuous_id.prodMk continuous_const)
  have hder : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivWithinAt (Copula.cdfSection C v) (g x) (Ioi x) x := by
    intro x hx
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le u.2.2⟩
    have hpx : ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) = x := coe_projIcc _ hx1.1.le hx1.2.le
    have hd := hR v x hx1
    have hm := rightDeriv_mem C v hd
    have hgx : g x = derivWithin (Copula.cdfSection C v) (Ioi x) x := by
      simp only [hg, sdens, rdens, hpx, hx1, ↓reduceIte]
      exact coe_projIcc _ hm.1 hm.2
    rw [hgx]
    exact hd
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le u.2.1 hc.continuousOn hder hint
  rw [key]
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left _
  simp only [Copula.cdfSection, projIcc_coe, h0, Copula.cdf_two_zero_left, sub_zero]

theorem hasRightDerivs_of_concave (C : Copula 2)
    (hc : ∀ v : I, ConcaveOn ℝ (Icc 0 1) (Copula.cdfSection C v)) : HasRightDerivs C := by
  intro v x hx
  rw [← interior_Icc] at hx
  have h := ((hc v).neg.differentiableWithinAt_Ioi_of_mem_interior hx).neg
  simp only [neg_neg] at h
  exact h.hasDerivWithinAt

theorem hasRightDerivs_of_convex (C : Copula 2)
    (hc : ∀ v : I, ConvexOn ℝ (Icc 0 1) (Copula.cdfSection C v)) : HasRightDerivs C := by
  intro v x hx
  rw [← interior_Icc] at hx
  exact ((hc v).differentiableWithinAt_Ioi_of_mem_interior hx).hasDerivWithinAt

theorem cdfSection_convex_of_isSD {C : Copula 2} (hC : C.IsSD) (v : I) :
    ConvexOn ℝ (Icc 0 1) (Copula.cdfSection C v) := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  have h := hC ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ v hxy.le hyz.le
  dsimp [Copula.cdfSection]
  rw [projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy,
    projIcc_of_mem zero_le_one hz]
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  dsimp at h
  nlinarith only [h]

/-- Inside `(0,1)`, the right derivative of a concave section is nonincreasing. -/
theorem rightDeriv_anti_of_concave {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Icc 0 1) f) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≤ y) :
    derivWithin f (Ioi y) y ≤ derivWithin f (Ioi x) x := by
  rw [← interior_Icc] at hx hy
  have h := hc.neg.monotoneOn_rightDeriv hx hy hxy
  simp only [derivWithin.neg] at h
  linarith

theorem rightDeriv_mono_of_convex {f : ℝ → ℝ} (hc : ConvexOn ℝ (Icc 0 1) f) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≤ y) :
    derivWithin f (Ioi x) x ≤ derivWithin f (Ioi y) y := by
  rw [← interior_Icc] at hx hy
  exact hc.monotoneOn_rightDeriv hx hy hxy

theorem sdens_le_one (C : Copula 2) (e0 e1 : ℝ) (u v : I) : ((sdens C e0 e1 u v : I) : ℝ) ≤ 1 :=
  (sdens C e0 e1 u v).2.2

theorem sdens_nonneg (C : Copula 2) (e0 e1 : ℝ) (u v : I) : 0 ≤ ((sdens C e0 e1 u v : I) : ℝ) :=
  (sdens C e0 e1 u v).2.1

/-- A function `f` with `C(u,v) = ∫₀ᵘ f`: the indefinite integral over `Iic u`. -/
theorem cdf_eq_setIntegral_of_rep {F : I → I → ℝ} {C : Copula 2} (hF : toLF C = F)
    {h : I → I → I} (hrep : ∀ u v : I, F u v =
      Leanify.Prelude.intervalIntegral 0 (u : ℝ) fun x => ((h (Set.projIcc 0 1 zero_le_one x) v : I) : ℝ))
    (u v : I) : C.cdf ![u, v] = ∫ t in Iic u, ((h t v : I) : ℝ) := by
  have e := hrep u v
  rw [← hF] at e
  exact e.trans (Copula.integral_Iic_unit_eq_interval (fun t => ((h t v : I) : ℝ)) u).symm

theorem integrable_section {h : I → I → I} (hm : measurableSq fun u v => ((h u v : I) : ℝ)) (v : I) :
    Integrable (fun t => ((h t v : I) : ℝ)) := by
  refine (integrable_const (1 : ℝ)).mono'
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h t v).2.1]
    exact (h t v).2.2

/-- The article's stochastic increasingness is the library's. -/
theorem SI_toLF (C : Copula 2) : stochasticallyIncreasing (toLF C) ↔ C.IsSI := by
  unfold stochasticallyIncreasing
  constructor
  · rintro ⟨h, hm, hrep, hmono⟩ a b c v hab hbc
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]
      exact le_of_eq (by ring)
    · have hr := cdf_eq_setIntegral_of_rep rfl hrep
      rw [hr a v, hr b v, hr c v]
      exact Copula.integral_Iic_concave_of_antitone (integrable_section hm v)
        (fun s t hst => hmono s t v ⟨hst, hv0, hv1⟩) a b c hab hbc
  · intro hC
    have hc := Copula.RankRegion.XiBlest.Support.cdfSection_concave_of_isSI hC
    have hR := hasRightDerivs_of_concave C hc
    refine ⟨sdens C 1 0, measurableSq_sdens C 1 0 hR,
      fun u v => cdf_eq_integral_sdens C 1 0 hR u v, ?_⟩
    rintro a b v ⟨hab, -, -⟩
    -- the clamped right derivative is nonincreasing
    show ((Set.projIcc 0 1 zero_le_one (rdens C 1 0 b v) : I) : ℝ) ≤
      ((Set.projIcc 0 1 zero_le_one (rdens C 1 0 a v) : I) : ℝ)
    by_cases ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1
    · by_cases hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1
      · have hle : rdens C 1 0 b v ≤ rdens C 1 0 a v := by
          simp only [rdens, ha, hb, ↓reduceIte]
          exact rightDeriv_anti_of_concave (hc v) ha hb hab
        exact Set.monotone_projIcc zero_le_one hle
      · have hb1 : (b : ℝ) = 1 := by
          rcases I_cases b with rfl | rfl | hb'
          · exact absurd (ha.1.trans_le hab) (lt_irrefl _)
          · rfl
          · exact absurd hb' hb
        have hb0 : ¬ (b : ℝ) = 0 := by rw [hb1]; norm_num
        have hd := rightDeriv_mem C v (hR v _ ha)
        simp only [rdens, ha, hb, hb0, ↓reduceIte]
        rw [Set.projIcc_left, coe_projIcc _ hd.1 hd.2]
        exact hd.1
    · rcases I_cases a with rfl | rfl | ha'
      · rw [show rdens C 1 0 0 v = 1 by simp [rdens], Set.projIcc_right]
        exact (Set.projIcc 0 1 zero_le_one _).2.2
      · have hb : b = 1 := le_antisymm b.2.2 hab
        rw [hb]
      · exact absurd ha' ha

/-- The article's stochastic decreasingness is the library's. -/
theorem SD_toLF (C : Copula 2) : stochasticallyDecreasing (toLF C) ↔ C.IsSD := by
  unfold stochasticallyDecreasing
  constructor
  · rintro ⟨h, hm, hrep, hmono⟩ a b c v hab hbc
    rcases I_cases v with rfl | rfl | ⟨hv0, hv1⟩
    · simp [Copula.cdf_two_zero_right]
    · simp only [Copula.cdf_two_one_right]
      exact le_of_eq (by ring)
    · have hr := cdf_eq_setIntegral_of_rep rfl hrep
      rw [hr a v, hr b v, hr c v]
      have key := Copula.integral_Iic_concave_of_antitone (integrable_section hm v).neg
        (fun s t hst => neg_le_neg (hmono s t v ⟨hst, hv0, hv1⟩)) a b c hab hbc
      simp only [Pi.neg_apply, integral_neg] at key
      linarith
  · intro hC
    have hc := cdfSection_convex_of_isSD hC
    have hR := hasRightDerivs_of_convex C hc
    refine ⟨sdens C 0 1, measurableSq_sdens C 0 1 hR,
      fun u v => cdf_eq_integral_sdens C 0 1 hR u v, ?_⟩
    rintro a b v ⟨hab, -, -⟩
    show ((Set.projIcc 0 1 zero_le_one (rdens C 0 1 a v) : I) : ℝ) ≤
      ((Set.projIcc 0 1 zero_le_one (rdens C 0 1 b v) : I) : ℝ)
    by_cases ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1
    · by_cases hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1
      · have hle : rdens C 0 1 a v ≤ rdens C 0 1 b v := by
          simp only [rdens, ha, hb, ↓reduceIte]
          exact rightDeriv_mono_of_convex (hc v) ha hb hab
        exact Set.monotone_projIcc zero_le_one hle
      · have hb1 : (b : ℝ) = 1 := by
          rcases I_cases b with rfl | rfl | hb'
          · exact absurd (ha.1.trans_le hab) (lt_irrefl _)
          · rfl
          · exact absurd hb' hb
        have hb0 : ¬ (b : ℝ) = 0 := by rw [hb1]; norm_num
        have hd := rightDeriv_mem C v (hR v _ ha)
        simp only [rdens, ha, hb, hb0, ↓reduceIte]
        rw [Set.projIcc_right, coe_projIcc _ hd.1 hd.2]
        exact hd.2
    · rcases I_cases a with rfl | rfl | ha'
      · rw [show rdens C 0 1 0 v = 0 by simp [rdens], Set.projIcc_left]
        exact (Set.projIcc 0 1 zero_le_one _).2.1
      · have hb : b = 1 := le_antisymm b.2.2 hab
        rw [hb]
      · exact absurd ha' ha

/-! ## Side conditions: general lemmas -/

theorem isNat_one : Leanify.Prelude.isNat 1 := ⟨1, by norm_num⟩
theorem isNat_two : Leanify.Prelude.isNat 2 := ⟨2, by norm_num⟩

theorem intervalIntegrable_projIcc {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B)
    (a b : ℝ) : IntervalIntegrable (fun x => f (Set.projIcc 0 1 zero_le_one x)) volume a b := by
  obtain ⟨B, hB⟩ := hb
  refine (intervalIntegrable_const (c := B)).mono_fun'
    (hm.comp (continuous_projIcc (h := zero_le_one)).measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, Function.comp] using hB _

/-- The points between `0` and a point of `[0,1]` are in `[0,1]`. -/
theorem ae_unit (u : I) :
    Leanify.Prelude.ae fun x : ℝ => (0 ≤ x ∧ x ≤ u ∨ (u : ℝ) ≤ x ∧ x ≤ 0) → 0 ≤ x ∧ x ≤ 1 :=
  Leanify.Prelude.ae_of_forall fun x hx => by
    rcases hx with h | h
    · exact ⟨h.1, h.2.trans u.2.2⟩
    · exact ⟨u.2.1.trans h.1, h.2.trans zero_le_one⟩

/-- The primitive `t ↦ ∫₀ᵗ f` of a bounded measurable function on `[0,1]` is continuous. -/
theorem continuous_primitive_unit {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) :
    Continuous (fun t : I => Leanify.Prelude.intervalIntegral 0 (t : ℝ)
      fun x => f (Set.projIcc 0 1 zero_le_one x)) :=
  (intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_projIcc hm hb a b) 0).comp
    continuous_subtype_val

theorem bdd_section {h : I → I → I} (v : I) : ∃ B, ∀ t, |((h t v : I) : ℝ)| ≤ B :=
  ⟨1, fun t => by rw [abs_of_nonneg (h t v).2.1]; exact (h t v).2.2⟩

theorem measurable_section {h : I → I → I} (hm : measurableSq fun u v => ((h u v : I) : ℝ)) (v : I) :
    Measurable fun t => ((h t v : I) : ℝ) :=
  hm.comp (measurable_id.prodMk measurable_const)

theorem integrable_n1_sq (C : Copula 2) (t : I) :
    Integrable (fun u => n1 (toLF C) u t ^ 2) :=
  integrable_of_bounded ((measurable_n1_toLF C t).pow_const 2) 1 fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [n1_nonneg C u t, n1_le_one C u t]

theorem integral_n1_sq (C : Copula 2) (t : I) :
    (∫ u, n1 (toLF C) u t ^ 2) = ∫ u, C.conditionalCDF u t ^ 2 :=
  integral_congr_ae (by filter_upwards [n1_ae_eq C t] with u hu; simp only [hu])

/-- `t ↦ ∫ n1(u,t)² du` is integrable, for every copula of the article. -/
theorem integrable_integral_n1_sq {F : I → I → ℝ} (hF : copulas F) :
    Integrable (fun t => ∫ u, n1 F u t ^ 2) := by
  obtain ⟨C, rfl⟩ := exists_toLF hF
  simp_rw [integral_n1_sq]
  exact C.integrable_integral_conditionalCDF_sq

theorem integrable_n1_sq' {F : I → I → ℝ} (hF : copulas F) (t : I) :
    Integrable (fun u => n1 F u t ^ 2) := by
  obtain ⟨C, rfl⟩ := exists_toLF hF
  exact integrable_n1_sq C t

theorem measurable_concordant :
    Measurable fun ω : ℕ → I × I => (((sampleU ω 1 : I) : ℝ) - (sampleU ω 2 : I)) *
      (((sampleV ω 1 : I) : ℝ) - (sampleV ω 2 : I)) :=
  ((sampleU_measurable 1).sub (sampleU_measurable 2)).mul
    ((sampleV_measurable 1).sub (sampleV_measurable 2))

/-- The concordance event has a probability, for every distribution function. -/
theorem sampleHasProbability_concordant {F : I → I → ℝ} (hF : distFn2 F) :
    sampleHasProbability F fun U V => 0 < (((U 1 : I) : ℝ) - (U 2 : I)) * (((V 1 : I) : ℝ) - (V 2 : I)) :=
  sampleHasProbability_of_measurableSet hF (measurableSet_lt measurable_const measurable_concordant)

theorem sampleHasProbability_discordant {F : I → I → ℝ} (hF : distFn2 F) :
    sampleHasProbability F fun U V => (((U 1 : I) : ℝ) - (U 2 : I)) * (((V 1 : I) : ℝ) - (V 2 : I)) < 0 :=
  sampleHasProbability_of_measurableSet hF (measurableSet_lt measurable_concordant measurable_const)

/-- `t ↦ ∫ F(u,t) du` is integrable (the integral in `rho`), for every copula of the article. -/
theorem integrable_integral_F {F : I → I → ℝ} (hF : copulas F) :
    Leanify.Prelude.integrable fun t => ∫ u, F u t :=
  integrable_integral_of_continuous (distFn2_continuous hF)

/-! ## The `wellDefinedK` -/

theorem wellDefined0_holds : wellDefined0 := trivial
theorem wellDefined1_holds : wellDefined1 := trivial
theorem wellDefined2_holds : wellDefined2 := trivial
theorem wellDefined3_holds : wellDefined3 := trivial
theorem wellDefined4_holds : wellDefined4 := trivial
theorem wellDefined5_holds : wellDefined5 := trivial
theorem wellDefined15_holds : wellDefined15 := trivial
theorem wellDefined17_holds : wellDefined17 := trivial

theorem wellDefined6_holds : wellDefined6 := by
  intro _ _ h hm u v
  exact ⟨intervalIntegrable_projIcc (measurable_section hm v) (bdd_section v) 0 u, ae_unit u⟩

theorem wellDefined7_holds : wellDefined7 := by
  intro _ _ h hm u v
  exact ⟨intervalIntegrable_projIcc (measurable_section hm v) (bdd_section v) 0 u, ae_unit u⟩

theorem wellDefined8_holds : wellDefined8 := by
  intro _ _ x hx y hy z hz _
  and_intros <;> linarith

theorem wellDefined9_holds : wellDefined9 := by
  intro _ _ x hx y hy z hz _
  and_intros <;> linarith

theorem wellDefined10_holds : wellDefined10 := by
  intro _ _ x hx y hy z hz _
  and_intros <;> linarith

theorem wellDefined11_holds : wellDefined11 := by
  intro _ _ x hx y hy z hz _
  and_intros <;> linarith

theorem wellDefined12_holds : wellDefined12 := by
  intro F hF
  exact ⟨integrable_integral_F hF, Leanify.Prelude.ae_of_forall fun _ _ =>
    integrable_of_continuous ((distFn2_continuous hF).comp
      (continuous_id.prodMk continuous_const))⟩

theorem wellDefined13_holds : wellDefined13 := by
  intro F hF
  exact ⟨⟨fun _ _ => ⟨⟨isNat_one, isNat_two⟩, isNat_one, isNat_two⟩, sampleHasProbability_concordant hF.1⟩,
    ⟨fun _ _ => ⟨⟨isNat_one, isNat_two⟩, isNat_one, isNat_two⟩, sampleHasProbability_discordant hF.1⟩⟩

theorem wellDefined14_holds : wellDefined14 := by
  intro F hF
  exact ⟨integrable_integral_n1_sq hF, Leanify.Prelude.ae_of_forall fun _ _ =>
    ⟨integrable_n1_sq' hF _, Leanify.Prelude.ae_of_forall fun _ _ => hF⟩⟩

theorem wellDefined18_holds : wellDefined18 := by intro _ _; norm_num
theorem wellDefined19_holds : wellDefined19 := by intro _ _; norm_num
theorem wellDefined23_holds : wellDefined23 := by intro _ _; norm_num
theorem wellDefined24_holds : wellDefined24 := by intro _ _; norm_num
theorem wellDefined25_holds : wellDefined25 := by intro _ _; norm_num

theorem wellDefined20_holds : wellDefined20 := by
  rintro f ⟨⟨B, hB⟩, hm⟩
  exact integrable_of_bounded (hm.pow_const 2) (B ^ 2) fun t => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB t) 2

theorem wellDefined21_holds : wellDefined21 := by
  rintro f ⟨hb, hm⟩
  exact ⟨integrable_of_continuous (continuous_primitive_unit hm hb),
    Leanify.Prelude.ae_of_forall fun _ _ => ⟨intervalIntegrable_projIcc hm hb 0 _, ae_unit _⟩⟩

theorem wellDefined22_holds : wellDefined22 := by
  rintro f ⟨⟨B, hB⟩, hm⟩
  exact integrable_of_bounded (hm.max measurable_const) B fun t => by
    rcases le_total (f t) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact (abs_nonneg _).trans (hB t)
    · rw [max_eq_left h]; exact hB t

theorem wellDefined16_holds : wellDefined16 := by
  intro _ _ h hm _
  exact ⟨id, fun _ => ⟨fun u v => ⟨intervalIntegrable_projIcc (measurable_section hm v) (bdd_section v) 0 u,
    ae_unit u⟩, fun _ _ => ⟨fun _ _ => by norm_num, fun _ => ⟨fun _ _ => by norm_num, fun _ =>
    ⟨fun _ _ _ hx _ hy _ => ⟨hx, hy⟩, fun _ _ _ _ hy => hy⟩⟩⟩⟩⟩

/-! ## The `meaningfulK` -/

theorem meaningful0_holds : meaningful0 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful1_holds : meaningful1 := fun _ _ h => ⟨⟨h.1, h.1⟩, fun _ => h.1⟩
theorem meaningful2_holds : meaningful2 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful3_holds : meaningful3 := fun _ _ h => ⟨⟨h.1, h.1⟩, fun _ => h.1⟩
theorem meaningful4_holds : meaningful4 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful5_holds : meaningful5 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful6_holds : meaningful6 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful7_holds : meaningful7 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful10_holds : meaningful10 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful28_holds : meaningful28 := fun _ h => ⟨h.1, h.1⟩
theorem meaningful15_holds : meaningful15 := trivial
theorem meaningful21_holds : meaningful21 := trivial

theorem bounded_of_continuous_unit {g : I → ℝ} (hg : Continuous g) : ∃ B, ∀ t, |g t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨B, fun t => by simpa [Real.norm_eq_abs] using hB t (mem_univ t)⟩

theorem measurable_sampleU (k : ℝ) : Measurable fun ω : ℕ → I × I => sampleU ω k :=
  measurable_fst.comp (measurable_pi_apply _)

theorem measurable_sampleV (k : ℝ) : Measurable fun ω : ℕ → I × I => sampleV ω k :=
  measurable_snd.comp (measurable_pi_apply _)

/-- A continuous function of one observation is integrable for the law of the sample. -/
theorem sampleIntegrable_V {F : I → I → ℝ} (hF : distFn2 F) {g : I → ℝ} (hg : Continuous g) (k : ℝ) :
    sampleIntegrable F fun _ V => g (V k) := by
  have := sampleLaw_finite F
  obtain ⟨B, hB⟩ := bounded_of_continuous_unit hg
  exact ⟨hF, integrable_of_bounded (hg.measurable.comp (measurable_sampleV k)) B fun ω => hB _⟩

theorem sampleIntegrable_U {F : I → I → ℝ} (hF : distFn2 F) {g : I → ℝ} (hg : Continuous g) (k : ℝ) :
    sampleIntegrable F fun U _ => g (U k) := by
  have := sampleLaw_finite F
  obtain ⟨B, hB⟩ := bounded_of_continuous_unit hg
  exact ⟨hF, integrable_of_bounded (hg.measurable.comp (measurable_sampleU k)) B fun ω => hB _⟩

theorem meaningful8_holds : meaningful8 := by
  intro x hx x2
  refine ⟨⟨fun _ => ⟨by norm_num, fun _ => by norm_num⟩, fun _ => ⟨by norm_num, fun _ => by norm_num⟩⟩,
    fun hyp x4 => ⟨fun _ a ha b hb => ⟨⟨ha, hb⟩, ha, hb⟩, fun hd _ _ => ⟨fun a ha => ⟨ha, ha⟩, fun _ => ?_⟩⟩⟩
  have hx2 : Continuous x2 := hyp.1.1
  have hx' : Continuous x := hx
  refine ⟨⟨fun _ _ => ⟨isNat_one, isNat_one⟩, sampleHasProbability_of_measurableSet hd.1
      (measurableSet_lt (sampleV_measurable 1) (sampleU_measurable 1))⟩, by norm_num,
    ⟨fun _ _ => ⟨isNat_one, isNat_one⟩, ?_⟩, fun _ _ => ⟨isNat_one, isNat_one⟩, ?_⟩
  · exact sampleIntegrable_V (g := fun t => x t * (1 - x t)) hd.1 (by fun_prop) 1
  · exact sampleIntegrable_U (g := fun t => x2 t * (1 - x2 t)) hd.1 (by fun_prop) 1

theorem meaningful9_holds : meaningful9 := by
  intro f
  refine ⟨fun _ y hy => ⟨hy, fun _ => hy⟩, ?_⟩
  rintro ⟨hmono, hbd⟩
  have hm : Measurable f := Monotone.measurable fun a b hab => hmono a b hab
  have hb : ∀ t : I, 0 ≤ f t ∧ f t ≤ 1 := fun t => by
    have h := hbd t ⟨t.2.1, t.2.2⟩
    rw [projIcc_coe] at h
    exact ⟨h.1, h.2.trans t.2.2⟩
  refine ⟨integrable_of_bounded ((measurable_subtype_coe.sub hm).pow_const 2) 1 fun t => ?_, by norm_num,
    integrable_of_bounded (measurable_subtype_coe.sub hm) 1 fun t => ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [hb t, t.2.1, t.2.2]
  · rw [abs_le]
    constructor <;> linarith [hb t, t.2.1, t.2.2]

/-! For `meaningful25` … `meaningful27`: a bounded measurable `f` on `[0,1]`. -/

theorem iiAe {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) (u : I) :
    Leanify.Prelude.intervalIntegrable (fun y => f (Set.projIcc 0 1 zero_le_one y)) 0 u ∧
      Leanify.Prelude.ae fun x : ℝ => (0 ≤ x ∧ x ≤ u ∨ (u : ℝ) ≤ x ∧ x ≤ 0) → 0 ≤ x ∧ x ≤ 1 :=
  ⟨intervalIntegrable_projIcc hm hb 0 u, ae_unit u⟩

theorem iiAe' {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) :
    Leanify.Prelude.ae fun s : ℝ => 0 ≤ s ∧ s ≤ 1 →
      Leanify.Prelude.intervalIntegrable (fun y => f (Set.projIcc 0 1 zero_le_one y)) 0
          (Set.projIcc 0 1 zero_le_one s : I) ∧
        Leanify.Prelude.ae fun x : ℝ => (0 ≤ x ∧ x ≤ (Set.projIcc 0 1 zero_le_one s : I) ∨
          ((Set.projIcc 0 1 zero_le_one s : I) : ℝ) ≤ x ∧ x ≤ 0) → 0 ≤ x ∧ x ≤ 1 :=
  Leanify.Prelude.ae_of_forall fun _ _ => iiAe hm hb _

theorem integrable_ind_mul {g : I → ℝ} (hg : Integrable g) {p : I → Prop} [DecidablePred p]
    (hp : MeasurableSet {t | p t}) : Integrable fun t => (if p t then (1 : ℝ) else 0) * g t :=
  hg.bdd_mul (c := 1) (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun t => by split_ifs <;> simp)

theorem integrable_t_mul {f : I → ℝ} (hf : Integrable f) : Integrable fun t : I => (t : ℝ) * f t :=
  hf.bdd_mul (c := 1) measurable_subtype_coe.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2)

theorem integrable_one_sub_t_mul {f : I → ℝ} (hf : Integrable f) :
    Integrable fun t : I => (1 - (t : ℝ)) * f t :=
  hf.bdd_mul (c := 1) (measurable_const.sub measurable_subtype_coe).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]; linarith [t.2.1])

theorem integrable_pos_mul {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) (c : ℝ) :
    Integrable fun t => max (f t) 0 * (c - max (f t) 0) := by
  obtain ⟨B, hB⟩ := hb
  have hfi : Integrable f := integrable_of_bounded hm B hB
  refine hfi.pos_part.mul_bdd (c := |c| + B) (measurable_const.sub (hm.max measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ max (f t) 0 := le_max_right _ _
  have h2 : max (f t) 0 ≤ B := max_le ((le_abs_self _).trans (hB t)) ((abs_nonneg _).trans (hB t))
  rw [abs_le]
  constructor <;> linarith [le_abs_self c, neg_abs_le c]

theorem integrable_neg_mul {f : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B) (c : ℝ) :
    Integrable fun t => max (-f t) 0 * (c - max (-f t) 0) := by
  obtain ⟨B, hB⟩ := hb
  exact integrable_pos_mul hm.neg ⟨B, fun t => by simp only [Pi.neg_apply, abs_neg]; exact hB t⟩ c

theorem measurableSet1_G_le {f g : I → ℝ} (hm : Measurable f) (hb : ∃ B, ∀ t, |f t| ≤ B)
    (hg : Measurable g) :
    Leanify.Prelude.measurableSet1 fun t => g t ≤ Leanify.Prelude.intervalIntegral 0 (t : ℝ)
      fun x => f (Set.projIcc 0 1 zero_le_one x) :=
  measurableSet_le hg (continuous_primitive_unit hm hb).measurable

theorem meaningful25_holds : meaningful25 := by
  intro x _ f
  refine ⟨fun hb hm => integrable_of_bounded hm _ hb.choose_spec, ?_⟩
  rintro ⟨hb, hm, -⟩
  have hG := continuous_primitive_unit hm hb
  have hfi : Integrable f := integrable_of_bounded hm _ hb.choose_spec
  refine ⟨(measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const),
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb measurable_const⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb (measurable_subtype_coe.mul hm)⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb
      ((measurable_const.sub measurable_subtype_coe).mul hm).neg⟩,
    fun _ => ⟨⟨⟨⟨hb, hm⟩, hb, hm⟩, integrable_pos_mul hm hb _, integrable_neg_mul hm hb _⟩,
    fun _ => ⟨⟨⟨hb, hm⟩, hb, hm⟩, ⟨⟨?_, iiAe' hm hb⟩, ?_, iiAe' hm hb⟩, ?_, iiAe' hm hb⟩⟩⟩⟩⟩⟩
  · exact integrable_ind_mul ((integrable_of_continuous hG).sub (integrable_t_mul hfi))
      (measurableSet_lt measurable_const hm)
  · exact integrable_ind_mul ((integrable_of_continuous hG).add (integrable_one_sub_t_mul hfi))
      (measurableSet_lt hm measurable_const)
  · exact integrable_ind_mul (integrable_of_continuous hG)
      (measurableSet_eq_fun hm measurable_const)

theorem meaningful26_holds : meaningful26 := by
  intro x _ f
  refine ⟨fun hb hm => integrable_of_bounded hm _ hb.choose_spec, ?_⟩
  rintro ⟨hb, hm, -⟩
  exact ⟨(measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const),
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb measurable_const⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb (measurable_subtype_coe.mul hm)⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb
      ((measurable_const.sub measurable_subtype_coe).mul hm).neg⟩,
    fun _ => ⟨⟨⟨hb, hm⟩, hb, hm⟩, fun _ => ⟨⟨hb, hm⟩, hb, hm⟩⟩⟩⟩⟩⟩

theorem meaningful27_holds : meaningful27 := by
  intro x _ f
  refine ⟨fun hb hm => integrable_of_bounded hm _ hb.choose_spec, ?_⟩
  rintro ⟨hb, hm, -⟩
  exact ⟨(measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const),
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb measurable_const⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb (measurable_subtype_coe.mul hm)⟩,
    fun _ => ⟨⟨iiAe hm hb, measurableSet1_G_le hm hb
      ((measurable_const.sub measurable_subtype_coe).mul hm).neg⟩,
    fun _ => ⟨⟨⟨hb, hm⟩, hb, hm⟩, fun _ => ⟨measurableSet_eq_fun hm measurable_const, fun _ =>
      measurableSet_eq_fun hm ((Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const).sub measurable_const)⟩⟩⟩⟩⟩⟩

/-! The `meaningfulK` of the claims about the examples follow from `copulas` of the example. -/

theorem meaningful16_of (h : copulas CI) : meaningful16 := ⟨h, fun _ => h⟩
theorem meaningful17_of (h : copulas CI) : meaningful17 := h
theorem meaningful18_of (h : copulas CI) : meaningful18 := ⟨h, by norm_num⟩
theorem meaningful19_of (h : copulas CI) : meaningful19 := ⟨h, by norm_num⟩
theorem meaningful20_of (h : copulas CI) : meaningful20 := ⟨h, by norm_num⟩
theorem meaningful22_of (h : copulas CII) : meaningful22 := h
theorem meaningful23_of (h : copulas CII) : meaningful23 := ⟨⟨h, copulas_transpose h⟩, by norm_num⟩
theorem meaningful24_of (h : copulas CII) : meaningful24 := ⟨h, by norm_num⟩
theorem meaningful29_of (h : copulas CIII) : meaningful29 := h
theorem meaningful30_of (h : copulas CIII) : meaningful30 := h
theorem meaningful31_of (h : copulas CIII) : meaningful31 := ⟨h, by norm_num⟩
theorem meaningful32_of (h : copulas CIII) : meaningful32 := ⟨h, by norm_num⟩
theorem meaningful33_of (h : copulas CIV) : meaningful33 := h
theorem meaningful34_of (h : copulas CIV) : meaningful34 := h
theorem meaningful35_of (h : copulas CIV) : meaningful35 := h
theorem meaningful36_of (h : copulas CIV) : meaningful36 := ⟨h, by norm_num⟩
theorem meaningful37_of (h : copulas CIV) : meaningful37 := ⟨h, by norm_num⟩
theorem meaningful38_of (h : copulas CIV) : meaningful38 := ⟨⟨⟨h, h⟩, by norm_num⟩, fun _ => by norm_num⟩
theorem meaningful39_of (h : copulas CII25) : meaningful39 := ⟨h, fun _ => h⟩
theorem meaningful40_of (h : copulas CII25) : meaningful40 := ⟨⟨h, copulas_transpose h⟩, by norm_num⟩
theorem meaningful41_of (h : copulas CII25) : meaningful41 := ⟨h, by norm_num⟩
theorem meaningful42_of (h : copulas CII25) : meaningful42 := ⟨h, h, copulas_transpose h⟩

/-! `meaningful11` … `meaningful14` (of the construction with a series). -/

theorem isNat_of_isInt {k : ℝ} (h : Leanify.Prelude.isInt k ∧ 0 ≤ k) : Leanify.Prelude.isNat k := by
  obtain ⟨⟨m, rfl⟩, h0⟩ := h
  refine ⟨m.toNat, ?_⟩
  have hm : 0 ≤ m := by exact_mod_cast h0
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]

theorem isInt_zero : Leanify.Prelude.isInt 0 := ⟨0, by simp⟩

theorem partialSum_zero (f : ℝ → ℝ) :
    Leanify.Prelude.partialSum 0 f = fun N => ∑ n ∈ Finset.range N, f n := by
  funext N
  simp [Leanify.Prelude.partialSum]

/-- Comparison test for the article's series from `0`. -/
theorem seriesConv_of_le {f g : ℝ → ℝ} (hg : Leanify.Prelude.seriesConv 0 g)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hfg : ∀ n : ℕ, f n ≤ g n) : Leanify.Prelude.seriesConv 0 f := by
  obtain ⟨L, hL⟩ := hg
  rw [partialSum_zero] at hL
  have hs : Summable fun n : ℕ => g n :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun n => (hf0 n).trans (hfg n)) L).mpr hL).summable
  have hsf : Summable fun n : ℕ => f n := Summable.of_nonneg_of_le hf0 hfg hs
  refine ⟨∑' n : ℕ, f n, ?_⟩
  rw [partialSum_zero]
  exact hsf.hasSum.tendsto_sum_nat

theorem ord_term_bounds {a b u v : ℝ} (hab : a ≤ b) :
    0 ≤ (if a < b then min (max (u - a) 0) (b - a) * min (max (v - a) 0) (b - a) / (b - a)
      else if a = b then 0 else 0) ∧
    (if a < b then min (max (u - a) 0) (b - a) * min (max (v - a) 0) (b - a) / (b - a)
      else if a = b then 0 else 0) ≤ b - a := by
  split_ifs with h1 h2
  · have hL : 0 < b - a := sub_pos.mpr h1
    have m1 : 0 ≤ min (max (u - a) 0) (b - a) := le_min (le_max_right _ _) hL.le
    have m2 : 0 ≤ min (max (v - a) 0) (b - a) := le_min (le_max_right _ _) hL.le
    have m1' : min (max (u - a) 0) (b - a) ≤ b - a := min_le_right _ _
    have m2' : min (max (v - a) 0) (b - a) ≤ b - a := min_le_right _ _
    refine ⟨div_nonneg (mul_nonneg m1 m2) hL.le, ?_⟩
    rw [div_le_iff₀ hL]
    exact mul_le_mul m1' m2' m2 hL.le
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨le_rfl, by linarith⟩

/-- The side conditions of the ordinal-sum series, for fixed `u v`. -/
theorem ord_part {a b : ℝ → ℝ}
    (hbd : ∀ x, Leanify.Prelude.isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hconv : Leanify.Prelude.seriesConv 0 fun x => b x - a x) (u v : I) :
    (Leanify.Prelude.isInt 0 → ∀ k : ℝ, Leanify.Prelude.isInt k ∧ 0 ≤ k →
      (a k < b k → ¬ b k - a k = 0 ∧ (a k = b k →
        0 = min (max ((u : ℝ) - a k) 0) (b k - a k) * min (max ((v : ℝ) - a k) 0) (b k - a k) /
          (b k - a k))) ∧ (¬ a k < b k → ¬ a k = b k → ¬ True)) ∧
    (Leanify.Prelude.isInt 0 ∧ Leanify.Prelude.seriesConv 0 fun k =>
      if a k < b k then
        min (max ((u : ℝ) - a k) 0) (b k - a k) * min (max ((v : ℝ) - a k) 0) (b k - a k) / (b k - a k)
      else if a k = b k then 0 else 0) ∧
    (∀ k : ℝ, Leanify.Prelude.isInt k ∧ 0 ≤ k →
      (a k < b k → ¬ b k - a k = 0 ∧ (a k = b k →
        0 = min (max ((u : ℝ) - a k) 0) (b k - a k) * min (max ((v : ℝ) - a k) 0) (b k - a k) /
          (b k - a k))) ∧ (¬ a k < b k → ¬ a k = b k → ¬ True)) := by
  have kob : ∀ k : ℝ, Leanify.Prelude.isInt k ∧ 0 ≤ k →
      (a k < b k → ¬ b k - a k = 0 ∧ (a k = b k →
        0 = min (max ((u : ℝ) - a k) 0) (b k - a k) * min (max ((v : ℝ) - a k) 0) (b k - a k) /
          (b k - a k))) ∧ (¬ a k < b k → ¬ a k = b k → ¬ True) := fun k hk =>
    ⟨fun hlt => ⟨sub_ne_zero.mpr hlt.ne', fun heq => absurd heq hlt.ne⟩,
      fun hnlt hne _ => hnlt (lt_of_le_of_ne (hbd k (isNat_of_isInt hk)).2.1 hne)⟩
  refine ⟨fun _ => kob, ⟨isInt_zero, seriesConv_of_le hconv (fun n => ?_) (fun n => ?_)⟩, kob⟩
  · exact (ord_term_bounds (hbd n ⟨n, rfl⟩).2.1).1
  · exact (ord_term_bounds (hbd n ⟨n, rfl⟩).2.1).2

theorem meaningful11_holds : meaningful11 := by
  intro F a ha b hb
  refine ⟨fun x hx => ⟨hx, fun _ => ⟨⟨hx, hx⟩, fun _ => hx⟩⟩, fun hbd =>
    ⟨fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, fun hconv =>
    ⟨⟨fun _ x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, ⟨isInt_zero, hconv⟩,
      fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩⟩, fun _ =>
    ⟨fun x hx y hy => ⟨⟨hx, hy⟩, fun _ _ => ⟨hy, hx⟩⟩, fun _ u v => ord_part hbd hconv u v⟩⟩⟩⟩

/-- `meaningful12` follows from `claim11` (the construction is a copula). -/
theorem meaningful12_of (h11 : claim11) : meaningful12 := by
  intro F a ha b hb
  refine ⟨fun x hx => ⟨hx, fun _ => ⟨⟨hx, hx⟩, fun _ => hx⟩⟩, fun hbd =>
    ⟨fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, fun hconv =>
    ⟨⟨fun _ x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, ⟨isInt_zero, hconv⟩,
      fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩⟩, fun hsum =>
    ⟨fun x hx y hy => ⟨⟨hx, hy⟩, fun _ _ => ⟨hy, hx⟩⟩, fun hdisj =>
    ⟨fun u v => ord_part hbd hconv u v, fun hrep => ?_⟩⟩⟩⟩⟩
  have hc := (h11 F a ha b hb hbd hconv hsum hdisj hrep).1
  refine ⟨⟨hc, hc⟩, fun _ => ⟨hc, fun _ x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩,
    ⟨isInt_zero, seriesConv_of_le hconv (fun n => sq_nonneg _) (fun n => ?_)⟩,
    fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩⟩⟩
  have h := hbd n ⟨n, rfl⟩
  nlinarith [h.1, h.2.1, h.2.2]

theorem meaningful13_of (h11 : claim11) : meaningful13 := by
  intro F a ha b hb
  exact ⟨fun x hx => ⟨hx, fun _ => ⟨⟨hx, hx⟩, fun _ => hx⟩⟩, fun hbd =>
    ⟨fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, fun hconv =>
    ⟨⟨fun _ x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, ⟨isInt_zero, hconv⟩,
      fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩⟩, fun hsum =>
    ⟨fun x hx y hy => ⟨⟨hx, hy⟩, fun _ _ => ⟨hy, hx⟩⟩, fun hdisj =>
    ⟨fun u v => ord_part hbd hconv u v, fun hrep =>
      (h11 F a ha b hb hbd hconv hsum hdisj hrep).1⟩⟩⟩⟩⟩

theorem meaningful14_of (h11 : claim11) : meaningful14 := by
  intro F a ha b hb
  exact ⟨fun x hx => ⟨hx, fun _ => ⟨⟨hx, hx⟩, fun _ => hx⟩⟩, fun hbd =>
    ⟨fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, fun hconv =>
    ⟨⟨fun _ x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩, ⟨isInt_zero, hconv⟩,
      fun x hx => ⟨isNat_of_isInt hx, isNat_of_isInt hx⟩⟩, fun hsum =>
    ⟨fun x hx y hy => ⟨⟨hx, hy⟩, fun _ _ => ⟨hy, hx⟩⟩, fun hdisj =>
    ⟨fun u v => ord_part hbd hconv u v, fun hrep =>
      ⟨(h11 F a ha b hb hbd hconv hsum hdisj hrep).1, (h11 F a ha b hb hbd hconv hsum hdisj hrep).1⟩⟩⟩⟩⟩⟩

end Papers.Rockel2026XiTau.Source.Bridge
