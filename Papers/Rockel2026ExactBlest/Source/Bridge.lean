import Papers.Rockel2026ExactBlest.Source.Article
import Papers.Rockel2026ExactBlest.ExactBlestPaperParams

/-! # The article's statements and the formalization of its results

The article is read by Leanify with the field `unitsquare`: a copula is a function
`[0,1] → [0,1] → ℝ` that is the distribution function of a probability measure on the square
with uniform marginals. The formalization of the results (`ExactBlest*.lean`, on the library
`Copula`) has a copula as a probability measure on `Fin 2 → [0,1]` with uniform marginals.
This file relates the two: `toLF C` is the distribution function of `C`, every copula of the
article is one, and the quantities of the article are those of the formalization. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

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

/-! ## The quantities -/

open Papers.Rockel2026XiBlest

theorem nu_toLF (C : Copula 2) : nu (toLF C) = blestNu C := by
  rw [blest_integral_formula]
  rfl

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

theorem eta_toLF (C : Copula 2) : eta (toLF C) = Papers.Rockel2026ExactBlest.eta C := by
  show (nu (toLF C) + nu (transpose (toLF C))) / 2 = _
  rw [transpose_toLF, nu_toLF, nu_toLF]
  rfl

/-! ## The basic copulas and the reflections -/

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

theorem projIcc_one_sub (u : I) (h : (0 : ℝ) ≤ 1) : Set.projIcc (0 : ℝ) 1 h (1 - (u : ℝ)) = unitInterval.symm u := by
  rw [Set.projIcc_of_mem h ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
  rfl

theorem survival_toLF (C : Copula 2) : survival (toLF C) = toLF C.survivalCopula := by
  funext u v
  show (u : ℝ) + v - 1 + toLF C (Set.projIcc 0 1 _ (1 - (u : ℝ))) (Set.projIcc 0 1 _ (1 - (v : ℝ))) = _
  rw [projIcc_one_sub, projIcc_one_sub]
  exact (Copula.cdf_survivalCopula C u v).symm

theorem reflections_toLF (C : Copula 2) : reflections (toLF C) = toLF (C.reflect {0}) := by
  funext u v
  show (v : ℝ) - toLF C (Set.projIcc 0 1 _ (1 - (u : ℝ))) v = _
  rw [projIcc_one_sub]
  exact (Copula.cdf_reflect_first C u v).symm

theorem Star2_toLF (C : Copula 2) : Star2 (toLF C) = toLF (C.reflect {1}) := by
  funext u v
  show (u : ℝ) - toLF C u (Set.projIcc 0 1 _ (1 - (v : ℝ))) = _
  rw [projIcc_one_sub]
  exact (Copula.cdf_reflect_second C u v).symm

theorem copulas_transpose {F : I → I → ℝ} (h : copulas F) : copulas (transpose F) := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [transpose_toLF]; exact copulas_toLF _

theorem copulas_survival {F : I → I → ℝ} (h : copulas F) : copulas (survival F) := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [survival_toLF]; exact copulas_toLF _

theorem copulas_reflections {F : I → I → ℝ} (h : copulas F) : copulas (reflections F) := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [reflections_toLF]; exact copulas_toLF _

theorem copulas_Star2 {F : I → I → ℝ} (h : copulas F) : copulas (Star2 F) := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [Star2_toLF]; exact copulas_toLF _

/-! ## The claims of Section 2 -/

theorem claim0 : claim0 := copulas_M
theorem claim1 : claim1 := copulas_W
theorem claim2 : claim2 := copulas_Pi

theorem claim3 : claim3 := by
  show nu M = 1
  rw [M_eq, nu_toLF]; exact Papers.Rockel2026ExactBlest.nu_normalization.1

theorem claim4 : claim4 := by
  show nu W = -1
  rw [W_eq, nu_toLF]; exact Papers.Rockel2026ExactBlest.nu_normalization.2.1

theorem claim5 : claim5 := by
  show nu Pi = 0
  rw [Pi_eq, nu_toLF]; exact Papers.Rockel2026ExactBlest.nu_normalization.2.2

theorem claim11 : claim11 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [survival_toLF, rho_toLF, rho_toLF, nu_toLF, nu_toLF, eta_toLF, eta_toLF]
  exact ⟨Copula.spearmanRho_survivalCopula C, Papers.Rockel2026ExactBlest.nu_survival C, Papers.Rockel2026ExactBlest.eta_survival C⟩

theorem claim12 : claim12 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [reflections_toLF, rho_toLF, rho_toLF, nu_toLF, nu_toLF]
  exact ⟨Copula.spearmanRho_reflect_first C, Papers.Rockel2026ExactBlest.nu_reflect_first C⟩

theorem claim13 : claim13 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [Star2_toLF, rho_toLF, rho_toLF, nu_toLF, nu_toLF, eta_toLF, eta_toLF]
  refine ⟨Copula.spearmanRho_reflect_second C, blest_reflect_second C, ?_⟩
  rw [Papers.Rockel2026ExactBlest.eta_reflect_second]
  unfold Papers.Rockel2026ExactBlest.eta
  ring

theorem claim14 : claim14 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [survival_toLF, rho_toLF, nu_toLF, nu_toLF, Papers.Rockel2026ExactBlest.nu_survival]
  ring

theorem claim25 : claim25 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [rho_toLF, nu_toLF]
  exact Papers.Rockel2026ExactBlest.nu_rho_bound C

/-! ## The boundary function `Φ` and the region of `(ρ, ν)` -/

theorem Phi_eq {r : ℝ} (hr : -1 ≤ r ∧ r ≤ 1) : Phi r = Papers.Rockel2026ExactBlest.rhoBoundary r := by
  unfold Phi Papers.Rockel2026ExactBlest.rhoBoundary
  by_cases h0 : 0 ≤ r
  · rw [ite_eq_left h0]
    by_cases hz : r ≤ 0
    · have : r = 0 := le_antisymm hz h0
      subst this
      norm_num
    · rw [ite_eq_right (fun h => hz h.2), ite_eq_left ⟨h0, hr.2⟩]
  · rw [ite_eq_right h0, ite_eq_left ⟨hr.1, le_of_lt (not_le.mp h0)⟩]

theorem rhoBoundary_mem {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : Papers.Rockel2026ExactBlest.rhoBoundary r ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨c, hc, -⟩ := Papers.Rockel2026ExactBlest.paperD_parameter_exists_unique r hr
  have h := Papers.Rockel2026ExactBlest.paperD_on_boundary c
  rw [hc] at h
  rw [← h]; exact blest_mem_Icc _

theorem claim17 : claim17 := by
  intro r hr
  rw [Phi_eq hr]
  exact rhoBoundary_mem hr

theorem claim18 : claim18 := by
  intro r hr
  rw [Phi_eq hr, Phi_eq ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  exact Papers.Rockel2026ExactBlest.rhoBoundary_reflect r

theorem claim19 : claim19 := by
  intro r n
  rw [exists_copulas (P := fun F => rho F = r ∧ nu F = n)]
  simp only [rho_toLF, nu_toLF]
  rw [Papers.Rockel2026ExactBlest.rho_fibre_complete]
  constructor
  · rintro ⟨hr, hn⟩
    have hr' : -1 ≤ r ∧ r ≤ 1 := hr
    have hb := rhoBoundary_mem hr
    have hb' := rhoBoundary_mem (r := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hrefl := Papers.Rockel2026ExactBlest.rhoBoundary_reflect r
    rw [Phi_eq hr']
    exact ⟨⟨hr', by linarith [hn.1, hb'.2], by linarith [hn.2, hb.2]⟩, hn.1, hn.2⟩
  · rintro ⟨⟨hr, -⟩, h1, h2⟩
    rw [Phi_eq hr] at h1 h2
    exact ⟨hr, h1, h2⟩

theorem claim20 : claim20 := by
  intro r hr
  obtain ⟨c, hc, -⟩ := Papers.Rockel2026ExactBlest.paperD_parameter_exists_unique r hr
  have hb := Papers.Rockel2026ExactBlest.paperD_on_boundary c
  rw [hc] at hb
  refine ⟨toLF (Papers.Rockel2026ExactBlest.paperD c), copulas_toLF _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rho_toLF, hc]
  · rw [nu_toLF, hb, Phi_eq hr]
  · intro G hG hGr hGn
    obtain ⟨C, rfl⟩ := exists_toLF hG
    rw [rho_toLF] at hGr
    rw [nu_toLF, Phi_eq hr] at hGn
    congr 1
    exact Papers.Rockel2026ExactBlest.paper_rho_upper_unique c C (hGr.trans hc.symm) (by rw [hGn, hGr])
  · rw [survival_toLF]; exact copulas_toLF _
  · rw [survival_toLF, rho_toLF, Copula.spearmanRho_survivalCopula, hc]
  · rw [survival_toLF, nu_toLF, Papers.Rockel2026ExactBlest.nu_survival, hc, hb, Phi_eq hr]
  · intro G hG hGrn
    obtain ⟨C, rfl⟩ := exists_toLF hG
    rw [rho_toLF, nu_toLF, Phi_eq hr] at hGrn
    rw [survival_toLF]
    congr 1
    exact Papers.Rockel2026ExactBlest.paper_rho_lower_unique c C (hGrn.1.trans hc.symm) (by rw [hGrn.2, hGrn.1])

/-! ## Affinity -/

theorem smul_add_toLF (C₁ C₂ : Copula 2) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) • toLF C₁ + t • toLF C₂ = toLF (C₂.mix C₁ ⟨t, h0, h1⟩) := by
  funext u v
  show (1 - t) * C₁.cdf ![u, v] + t * C₂.cdf ![u, v] = (C₂.mix C₁ ⟨t, h0, h1⟩).cdf ![u, v]
  rw [Copula.cdf_mix]
  ring

theorem claim8 : claim8 := by
  intro F₁ F₂ h₁ h₂ t h0 h1
  obtain ⟨C₁, rfl⟩ := exists_toLF h₁
  obtain ⟨C₂, rfl⟩ := exists_toLF h₂
  rw [smul_add_toLF C₁ C₂ t h0 h1, rho_toLF, rho_toLF, rho_toLF, Copula.spearmanRho_mix]
  ring

theorem claim9 : claim9 := by
  intro F₁ F₂ h₁ h₂ t h0 h1
  obtain ⟨C₁, rfl⟩ := exists_toLF h₁
  obtain ⟨C₂, rfl⟩ := exists_toLF h₂
  rw [smul_add_toLF C₁ C₂ t h0 h1, nu_toLF, nu_toLF, nu_toLF, blest_mix]
  ring

theorem transpose_mix (C D : Copula 2) (a : I) : (C.mix D a).transpose = C.transpose.mix D.transpose a := by
  apply Copula.ext_cdf_two
  intro u v
  rw [Copula.cdf_transpose, Copula.cdf_mix, Copula.cdf_mix, Copula.cdf_transpose, Copula.cdf_transpose]

theorem claim10 : claim10 := by
  intro F₁ F₂ h₁ h₂ t h0 h1
  obtain ⟨C₁, rfl⟩ := exists_toLF h₁
  obtain ⟨C₂, rfl⟩ := exists_toLF h₂
  rw [smul_add_toLF C₁ C₂ t h0 h1, eta_toLF, eta_toLF, eta_toLF]
  unfold Papers.Rockel2026ExactBlest.eta
  rw [transpose_mix, blest_mix, blest_mix]
  ring

/-! ## Copulas associated with the laws of `(X, T(X))` and `(T(Z), Z)` -/

theorem toMeasure_eq_map_survival (C : Copula 2) :
    C.toMeasure = C.survivalCopula.toMeasure.map (Copula.reflectPoint Finset.univ) := by
  conv_lhs => rw [← Copula.survivalCopula_survivalCopula C]
  rfl

/-- If the survival copula of `C` is the law of `(X, T(X))`, then `C` is the copula
associated with that law, as the article says it. -/
theorem copulaOfCoupling_graph {T : I → I} (hT : Measurable T) (C : Copula 2)
    (h : C.survivalCopula.toMeasure = (volume : Measure I).map (fun x => ![x, T x])) :
    copulaOfCoupling (fun A => Leanify.Prelude.leb (fun x => A x (T x))) = toLF C := by
  funext u v
  have hm : Measurable (fun x : I => ![x, T x]) :=
    Measurable.of_eval fun i => by fin_cases i <;> simp <;> fun_prop
  show (volume {x : I | unitInterval.symm u ≤ x ∧ unitInterval.symm v ≤ T x}).toReal = C.toMeasure.real (Iic ![u, v])
  rw [toMeasure_eq_map_survival, h, Measure.real,
    Measure.map_apply (Copula.measurable_reflectPoint _) measurableSet_Iic,
    Measure.map_apply hm ((Copula.measurable_reflectPoint _) measurableSet_Iic)]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic, Pi.le_def, Fin.forall_fin_two, Copula.reflectPoint, Finset.mem_univ,
    ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
  exact and_congr unitInterval.symm_le_comm unitInterval.symm_le_comm

/-- If the survival copula of `C` is the law of `(T(Z), Z)`, then `C` is the copula
associated with that law. -/
theorem copulaOfCoupling_graph' {T : I → I} (hT : Measurable T) (C : Copula 2)
    (h : C.survivalCopula.toMeasure = (volume : Measure I).map (fun z => ![T z, z])) :
    copulaOfCoupling (fun A => Leanify.Prelude.leb (fun z => A (T z) z)) = toLF C := by
  funext u v
  have hm : Measurable (fun z : I => ![T z, z]) :=
    Measurable.of_eval fun i => by fin_cases i <;> simp <;> fun_prop
  show (volume {z : I | unitInterval.symm u ≤ T z ∧ unitInterval.symm v ≤ z}).toReal = C.toMeasure.real (Iic ![u, v])
  rw [toMeasure_eq_map_survival, h, Measure.real,
    Measure.map_apply (Copula.measurable_reflectPoint _) measurableSet_Iic,
    Measure.map_apply hm ((Copula.measurable_reflectPoint _) measurableSet_Iic)]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic, Pi.le_def, Fin.forall_fin_two, Copula.reflectPoint, Finset.mem_univ,
    ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
  exact and_congr unitInterval.symm_le_comm unitInterval.symm_le_comm

/-! ## The family `D_c` -/

/-- The rank map `ζ_c` of the article is the length of an interval. -/
theorem zeta_eq (c x : I) :
    zeta c x = min 1 ((unitInterval.symm c : ℝ) + |(x : ℝ) - unitInterval.symm c|) -
      max 0 ((unitInterval.symm c : ℝ) - |(x : ℝ) - unitInterval.symm c|) := by
  set a : ℝ := (unitInterval.symm c : ℝ) with ha
  have hac : a = 1 - c := unitInterval.coe_symm_eq c
  set r : ℝ := |(x : ℝ) - a| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have ha0 : 0 ≤ a := (unitInterval.symm c).2.1
  have ha1 : a ≤ 1 := (unitInterval.symm c).2.2
  let l : I := ⟨max 0 (a - r), le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  let h : I := ⟨min 1 (a + r), le_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hset : {y : I | |(y : ℝ) + c - 1| ≤ |(x : ℝ) + c - 1|} = Icc l h := by
    ext y
    have e1 : (y : ℝ) + c - 1 = y - a := by rw [hac]; ring
    have e2 : (x : ℝ) + c - 1 = x - a := by rw [hac]; ring
    simp only [mem_ofPred_eq, mem_Icc, e1, e2, ← hr, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Subtype.coe_le_coe.mp (max_le y.2.1 (by linarith)), Subtype.coe_le_coe.mp (le_min y.2.2 (by linarith))⟩
    · rintro ⟨h1, h2⟩
      have h1' : max 0 (a - r) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr h1
      have h2' : (y : ℝ) ≤ min 1 (a + r) := Subtype.coe_le_coe.mpr h2
      exact ⟨by linarith [le_max_right 0 (a - r)], by linarith [min_le_right 1 (a + r)]⟩
  show (volume {y : I | |(y : ℝ) + c - 1| ≤ |(x : ℝ) + c - 1|}).toReal = _
  rw [hset, unitInterval.volume_Icc, ENNReal.toReal_ofReal]
  have : max 0 (a - r) ≤ min 1 (a + r) := le_min (max_le (by norm_num) (by linarith)) (max_le (by linarith) (by linarith))
  show 0 ≤ min 1 (a + r) - max 0 (a - r)
  linarith

theorem zeta_eq_quadraticRank (c : I) (h01 : (0 : ℝ) ≤ 1) :
    (fun x : I => Set.projIcc (0 : ℝ) 1 h01 (zeta c x)) = Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) := by
  funext x
  have hq : (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) x : ℝ) = zeta c x := by
    rw [zeta_eq]
    exact Papers.Rockel2026ExactBlest.quadratic_cdf_at_score (unitInterval.symm c) x
  rw [← hq, Set.projIcc_of_mem h01 (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) x).2]

theorem D_eq (c : I) : D c = toLF (Papers.Rockel2026ExactBlest.paperD c) := by
  show copulaOfCoupling (gamma fun x : I => Set.projIcc 0 1 _ (zeta c x)) = _
  rw [zeta_eq_quadraticRank]
  exact copulaOfCoupling_graph (Papers.Rockel2026ExactBlest.quadraticRank_uniform _).measurable _ (Papers.Rockel2026ExactBlest.paperD_graph_law c)

theorem copulas_D (c : I) : copulas (D c) := D_eq c ▸ copulas_toLF _

theorem projIcc_coe (u : I) (h : (0 : ℝ) ≤ 1) : Set.projIcc (0 : ℝ) 1 h (u : ℝ) = u :=
  Set.projIcc_of_mem h u.2

theorem projIcc_half (h : (0 : ℝ) ≤ 1) : Set.projIcc (0 : ℝ) 1 h (1 / 2) = Copula.unitHalf :=
  Set.projIcc_of_mem h ⟨by norm_num, by norm_num⟩

theorem claim21 : claim21 := by
  intro c x hx
  have h := zeta_eq c ⟨x, hx⟩
  have hq := Papers.Rockel2026ExactBlest.quadratic_cdf_at_score (unitInterval.symm c) ⟨x, hx⟩
  have hm := (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) ⟨x, hx⟩).2
  have e : zeta c x = (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) ⟨x, hx⟩ : ℝ) := by
    rw [show zeta c x = zeta c ((⟨x, hx⟩ : I) : ℝ) from rfl, h]
    exact hq.symm
  rw [e]
  exact hm

theorem claim22 : claim22 := by
  intro c
  rw [D_eq, rho_toLF, nu_toLF, (Papers.Rockel2026ExactBlest.paperD_values c).1, (Papers.Rockel2026ExactBlest.paperD_values c).2]
  constructor <;> split_ifs <;> first | rfl | (exfalso; linarith)

theorem claim23 : claim23 := by
  refine ⟨fun c => ?_, fun c c' h => ?_, fun r hr => ?_⟩
  · rw [D_eq, rho_toLF]; exact (Papers.Rockel2026ExactBlest.paperD c).spearmanRho_mem_Icc
  · rw [D_eq, D_eq, rho_toLF, rho_toLF]
    exact Papers.Rockel2026ExactBlest.paperD_strictMono (Subtype.coe_lt_coe.mp h)
  · obtain ⟨c, hc, -⟩ := Papers.Rockel2026ExactBlest.paperD_parameter_exists_unique r hr
    exact ⟨c, by rw [D_eq, rho_toLF]; exact hc⟩

theorem claim24 : claim24 := by
  intro c
  rw [D_eq, rho_toLF, nu_toLF, Phi_eq (Papers.Rockel2026ExactBlest.paperD c).spearmanRho_mem_Icc]
  exact Papers.Rockel2026ExactBlest.paperD_on_boundary c

theorem nu_rho_half :
    blestNu (Papers.Rockel2026ExactBlest.paperD Copula.unitHalf) - (Papers.Rockel2026ExactBlest.paperD Copula.unitHalf).spearmanRho = 1 / 4 ∧
      (Papers.Rockel2026ExactBlest.paperD Copula.unitHalf).spearmanRho = 0 := by
  rw [(Papers.Rockel2026ExactBlest.paperD_values _).1, (Papers.Rockel2026ExactBlest.paperD_values _).2]
  norm_num [Copula.unitHalf]

theorem claim26 : claim26 := by
  refine ⟨⟨fun F hF => ?_, ⟨copulas_D _, ?_⟩, fun F hF h => ?_⟩, ?_⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [rho_toLF, nu_toLF]
    exact (abs_le.mp (Papers.Rockel2026ExactBlest.nu_rho_bound C)).2
  · rw [projIcc_half, D_eq, rho_toLF, nu_toLF]; exact nu_rho_half.1
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [rho_toLF, nu_toLF] at h
    rw [projIcc_half, D_eq]
    congr 1
    exact Papers.Rockel2026ExactBlest.paper_nu_rho_max_unique C h
  · rw [projIcc_half, D_eq, rho_toLF]; exact nu_rho_half.2

theorem claim27 : claim27 := by
  refine ⟨fun F hF => ?_, ⟨copulas_survival (copulas_D _), ?_⟩, fun F hF h => ?_⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [rho_toLF, nu_toLF]
    have := (abs_le.mp (Papers.Rockel2026ExactBlest.nu_rho_bound C)).1
    linarith
  · rw [projIcc_half, D_eq, survival_toLF, rho_toLF, nu_toLF, Papers.Rockel2026ExactBlest.nu_survival,
      Copula.spearmanRho_survivalCopula]
    have := nu_rho_half
    linarith [this.1, this.2]
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [rho_toLF, nu_toLF] at h
    rw [projIcc_half, D_eq, survival_toLF]
    congr 1
    exact Papers.Rockel2026ExactBlest.paper_nu_rho_min_unique C (by rw [h]; norm_num)

/-! ## The families `A_w` and `B_b` -/

theorem T_eq_graphRank (w : I) (h01 : (0 : ℝ) ≤ 1) :
    (fun x : I => Set.projIcc (0 : ℝ) 1 h01 (T w x)) = Papers.Rockel2026ExactBlest.graphRank (unitInterval.symm w) := by
  funext x
  have hq : (Papers.Rockel2026ExactBlest.graphRank (unitInterval.symm w) x : ℝ) = T w x := by
    rw [Papers.Rockel2026ExactBlest.paperT_formula]
    unfold T
    have hx0 := x.2.1
    have hx1 := x.2.2
    by_cases h : (x : ℝ) ≤ 1 - w
    · rw [ite_eq_left h, ite_eq_left ⟨hx0, h⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), ite_eq_left ⟨not_le.mp h, hx1⟩]
  rw [← hq, Set.projIcc_of_mem h01 (Papers.Rockel2026ExactBlest.graphRank (unitInterval.symm w) x).2]

theorem A_eq (w : I) : A w = toLF (Papers.Rockel2026ExactBlest.paperA w) := by
  show copulaOfCoupling (gamma fun x : I => Set.projIcc 0 1 _ (T w x)) = _
  rw [T_eq_graphRank]
  exact copulaOfCoupling_graph (Papers.Rockel2026ExactBlest.measurable_graphRank _) _ (Papers.Rockel2026ExactBlest.paperA_graph_law w)

theorem copulas_A (w : I) : copulas (A w) := A_eq w ▸ copulas_toLF _

theorem R_eq_paperR (b : ℝ) (z : I) : R b z = Papers.Rockel2026ExactBlest.paperR b z := by
  unfold R Papers.Rockel2026ExactBlest.paperR Papers.Rockel2026ExactBlest.Source.z
  have hz0 := z.2.1
  have hz1 := z.2.2
  by_cases h1 : (z : ℝ) ≤ b / (2 * (1 - b))
  · rw [ite_eq_left h1, ite_eq_left ⟨hz0, h1⟩]
  · by_cases h2 : (z : ℝ) ≤ b
    · rw [ite_eq_right (fun h' => h1 h'.2), ite_eq_left ⟨not_le.mp h1, h2⟩, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h' => h1 h'.2), ite_eq_right (fun h' => h2 h'.2), ite_eq_left ⟨not_le.mp h2, hz1⟩,
        ite_eq_right h1, ite_eq_right h2]

theorem R_eq_randomRank (b : I) (hb0 : 0 < (b : ℝ)) (hb : (b : ℝ) < 1 / 2) (h01 : (0 : ℝ) ≤ 1) :
    (fun z : I => Set.projIcc (0 : ℝ) 1 h01 (R b z)) =
      Papers.Rockel2026ExactBlest.randomRank (unitInterval.symm b) (by rw [unitInterval.coe_symm_eq]; linarith)
        (by rw [unitInterval.coe_symm_eq]; linarith) := by
  funext z
  have hq := Papers.Rockel2026ExactBlest.paperR_formula b hb0 hb z
  rw [← R_eq_paperR b z] at hq
  rw [← hq, Set.projIcc_of_mem h01 (Papers.Rockel2026ExactBlest.randomRank _ _ _ z).2]

theorem B_eq (b : I) (hb0 : 0 < (b : ℝ)) (hb : (b : ℝ) < 1 / 2) :
    B (b : ℝ) = toLF (Papers.Rockel2026ExactBlest.paperB b hb.le) := by
  show copulaOfCoupling (gammaUpper fun z : I => Set.projIcc 0 1 _ (R b z)) = _
  rw [R_eq_randomRank b hb0 hb]
  exact copulaOfCoupling_graph' (Papers.Rockel2026ExactBlest.measurable_randomRank _ _ _) _ (Papers.Rockel2026ExactBlest.paperB_graph_law b hb0 hb)

/-- `B_b` of the article for `b ∈ (0, 1/2]`, with `B_{1/2} = A_{1/2}`. -/
theorem B29_eq (b : I) (hb0 : 0 < (b : ℝ)) (hb : (b : ℝ) ≤ 1 / 2) :
    B29 (b : ℝ) = toLF (Papers.Rockel2026ExactBlest.paperB b hb) := by
  unfold B29
  by_cases h : (b : ℝ) < 1 / 2
  · rw [ite_eq_left ⟨hb0, h⟩]; exact B_eq b hb0 h
  · have hbe : (b : ℝ) = 1 / 2 := le_antisymm hb (not_lt.mp h)
    have hb' : b = Copula.unitHalf := Subtype.ext hbe
    subst hb'
    rw [ite_eq_right (fun h' => h h'.2), ite_eq_left hbe, projIcc_half, A_eq, Papers.Rockel2026ExactBlest.paperB_half]

theorem claim37 : claim37 := by
  intro w
  rw [A_eq, nu_toLF, eta_toLF, Papers.Rockel2026ExactBlest.nu_paperA, Papers.Rockel2026ExactBlest.eta_paperA]
  ring

theorem claim36 : claim36 := by
  intro w b hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
  have e := B29_eq ⟨b, hbI⟩ hb.1 hb.2
  change B29 b = _ at e
  refine ⟨by rw [A_eq, eta_toLF, Papers.Rockel2026ExactBlest.eta_paperA], by rw [A_eq, nu_toLF, Papers.Rockel2026ExactBlest.nu_paperA], ⟨?_, rfl⟩, ?_⟩
  · rw [e, eta_toLF, Papers.Rockel2026ExactBlest.eta_paperB]; rfl
  · rw [e, nu_toLF, Papers.Rockel2026ExactBlest.nu_paperB]; rfl

theorem claim42 : claim42 := by
  have e : B29 (1 / 2) = toLF (Papers.Rockel2026ExactBlest.paperB Copula.unitHalf (by norm_num [Copula.unitHalf])) :=
    B29_eq Copula.unitHalf (by norm_num [Copula.unitHalf]) (by norm_num [Copula.unitHalf])
  show eta (B29 (1 / 2)) = -(3 / 4)
  rw [e, eta_toLF, Papers.Rockel2026ExactBlest.eta_paperB]
  norm_num [Papers.Rockel2026ExactBlest.paperEtaB, Copula.unitHalf]

/-! ## The boundary function `Υ` and the region of `(η, ν)` -/

theorem e_eq (b : ℝ) : e b = Papers.Rockel2026ExactBlest.paperEtaB b := rfl

theorem Upsilon_eq {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) : Upsilon x = Papers.Rockel2026ExactBlest.etaGap x := by
  unfold Upsilon
  by_cases h1 : x = -1
  · rw [ite_eq_left h1, h1, Papers.Rockel2026ExactBlest.etaGap_bottom]
  rw [ite_eq_right h1]
  by_cases h2 : -(3 / 4) ≤ x
  · rw [ite_eq_left (show -(3 / 4) ≤ x ∧ x ≤ 1 from ⟨h2, hx.2⟩), Papers.Rockel2026ExactBlest.etaGap, ite_eq_right (show ¬x < -3 / 4 by linarith), Papers.Rockel2026ExactBlest.graphGap]
    rw [show (-(1 / 3) : ℝ) = -1 / 3 by norm_num]
  · have hlt : x < -(3 / 4) := not_le.mp h2
    have hgt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm h1)
    rw [ite_eq_right (fun h => h2 h.1), ite_eq_left ⟨hgt, hlt⟩]
    obtain ⟨b, hb, hb0, hbe, -⟩ := Papers.Rockel2026ExactBlest.paper_eta_random_extremizers x ⟨hgt, by linarith⟩
    have hex : ∃ y : ℝ, ∃ b' : ℝ, (0 < b' ∧ b' < 1 / 2) ∧ e b' = x ∧
        y = b' ^ 3 * (6 * b' ^ 2 - 15 * b' + 8) / (8 * (1 - b') ^ 2) :=
      ⟨_, b, ⟨hb0, hb⟩, hbe, rfl⟩
    obtain ⟨b', hb', hbe', hy⟩ := Classical.epsilon_spec hex
    have hinj := Papers.Rockel2026ExactBlest.paperEtaB_strictMonoOn.injOn
    have hbb : b' = b := hinj ⟨hb'.1.le, hb'.2.le⟩ ⟨hb0.le, hb.le⟩ (hbe'.trans hbe.symm)
    rw [hy, hbb, ← hbe]
    exact (Papers.Rockel2026ExactBlest.etaGap_paperEtaB b hb0 hb).symm

theorem claim32 : claim32 := by
  intro x hx
  rw [Upsilon_eq hx]
  exact Papers.Rockel2026ExactBlest.etaGap_mem x hx

theorem claim33 : claim33 := by
  intro x n
  rw [exists_copulas (P := fun F => eta F = x ∧ nu F = n)]
  simp only [eta_toLF, nu_toLF]
  rw [Papers.Rockel2026ExactBlest.eta_fibre_displayed]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by rw [Upsilon_eq hx]; exact h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, by rw [← Upsilon_eq hx]; exact h⟩

theorem claim34 : claim34 := by
  intro x hx
  obtain ⟨C, hC, hCu⟩ := Papers.Rockel2026ExactBlest.eta_upper_exists_unique x hx
  obtain ⟨C', hC', hCu'⟩ := Papers.Rockel2026ExactBlest.eta_lower_exists_unique x hx
  have hT : C.transpose = C' := hCu' _ ⟨(Papers.Rockel2026ExactBlest.eta_transpose C).trans hC.1, by
    rw [Papers.Rockel2026ExactBlest.nu_transpose, hC.1, hC.2]; ring⟩
  rw [Upsilon_eq hx]
  refine ⟨toLF C, copulas_toLF _, by rw [eta_toLF]; exact hC.1, by rw [nu_toLF]; exact hC.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro G hG h1 h2
    obtain ⟨D, rfl⟩ := exists_toLF hG
    rw [eta_toLF] at h1
    rw [nu_toLF] at h2
    congr 1
    exact hCu D ⟨h1, h2⟩
  · rw [transpose_toLF]; exact copulas_toLF _
  · rw [transpose_toLF, eta_toLF, hT]; exact hC'.1
  · rw [transpose_toLF, nu_toLF, hT]; exact hC'.2
  · intro G hG h
    obtain ⟨D, rfl⟩ := exists_toLF hG
    rw [eta_toLF, nu_toLF] at h
    rw [transpose_toLF, hT]
    congr 1
    exact hCu' D h

theorem claim35 : claim35 := by
  intro b hb
  unfold z
  have h1 : 0 < 2 * (1 - b) := by linarith [hb.2]
  refine ⟨div_pos hb.1 h1, ?_⟩
  rw [div_lt_iff₀ h1]
  nlinarith [hb.1, hb.2]

theorem claim38 : claim38 := by
  intro b hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
  have eB : B29 b = toLF (Papers.Rockel2026ExactBlest.paperB ⟨b, hbI⟩ hb.2) := B29_eq ⟨b, hbI⟩ hb.1 hb.2
  have hr := Papers.Rockel2026ExactBlest.paperEtaB_range ⟨b, hbI⟩ hb.2
  have hr' : -1 ≤ e b ∧ e b ≤ 1 := ⟨hr.1, by have := hr.2; change Papers.Rockel2026ExactBlest.paperEtaB b ≤ -3 / 4 at this; rw [e_eq]; linarith⟩
  rw [eB, nu_toLF, eta_toLF, Upsilon_eq hr', Papers.Rockel2026ExactBlest.paperB_gap]
  by_cases h : b < 1 / 2
  · exact (Papers.Rockel2026ExactBlest.etaGap_paperEtaB b hb.1 h).symm
  · have hbe : b = 1 / 2 := le_antisymm hb.2 (not_lt.mp h)
    subst hbe
    have hw : ((Copula.unitHalf : I) : ℝ) ≤ 1 / 2 := by norm_num [Copula.unitHalf]
    have hg := Papers.Rockel2026ExactBlest.etaGap_graph Copula.unitHalf hw
    have hA : Papers.Rockel2026ExactBlest.familyA Copula.unitHalf = Papers.Rockel2026ExactBlest.paperB Copula.unitHalf (by norm_num [Copula.unitHalf]) := by
      rw [Papers.Rockel2026ExactBlest.paperB_half, Papers.Rockel2026ExactBlest.paperA, Papers.Rockel2026ExactBlest.symm_half]
    rw [hA, Papers.Rockel2026ExactBlest.eta_paperB] at hg
    have g := Papers.Rockel2026ExactBlest.paperB_gap Copula.unitHalf (by norm_num [Copula.unitHalf])
    rw [Papers.Rockel2026ExactBlest.eta_paperB] at g
    exact g.symm.trans hg.symm

/-! ## The asymmetry bounds -/

theorem projIcc_threeQuarter (h : (0 : ℝ) ≤ 1) : Set.projIcc (0 : ℝ) 1 h (3 / 4) = Papers.Rockel2026ExactBlest.threeQuarter :=
  Set.projIcc_of_mem h ⟨by norm_num, by norm_num⟩

theorem claim56 : claim56 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [transpose_toLF, nu_toLF, nu_toLF, eta_toLF]
  have hb := Papers.Rockel2026ExactBlest.nu_eta_bound C
  refine ⟨hb, ?_⟩
  have h2 : blestNu C - blestNu C.transpose = 2 * (blestNu C - Papers.Rockel2026ExactBlest.eta C) := by
    rw [Papers.Rockel2026ExactBlest.nu_transpose]; ring
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

theorem claim58 : claim58 := by
  show eta (A (Set.projIcc 0 1 _ (3 / 4))) = -(5 / 32)
  rw [projIcc_threeQuarter, A_eq, eta_toLF, Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.1]; norm_num

theorem claim59 : claim59 := by
  show nu (A (Set.projIcc 0 1 _ (3 / 4))) = 7 / 128
  rw [projIcc_threeQuarter, A_eq, nu_toLF, Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.2]

theorem claim57 : claim57 := by
  refine ⟨fun F hF => ?_, ⟨copulas_A _, ?_⟩, fun F hF h => ?_⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF, eta_toLF]; exact Papers.Rockel2026ExactBlest.nu_eta_upper C
  · rw [projIcc_threeQuarter, A_eq, nu_toLF, eta_toLF, Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.1,
      Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.2]
    norm_num
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF, eta_toLF] at h
    rw [projIcc_threeQuarter, A_eq, Papers.Rockel2026ExactBlest.paperA_threeQuarter]
    congr 1
    exact Papers.Rockel2026ExactBlest.asymmetry_upper_unique C h

theorem claim60 : claim60 := by
  refine ⟨fun F hF => ?_, ⟨copulas_transpose (copulas_A _), ?_⟩, fun F hF h => ?_⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF, eta_toLF]
    have := (abs_le.mp (Papers.Rockel2026ExactBlest.nu_eta_bound C)).1
    linarith
  · rw [projIcc_threeQuarter, A_eq, transpose_toLF, nu_toLF, eta_toLF, Papers.Rockel2026ExactBlest.eta_transpose,
      Papers.Rockel2026ExactBlest.nu_transpose, Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.1, Papers.Rockel2026ExactBlest.paperA_threeQuarter_values.2]
    norm_num
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF, eta_toLF] at h
    rw [projIcc_threeQuarter, A_eq, transpose_toLF, Papers.Rockel2026ExactBlest.paperA_threeQuarter]
    congr 1
    exact Papers.Rockel2026ExactBlest.asymmetry_lower_unique C (by rw [h]; norm_num)

/-! ## The transposition region and `Λ` -/

theorem Lambda_eq {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) : Lambda x = Papers.Rockel2026ExactBlest.Lambda x := by
  unfold Lambda Papers.Rockel2026ExactBlest.Lambda
  by_cases h1 : x = -1
  · rw [ite_eq_left h1, ite_eq_left (show x ≤ -1 by linarith)]
  have hgt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm h1)
  rw [ite_eq_right h1, ite_eq_right (show ¬x ≤ -1 by linarith)]
  by_cases h2 : -(7 / 8) ≤ x
  · rw [ite_eq_left (show -(7 / 8) ≤ x ∧ x ≤ 1 from ⟨h2, hx.2⟩), ite_eq_right (show ¬x < -7 / 8 by linarith)]
    rfl
  · have hlt : x < -(7 / 8) := not_le.mp h2
    rw [ite_eq_right (show ¬(-(7 / 8) ≤ x ∧ x ≤ 1) from fun h => h2 h.1),
      ite_eq_left (show -1 < x ∧ x < -(7 / 8) from ⟨hgt, hlt⟩)]
    have hlt' : x < -7 / 8 := by linarith
    obtain ⟨b, hb, hbx⟩ := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.surjOn (show x ∈ Ioo (-1 : ℝ) (-7 / 8) from ⟨hgt, hlt'⟩)
    have hex : ∃ y : ℝ, ∃ b' : ℝ, (0 < b' ∧ b' < 1 / 2) ∧ n b' = x ∧ y = -1 + (2 - b') * b' ^ 3 / (1 - b') :=
      ⟨_, b, hb, hbx, rfl⟩
    obtain ⟨b', hb', hbx', hy⟩ := Classical.epsilon_spec hex
    have hbb : b' = b := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.injOn hb' hb (hbx'.trans hbx.symm)
    rw [hy, hbb]
    have hL := Papers.Rockel2026ExactBlest.Lambda_paperNB b hb.1 hb.2
    rw [hbx] at hL
    unfold Papers.Rockel2026ExactBlest.Lambda at hL
    rw [ite_eq_right (show ¬x ≤ -1 by linarith)] at hL
    exact hL.symm

/-- The inverse of `Λ` on `[-1,1]`, as the article's `\Lambda^{-1}` is read. -/
theorem LambdaInv_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (Classical.epsilon fun y : ℝ => (-1 ≤ y ∧ y ≤ 1) ∧ Lambda y = x) = Papers.Rockel2026ExactBlest.LambdaInv x := by
  have hm := Papers.Rockel2026ExactBlest.LambdaInv_mem x hx
  have hex : ∃ y : ℝ, (-1 ≤ y ∧ y ≤ 1) ∧ Lambda y = x :=
    ⟨_, hm, by rw [Lambda_eq hm]; exact Papers.Rockel2026ExactBlest.Lambda_LambdaInv x hx⟩
  obtain ⟨hy, hLy⟩ := Classical.epsilon_spec hex
  rw [Lambda_eq hy] at hLy
  exact Papers.Rockel2026ExactBlest.Lambda_strictMonoOn.injOn hy hm (hLy.trans (Papers.Rockel2026ExactBlest.Lambda_LambdaInv x hx).symm)

theorem claim61 : claim61 := by
  intro x hx
  rw [Lambda_eq hx]
  exact Papers.Rockel2026ExactBlest.Lambda_mapsTo hx

theorem claim62 : claim62 := by
  have key : ∀ x m : ℝ, (-1 ≤ x ∧ x ≤ 1) ∧ -1 ≤ m ∧ m ≤ 1 →
      Upsilon ((x + m) / 2) = Papers.Rockel2026ExactBlest.etaGap ((x + m) / 2) := fun x m h =>
    Upsilon_eq ⟨by linarith [h.1.1, h.2.1], by linarith [h.1.2, h.2.2]⟩
  refine ⟨fun x m => ?_, fun x m => ?_⟩
  · rw [exists_copulas (P := fun F => nu F = x ∧ nu (transpose F) = m)]
    simp only [nu_toLF, transpose_toLF]
    rw [Papers.Rockel2026ExactBlest.nu_transpose_fibre_gap]
    constructor
    · rintro ⟨hx, hm, h⟩
      exact ⟨⟨hx, hm⟩, by rw [key x m ⟨hx, hm⟩]; exact h⟩
    · rintro ⟨hxm, h⟩
      exact ⟨hxm.1, hxm.2, by rw [← key x m hxm]; exact h⟩
  · constructor
    · rintro ⟨hxm, h⟩
      rw [key x m hxm] at h
      rw [LambdaInv_eq hxm.1, Lambda_eq hxm.1]
      exact ⟨hxm, (Papers.Rockel2026ExactBlest.gap_band_iff x m hxm.1 hxm.2).mp h⟩
    · rintro ⟨hxm, h⟩
      rw [LambdaInv_eq hxm.1, Lambda_eq hxm.1] at h
      rw [key x m hxm]
      exact ⟨hxm, (Papers.Rockel2026ExactBlest.gap_band_iff x m hxm.1 hxm.2).mpr h⟩

theorem claim63 : claim63 := by
  intro x hx
  rw [LambdaInv_eq hx, Lambda_eq hx]
  have hfib : ∀ C : Copula 2, blestNu C = x →
      Papers.Rockel2026ExactBlest.LambdaInv x ≤ blestNu C.transpose ∧ blestNu C.transpose ≤ Papers.Rockel2026ExactBlest.Lambda x := by
    intro C hC
    have h := (Papers.Rockel2026ExactBlest.nu_transpose_fibre x (blestNu C.transpose)).mp ⟨C, hC, rfl⟩
    exact h.2.2
  obtain ⟨Cmax, hCmax, hmaxu⟩ := Papers.Rockel2026ExactBlest.nu_transpose_max_exists_unique x hx
  obtain ⟨Cmin, hCmin, hminu⟩ := Papers.Rockel2026ExactBlest.nu_transpose_min_exists_unique x hx
  refine ⟨⟨fun F hF h => ?_, toLF Cmax, copulas_toLF _, ?_, ?_, fun G hG h1 h2 => ?_⟩,
    fun F hF h => ?_, toLF Cmin, copulas_toLF _, ?_, ?_, fun G hG h1 h2 => ?_⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF] at h
    rw [transpose_toLF, nu_toLF]
    exact (hfib C h).2
  · rw [nu_toLF]; exact hCmax.1
  · rw [transpose_toLF, nu_toLF]; exact hCmax.2
  · obtain ⟨C, rfl⟩ := exists_toLF hG
    rw [nu_toLF] at h1
    rw [transpose_toLF, nu_toLF] at h2
    congr 1
    exact hmaxu C ⟨h1, h2⟩
  · obtain ⟨C, rfl⟩ := exists_toLF hF
    rw [nu_toLF] at h
    rw [transpose_toLF, nu_toLF]
    exact (hfib C h).1
  · rw [nu_toLF]; exact hCmin.1
  · rw [transpose_toLF, nu_toLF]; exact hCmin.2
  · obtain ⟨C, rfl⟩ := exists_toLF hG
    rw [nu_toLF] at h1
    rw [transpose_toLF, nu_toLF] at h2
    congr 1
    exact hminu C ⟨h1, h2⟩

theorem claim65 : claim65 := by
  show nu (transpose W) = Lambda (-1)
  rw [W_eq, transpose_toLF, nu_toLF, Lambda_eq ⟨le_refl _, by norm_num⟩,
    Papers.Rockel2026ExactBlest.nu_transpose_neg_one_values.1, Papers.Rockel2026ExactBlest.nu_transpose_neg_one_values.2.2]

theorem claim66 : claim66 := by
  intro w hw
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
  rw [Set.projIcc_of_mem _ hwI, A_eq, transpose_toLF, nu_toLF, Papers.Rockel2026ExactBlest.nu_transpose_paperA]

theorem claim67 : claim67 := by
  intro w hw
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
  have h4 : (1 / 2 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw.1 4
  have h4' : w ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hw.1]) hw.2
  have hr : -1 ≤ 2 * w ^ 4 - 1 ∧ 2 * w ^ 4 - 1 ≤ 1 := ⟨by nlinarith, by linarith⟩
  rw [Set.projIcc_of_mem _ hwI, A_eq, nu_toLF, Lambda_eq hr]
  have hs : ((unitInterval.symm (⟨w, hwI⟩ : I) : I) : ℝ) ≤ 1 / 2 := by
    rw [unitInterval.coe_symm_eq]; show 1 - w ≤ 1 / 2; linarith [hw.1]
  have h := Papers.Rockel2026ExactBlest.Lambda_familyA (unitInterval.symm ⟨w, hwI⟩) hs
  have ht := Papers.Rockel2026ExactBlest.nu_transpose_paperA ⟨w, hwI⟩
  unfold Papers.Rockel2026ExactBlest.paperA at ht ⊢
  rw [ht] at h
  exact h.symm

theorem claim68 : claim68 := by
  intro b hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
  have eB : B29 b = toLF (Papers.Rockel2026ExactBlest.paperB ⟨b, hbI⟩ hb.2.le) := B29_eq ⟨b, hbI⟩ hb.1 hb.2.le
  rw [eB, transpose_toLF, nu_toLF, Papers.Rockel2026ExactBlest.nu_transpose_paperB]
  rfl

theorem claim69 : claim69 := by
  intro b hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
  have eB : B29 b = toLF (Papers.Rockel2026ExactBlest.paperB ⟨b, hbI⟩ hb.2.le) := B29_eq ⟨b, hbI⟩ hb.1 hb.2.le
  have hmem := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.mapsTo (show b ∈ Ioo (0 : ℝ) (1 / 2) from hb)
  have hr : -1 ≤ n b ∧ n b ≤ 1 := ⟨hmem.1.le, by have := hmem.2; change Papers.Rockel2026ExactBlest.paperNB b < -7 / 8 at this; show Papers.Rockel2026ExactBlest.paperNB b ≤ 1; linarith⟩
  rw [eB, nu_toLF, Papers.Rockel2026ExactBlest.nu_paperB, Lambda_eq hr]
  exact (Papers.Rockel2026ExactBlest.Lambda_paperNB b hb.1 hb.2).symm

theorem claim70 : claim70 := by
  intro F hF
  obtain ⟨h1, h2, h3⟩ := claim13 F hF
  rw [h2, h3]
  exact ⟨rfl, by ring⟩

/-! ## Lemma 4.1: the coefficients along the families -/

theorem claim39 : claim39 := by
  refine ⟨fun w w' h => ?_, fun b b' hb hb' h => ?_⟩
  · rw [A_eq, A_eq, eta_toLF, eta_toLF]
    exact Papers.Rockel2026ExactBlest.eta_paperA_strictMono (Subtype.coe_lt_coe.mp h)
  · have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
    have hbI' : b' ∈ Icc (0 : ℝ) 1 := ⟨hb'.1.le, by linarith [hb'.2]⟩
    rw [show B29 b = _ from B29_eq ⟨b, hbI⟩ hb.1 hb.2, show B29 b' = _ from B29_eq ⟨b', hbI'⟩ hb'.1 hb'.2,
      eta_toLF, eta_toLF, Papers.Rockel2026ExactBlest.eta_paperB, Papers.Rockel2026ExactBlest.eta_paperB]
    exact Papers.Rockel2026ExactBlest.paperEtaB_strictMonoOn ⟨hb.1.le, hb.2⟩ ⟨hb'.1.le, hb'.2⟩ h

theorem claim40 : claim40 := by
  refine ⟨fun w hw => ?_, fun x hx => ?_⟩
  · have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
    rw [Set.projIcc_of_mem _ hwI, A_eq, eta_toLF]
    have h := Papers.Rockel2026ExactBlest.paperA_eta_range ⟨w, hwI⟩ hw.1
    exact ⟨by linarith [h.1], h.2⟩
  · obtain ⟨w, -, hw, he, -⟩ := Papers.Rockel2026ExactBlest.paper_eta_graph_extremizers x ⟨by linarith [hx.1], hx.2⟩
    refine ⟨w, ⟨hw, w.2.2⟩, ?_⟩
    rw [projIcc_coe, A_eq, eta_toLF]
    exact he

theorem claim41 : claim41 := by
  refine ⟨fun b hb => ?_, fun x hx => ?_⟩
  · have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
    rw [show B29 b = _ from B29_eq ⟨b, hbI⟩ hb.1 hb.2, eta_toLF, Papers.Rockel2026ExactBlest.eta_paperB]
    have h := Papers.Rockel2026ExactBlest.paperEtaB_range ⟨b, hbI⟩ hb.2
    have h0 := Papers.Rockel2026ExactBlest.paperEtaB_strictMonoOn (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) from ⟨le_refl _, by norm_num⟩)
      (show b ∈ Icc (0 : ℝ) (1 / 2) from ⟨hb.1.le, hb.2⟩) hb.1
    rw [Papers.Rockel2026ExactBlest.paperEtaB_endpoints.2.1] at h0
    exact ⟨h0, by linarith [h.2]⟩
  · by_cases hlt : x < -(3 / 4)
    · obtain ⟨b, hb, hb0, -, he, -⟩ := Papers.Rockel2026ExactBlest.paper_eta_random_extremizers x ⟨hx.1, by linarith⟩
      refine ⟨b, ⟨hb0, hb.le⟩, ?_⟩
      rw [show B29 (b : ℝ) = _ from B29_eq b hb0 hb.le, eta_toLF]
      exact he
    · have hxe : x = -(3 / 4) := le_antisymm hx.2 (not_lt.mp hlt)
      exact ⟨1 / 2, ⟨by norm_num, le_refl _⟩, by rw [hxe]; exact claim42⟩

end Papers.Rockel2026ExactBlest.Source.Bridge
