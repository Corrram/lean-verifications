import Papers.Rockel2026ExactBlest.Source.Bridge2
import Papers.Rockel2026ExactBlest.ExactBlestClaims

/-! # The article's statements and the formalization of its results, continued:
the dual-certificate lemma, the rearrangement inequality, and the limit of `η(B_b)` -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

/-! ## Couplings as copulas -/

/-- The copula whose measure is the measure of a coupling. -/
noncomputable def ofCoupling (γ : (I → I → Prop) → ℝ) (h : Gamma γ) : Copula 2 where
  measure := ⟨(measureOfSetFn γ).map MeasurableEquiv.finTwoArrow.symm, by
    have := measureOfSetFn_prob h.1
    exact (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.finTwoArrow.symm.measurable.aemeasurable).mpr inferInstance⟩
  marginal_eq := by
    intro i
    have := measureOfSetFn_prob h.1
    show ((measureOfSetFn γ).map MeasurableEquiv.finTwoArrow.symm).map (fun x => x i) = volume
    rw [Measure.map_map (measurable_pi_apply i) MeasurableEquiv.finTwoArrow.symm.measurable]
    fin_cases i
    · exact measureOfSetFn_map_fst h
    · exact measureOfSetFn_map_snd h

theorem toMeasure_ofCoupling (γ : (I → I → Prop) → ℝ) (h : Gamma γ) :
    (ofCoupling γ h).toMeasure = (measureOfSetFn γ).map MeasurableEquiv.finTwoArrow.symm := rfl

theorem couplingExpectation_eq (γ : (I → I → Prop) → ℝ) (h : Gamma γ) (f : I → I → ℝ) :
    couplingExpectation γ f = ∫ p, f (p 0) (p 1) ∂(ofCoupling γ h).toMeasure := by
  rw [toMeasure_ofCoupling, integral_map_equiv]
  rfl

theorem coupling_apply (γ : (I → I → Prop) → ℝ) (h : Gamma γ) (A : I → I → Prop)
    (hA : MeasurableSet {p : I × I | A p.1 p.2}) :
    γ A = ((ofCoupling γ h).toMeasure {p : Fin 2 → I | A (p 0) (p 1)}).toReal := by
  rw [toMeasure_ofCoupling, MeasurableEquiv.map_apply, measureOfSetFn_apply h.1 A hA]
  rfl

/-! ## The dual-certificate lemma, part (a) -/

section Dual
variable {c : I → I → ℝ} {φ ψ : I → ℝ}

theorem dual_core (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ)
    (hΔ : ∀ x z : I, 0 ≤ Delta c φ ψ x z) (C : Copula 2) :
    (∫ p, c (p 0) (p 1) ∂C.toMeasure) ≤ (∫ u : I, φ u) + (∫ u : I, ψ u) ∧
      ((∫ p, c (p 0) (p 1) ∂C.toMeasure) = (∫ u : I, φ u) + (∫ u : I, ψ u) ↔
        ∀ᵐ p ∂C.toMeasure, K c φ ψ (p 0) (p 1)) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hproj : Continuous (fun x : ℝ => (Set.projIcc (0 : ℝ) 1 h01 x : I)) := continuous_projIcc
  have hpair : Continuous (fun p : ℝ × ℝ =>
      ((Set.projIcc (0 : ℝ) 1 h01 p.1, Set.projIcc (0 : ℝ) 1 h01 p.2) : I × I)) :=
    (hproj.comp continuous_fst).prodMk (hproj.comp continuous_snd)
  have hc' : Continuous (Function.uncurry fun x z : ℝ => c (Set.projIcc 0 1 h01 x) (Set.projIcc 0 1 h01 z)) :=
    (show Continuous (fun p : I × I => c p.1 p.2) from hc).comp hpair
  have hφ' : Continuous (fun x : ℝ => φ (Set.projIcc 0 1 h01 x)) :=
    (show Continuous φ from hφ).comp hproj
  have hψ' : Continuous (fun x : ℝ => ψ (Set.projIcc 0 1 h01 x)) :=
    (show Continuous ψ from hψ).comp hproj
  have h := Papers.Rockel2026ExactBlest.dual_certificate C _ _ _ hc' hφ' hψ' (fun x hx z hz => by
    have := hΔ ⟨x, hx⟩ ⟨z, hz⟩
    rw [Set.projIcc_of_mem h01 hx, Set.projIcc_of_mem h01 hz]
    unfold Delta at this
    linarith)
  simp only [projIcc_coe] at h
  refine ⟨h.1, h.2.trans ?_⟩
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_)
  show φ (p 0) + ψ (p 1) = c (p 0) (p 1) ↔ φ (p 0) + ψ (p 1) - c (p 0) (p 1) = 0
  exact sub_eq_zero.symm

theorem measurableSet_K (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ) :
    MeasurableSet {p : I × I | K c φ ψ p.1 p.2} := by
  have hf : Continuous (fun p : I × I => φ p.1 + ψ p.2 - c p.1 p.2) :=
    (((show Continuous φ from hφ).comp continuous_fst).add ((show Continuous ψ from hψ).comp continuous_snd)).sub hc
  exact measurableSet_eq_fun hf.measurable measurable_const

theorem ae_K_iff (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ)
    (γ : (I → I → Prop) → ℝ) (h : Gamma γ) :
    (∀ᵐ p ∂(ofCoupling γ h).toMeasure, K c φ ψ (p 0) (p 1)) ↔ γ (K c φ ψ) = 1 := by
  have hm := measurableSet_K hc hφ hψ
  have hm' : MeasurableSet {p : Fin 2 → I | K c φ ψ (p 0) (p 1)} :=
    MeasurableEquiv.finTwoArrow.measurable hm
  rw [coupling_apply γ h _ hm, ENNReal.toReal_eq_one_iff]
  exact mem_ae_iff_prob_eq_one hm'

theorem claim44 : claim44 := by
  intro c hc φ hφ ψ hψ γ hγ hΔ
  rw [couplingExpectation_eq γ hγ]
  exact (dual_core hc hφ hψ hΔ (ofCoupling γ hγ)).1

theorem claim45 : claim45 := by
  intro c hc φ hφ ψ hψ γ hγ hΔ
  rw [couplingExpectation_eq γ hγ, ← ae_K_iff hc hφ hψ γ hγ]
  exact (dual_core hc hφ hψ hΔ (ofCoupling γ hγ)).2

theorem claim46 : claim46 := by
  intro c hc φ hφ ψ hψ γ hγ hΔ hex
  obtain ⟨γ', hγ', hK'⟩ := hex
  set B : ℝ := (∫ u : I, φ u) + ∫ u : I, ψ u with hB
  have hle : ∀ μ : (I → I → Prop) → ℝ, Gamma μ → couplingExpectation μ (fun x z => c x z) ≤ B :=
    fun μ hμ => claim44 c hc φ hφ ψ hψ μ hμ hΔ
  have hatt : couplingExpectation γ' (fun x z => c x z) = B :=
    (claim45 c hc φ hφ ψ hψ γ' hγ' hΔ).mpr hK'
  have hlub : (∀ y : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ B) ∧
      ∀ y : ℝ, (∀ w : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → B ≤ y :=
    ⟨fun y ⟨μ, hμ, he⟩ => he ▸ hle μ hμ, fun y hy => hy B ⟨γ', hγ', hatt⟩⟩
  have hsp := Classical.epsilon_spec (p := fun s : ℝ =>
    (∀ y : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s) ∧
      ∀ y : ℝ, (∀ w : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s ≤ y)
    ⟨B, hlub⟩
  have heq : (Classical.epsilon fun s : ℝ =>
    (∀ y : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s) ∧
      ∀ y : ℝ, (∀ w : ℝ, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s ≤ y) = B :=
    le_antisymm (hsp.2 B hlub.1) (hlub.2 _ hsp.1)
  rw [heq]
  exact claim45 c hc φ hφ ψ hψ γ hγ hΔ

/-! ## The dual-certificate lemma, part (b) -/

theorem finset_of_finite {N : I → Prop} (hN : finiteSet1 N) :
    ∃ F : Finset ℝ, ∀ x : I, N x → (x : ℝ) ∈ F := by
  classical
  refine ⟨(Set.Finite.toFinset hN).image Subtype.val, fun x hx => ?_⟩
  exact Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset hN).mpr hx, rfl⟩

theorem measurableSet_fin {A : I → I → Prop} (hA : MeasurableSet {p : I × I | A p.1 p.2}) :
    MeasurableSet {p : Fin 2 → I | A (p 0) (p 1)} :=
  MeasurableEquiv.finTwoArrow.measurable hA

theorem graph_core (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ)
    {T : I → I} (hT : Measurable T) {N₁ N₂ : I → Prop} (h1 : finiteSet1 N₁) (h2 : finiteSet1 N₂)
    (hK : ∀ x z : I, K c φ ψ x z → z = T x ∨ N₁ x ∨ N₂ z)
    (γ : (I → I → Prop) → ℝ) (hγ : Gamma γ) (hγK : γ (K c φ ψ) = 1)
    (A : I → I → Prop) (hA : Leanify.Prelude.measurableSet2 A) : γ A = gamma T A := by
  obtain ⟨F₁, hF₁⟩ := finset_of_finite h1
  obtain ⟨F₂, hF₂⟩ := finset_of_finite h2
  have hae := (ae_K_iff hc hφ hψ γ hγ).mpr hγK
  have hm : Measurable (fun u : I => ![u, T u]) := by fun_prop
  have e := Papers.Rockel2026ExactBlest.dual_certificate_graph (ofCoupling γ hγ) T hT F₁ F₂ (by
    filter_upwards [hae] with p hp
    rcases hK _ _ hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hF₁ _ h))
    · exact Or.inr (Or.inr (hF₂ _ h)))
  rw [coupling_apply γ hγ A hA, e, Measure.map_apply hm (measurableSet_fin hA)]
  rfl

theorem graph_core' (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ)
    {T : I → I} (hT : Measurable T) {N₁ N₂ : I → Prop} (h1 : finiteSet1 N₁) (h2 : finiteSet1 N₂)
    (hK : ∀ x z : I, K c φ ψ x z → x = T z ∨ N₁ x ∨ N₂ z)
    (γ : (I → I → Prop) → ℝ) (hγ : Gamma γ) (hγK : γ (K c φ ψ) = 1)
    (A : I → I → Prop) (hA : Leanify.Prelude.measurableSet2 A) : γ A = gammaUpper T A := by
  obtain ⟨F₁, hF₁⟩ := finset_of_finite h1
  obtain ⟨F₂, hF₂⟩ := finset_of_finite h2
  have hae := (ae_K_iff hc hφ hψ γ hγ).mpr hγK
  have hm : Measurable (fun u : I => ![T u, u]) := by fun_prop
  have e := Papers.Rockel2026ExactBlest.dual_certificate_reverse_graph (ofCoupling γ hγ) T hT F₁ F₂ (by
    filter_upwards [hae] with p hp
    rcases hK _ _ hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hF₁ _ h))
    · exact Or.inr (Or.inr (hF₂ _ h)))
  rw [coupling_apply γ hγ A hA, e, Measure.map_apply hm (measurableSet_fin hA)]
  rfl

theorem measurable_le_fst (u : I) : Leanify.Prelude.measurableSet2 (fun x _ : I => x ≤ u) :=
  measurableSet_le measurable_fst measurable_const

theorem measurable_le_snd (v : I) : Leanify.Prelude.measurableSet2 (fun _ z : I => z ≤ v) :=
  measurableSet_le measurable_snd measurable_const

theorem claim47 : claim47 := by
  intro T hT N₁ h1 N₂ h2 c hc φ hφ ψ hψ γ hγ _ hK A hA
  exact graph_core hc hφ hψ hT h1 h2
    (fun x z h => by rcases hK x z h with (h | h) | h; exacts [Or.inl h, Or.inr (Or.inl h.1), Or.inr (Or.inr h.2)])
    γ hγ.1 hγ.2 A hA

theorem claim48 : claim48 := by
  intro T hT N₁ h1 N₂ h2 c hc φ hφ ψ hψ γ hγ _ hK
  have e := graph_core hc hφ hψ hT h1 h2
    (fun x z h => by rcases hK x z h with (h | h) | h; exacts [Or.inl h, Or.inr (Or.inl h.1), Or.inr (Or.inr h.2)])
    γ hγ.1 hγ.2
  refine lebesguePreserving_of_graph hT ⟨fun u => ?_, fun v => ?_⟩
  · exact (e _ (measurable_le_fst u)).symm.trans (hγ.1.2.1 u)
  · exact (e _ (measurable_le_snd v)).symm.trans (hγ.1.2.2 v)

theorem claim49 : claim49 := by
  intro T hT N₁ h1 N₂ h2 c hc φ hφ ψ hψ γ hγ _ hK A hA
  exact graph_core' hc hφ hψ hT h1 h2
    (fun x z h => by rcases hK x z h with (h | h) | h; exacts [Or.inl h, Or.inr (Or.inl h.1), Or.inr (Or.inr h.2)])
    γ hγ.1 hγ.2 A hA

theorem claim50 : claim50 := by
  intro T hT N₁ h1 N₂ h2 c hc φ hφ ψ hψ γ hγ _ hK
  have e := graph_core' hc hφ hψ hT h1 h2
    (fun x z h => by rcases hK x z h with (h | h) | h; exacts [Or.inl h, Or.inr (Or.inl h.1), Or.inr (Or.inr h.2)])
    γ hγ.1 hγ.2
  exact lebesguePreserving_of_graph' hT fun u => (e _ (measurable_le_fst u)).symm.trans (hγ.1.2.1 u)

end Dual

/-! ## The limit of `η(B_b)` as `b → 0` -/

theorem B29_paper {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ C : Copula 2, B29 x = toLF C ∧ Papers.Rockel2026ExactBlest.eta C = Papers.Rockel2026ExactBlest.paperEtaB x := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
  exact ⟨_, B29_eq ⟨x, hxI⟩ hx.1 hx.2, Papers.Rockel2026ExactBlest.eta_paperB ⟨x, hxI⟩ hx.2⟩

theorem domain43 : {x : ℝ | (((0 < x → ¬(2 : ℝ) = 0) ∧ (¬(0 < x ∧ x < 1 / 2) → ¬(2 : ℝ) = 0)) ∧
    (0 < x ∧ x < 1 / 2 ∨ x = 1 / 2)) ∧ copulas (B29 x)} \ {0} = Ioc (0 : ℝ) (1 / 2) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, h⟩, _⟩, _⟩
    rcases h with h | h
    · exact ⟨h.1, h.2.le⟩
    · exact ⟨by linarith, h.le⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨⟨⟨fun _ => by norm_num, fun _ => by norm_num⟩, ?_⟩, ?_⟩, h0.ne'⟩
    · rcases lt_or_eq_of_le h1 with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr h
    · obtain ⟨C, hC, _⟩ := B29_paper ⟨h0, h1⟩
      rw [hC]; exact copulas_toLF C

instance neBot43 : Filter.NeBot (𝓝[Ioc (0 : ℝ) (1 / 2)] 0) := by
  rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num)]; infer_instance

theorem tendsto43 : Filter.Tendsto (fun x : ℝ => eta (B29 x)) (𝓝[Ioc (0 : ℝ) (1 / 2)] 0) (𝓝 (-1)) := by
  have h := Papers.Rockel2026ExactBlest.paperEtaB_endpoints.2.2.mono_left
    (nhdsWithin_mono (0 : ℝ) (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0))
  refine h.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
  obtain ⟨C, hC, hη⟩ := B29_paper hx
  show _ = eta (B29 x)
  rw [hC, eta_toLF, hη]

theorem claim43 : claim43 := Leanify.Prelude.limAt_eq domain43 tendsto43

theorem meaningful43 : meaningful43 := Leanify.Prelude.limAtConv_of domain43 tendsto43

/-! ## The rearrangement inequality -/

section Rearrangement
variable {P : (ℝ → I → Prop) → ℝ}

theorem joint_core (h : jointLaw P) (hu : jointUniformSecond P)
    (hi : jointIntegrable P fun y _ => y)
    (hc : Leanify.Prelude.continuousOn (jointDistFn P) fun _ => True) :
    (jointExpectation P fun y z => y * (z : ℝ)) ≤ (jointExpectation P fun y _ => y * jointDistFn P y) ∧
      ((jointExpectation P fun y z => y * (z : ℝ)) = (jointExpectation P fun y _ => y * jointDistFn P y) ↔
        jointAlmostSurely P fun y z => (z : ℝ) = jointDistFn P y) := by
  have := measureOfJoint_prob h
  have hV := jointUniformSecond_measurePreserving h hu
  have hcdf := (jointDistFn_eq_cdf h).symm
  have hcont : Continuous (ProbabilityTheory.cdf ((measureOfJoint P).map Prod.fst)) := by
    rw [hcdf]
    have : ContinuousOn (jointDistFn P) {x | True} := hc
    rw [Set.ofPred_true] at this
    exact continuousOn_univ.mp this
  have r := Papers.Rockel2026ExactBlest.rearrangement (μ := measureOfJoint P) Prod.fst measurable_fst hi.2 hcont Prod.snd hV
  rw [hcdf] at r
  exact r

theorem claim15 : claim15 := fun _ h => (joint_core h.1 h.2.1 h.2.2.1 h.2.2.2).1
theorem claim16 : claim16 := fun _ h => (joint_core h.1 h.2.1 h.2.2.1 h.2.2.2).2

end Rearrangement

theorem claim64 : claim64 := claim4

end Papers.Rockel2026ExactBlest.Source.Bridge
