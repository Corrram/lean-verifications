import Papers.Rockel2026ExactBlest.Source.Facts

/-! # Well-definedness of the article's definitions that need the formalization

The parametrized branches of `Υ` and `Λ`, the quantile of a continuous distribution
function, the supremum of the dual-certificate lemma, and the measure-preserving maps
`ζ_c`, `T_w` and `R_b`. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

/-- The value of `Υ` on `(-1, -3/4)` is determined by its parametrization. -/
theorem Upsilon_param_unique {y : ℝ} (h : -1 < y ∧ y < -(3 / 4)) :
    ∃ v : ℝ, (∃ b : ℝ, (0 < b ∧ b < 1 / 2) ∧ e b = y ∧ v = b ^ 3 * (6 * b ^ 2 - 15 * b + 8) / (8 * (1 - b) ^ 2)) ∧
      ∀ v' : ℝ, (∃ b : ℝ, (0 < b ∧ b < 1 / 2) ∧ e b = y ∧
        v' = b ^ 3 * (6 * b ^ 2 - 15 * b + 8) / (8 * (1 - b) ^ 2)) → v' = v := by
  obtain ⟨b, hb, hb0, hbe, -⟩ := Papers.Rockel2026ExactBlest.paper_eta_random_extremizers y ⟨h.1, by linarith [h.2]⟩
  refine ⟨_, ⟨b, ⟨hb0, hb⟩, hbe, rfl⟩, fun v' ⟨b', hb', hbe', hv'⟩ => ?_⟩
  have hbb : b' = b := Papers.Rockel2026ExactBlest.paperEtaB_strictMonoOn.injOn ⟨hb'.1.le, hb'.2.le⟩ ⟨hb0.le, hb.le⟩
    (hbe'.trans hbe.symm)
  rw [hv', hbb]

/-- The value of `Λ` on `(-1, -7/8)` is determined by its parametrization. -/
theorem Lambda_param_unique {y : ℝ} (h : -1 < y ∧ y < -(7 / 8)) :
    ∃ v : ℝ, (∃ b : ℝ, (0 < b ∧ b < 1 / 2) ∧ n b = y ∧ v = -1 + (2 - b) * b ^ 3 / (1 - b)) ∧
      ∀ v' : ℝ, (∃ b : ℝ, (0 < b ∧ b < 1 / 2) ∧ n b = y ∧ v' = -1 + (2 - b) * b ^ 3 / (1 - b)) → v' = v := by
  obtain ⟨b, hb, hbx⟩ := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.surjOn
    (show y ∈ Ioo (-1 : ℝ) (-7 / 8) from ⟨h.1, by linarith [h.2]⟩)
  refine ⟨_, ⟨b, hb, hbx, rfl⟩, fun v' ⟨b', hb', hbx', hv'⟩ => ?_⟩
  have hbb : b' = b := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.injOn hb' hb (hbx'.trans hbx.symm)
  rw [hv', hbb]

/-- A set of real numbers that is nonempty and bounded above has exactly one least upper
bound, in the form the article's suprema are read. -/
theorem lub_unique {S : ℝ → Prop} (hne : ∃ y, S y) (hbd : ∃ B, ∀ y, S y → y ≤ B) :
    ∃ s : ℝ, ((∀ y, S y → y ≤ s) ∧ ∀ y, (∀ w, S w → w ≤ y) → s ≤ y) ∧
      ∀ s' : ℝ, ((∀ y, S y → y ≤ s') ∧ ∀ y, (∀ w, S w → w ≤ y) → s' ≤ y) → s' = s := by
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨B, hB⟩ := hbd
  have hl := Real.isLUB_sSup (s := {y | S y}) ⟨y0, hy0⟩ ⟨B, fun y hy => hB y hy⟩
  have h1 : (∀ y, S y → y ≤ sSup {y | S y}) ∧ ∀ y, (∀ w, S w → w ≤ y) → sSup {y | S y} ≤ y :=
    ⟨fun y hy => hl.1 hy, fun y hy => hl.2 fun w hw => hy w hw⟩
  exact ⟨_, h1, fun s' hs' => le_antisymm (hs'.2 _ h1.1) (h1.2 _ hs'.1)⟩

/-- The quantile `q_t` of a continuous distribution function is well defined for `0 < t < 1`. -/
theorem quantile_unique {P : (ℝ → I → Prop) → ℝ} (h : jointLaw P) {t : ℝ} (ht : 0 < t ∧ t < 1) :
    ∃ s : ℝ, ((∀ y, jointDistFn P y ≤ t → y ≤ s) ∧ ∀ y, (∀ w, jointDistFn P w ≤ t → w ≤ y) → s ≤ y) ∧
      ∀ s' : ℝ, ((∀ y, jointDistFn P y ≤ t → y ≤ s') ∧ ∀ y, (∀ w, jointDistFn P w ≤ t → w ≤ y) → s' ≤ y) →
        s' = s := by
  have := measureOfJoint_prob h
  have : IsProbabilityMeasure ((measureOfJoint P).map (Prod.fst : ℝ × I → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rw [jointDistFn_eq_cdf h]
  set F := cdf ((measureOfJoint P).map (Prod.fst : ℝ × I → ℝ))
  obtain ⟨y0, hy0⟩ := ((tendsto_cdf_atBot _).eventually (gt_mem_nhds ht.1)).exists
  obtain ⟨y1, hy1⟩ := ((tendsto_cdf_atTop _).eventually (lt_mem_nhds ht.2)).exists
  refine lub_unique (S := fun y => F y ≤ t) ⟨y0, le_of_lt hy0⟩ ⟨y1, fun y hy => ?_⟩
  by_contra hlt
  have := monotone_cdf ((measureOfJoint P).map (Prod.fst : ℝ × I → ℝ)) (le_of_lt (not_le.mp hlt))
  linarith

section Dual
variable {c : I → I → ℝ} {φ ψ : I → ℝ}

/-- The supremum of the transport problem is well defined when the dual certificate is attained. -/
theorem sup_unique (hc : continuousOnSquare c) (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ)
    (hΔ : ∀ x z : I, 0 ≤ Delta c φ ψ x z)
    (hex : ∃ γ : (I → I → Prop) → ℝ, Gamma γ ∧ γ (K c φ ψ) = 1) :
    ∃ s : ℝ, ((∀ y, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s) ∧
        ∀ y, (∀ w, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s ≤ y) ∧
      ∀ s' : ℝ, ((∀ y, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s') ∧
        ∀ y, (∀ w, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s' ≤ y) →
          s' = s := by
  obtain ⟨γ', hγ', -⟩ := hex
  exact lub_unique ⟨_, γ', hγ', rfl⟩
    ⟨_, fun y ⟨μ, hμ, he⟩ => he ▸ claim44 c hc φ hφ ψ hψ μ hμ hΔ⟩

theorem sup_unique' (hΔ : ∀ x z : I, 0 ≤ Delta c φ ψ x z) (hc : continuousOnSquare c)
    (hφ : continuousOnInterval φ) (hψ : continuousOnInterval ψ) (γ : (I → I → Prop) → ℝ)
    (he : γ (K c φ ψ) = 1) (hg : Gamma γ) :
    ∃ s : ℝ, ((∀ y, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s) ∧
        ∀ y, (∀ w, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s ≤ y) ∧
      ∀ s' : ℝ, ((∀ y, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = y) → y ≤ s') ∧
        ∀ y, (∀ w, (∃ μ : (I → I → Prop) → ℝ, Gamma μ ∧ couplingExpectation μ (fun x z => c x z) = w) → w ≤ y) → s' ≤ y) →
          s' = s :=
  sup_unique hc hφ hψ hΔ ⟨γ, hg, he⟩

end Dual

/-! ## The measure-preserving maps -/

theorem lebesguePreserving_of_law {T : I → I} (hT : Measurable T) (C : Copula 2)
    (h : C.toMeasure = (volume : Measure I).map (fun x => ![x, T x])) : lebesguePreserving T := by
  refine ⟨hT, ?_⟩
  have hm : Measurable (fun x : I => ![x, T x]) :=
    Measurable.of_eval fun i => by fin_cases i <;> simp <;> fun_prop
  have h1 : C.toMeasure.map (fun p => p 1) = volume := C.marginal_eq 1
  rw [h, Measure.map_map (measurable_pi_apply 1) hm] at h1
  exact h1

theorem lebesguePreserving_of_law' {T : I → I} (hT : Measurable T) (C : Copula 2)
    (h : C.toMeasure = (volume : Measure I).map (fun z => ![T z, z])) : lebesguePreserving T := by
  refine ⟨hT, ?_⟩
  have hm : Measurable (fun z : I => ![T z, z]) :=
    Measurable.of_eval fun i => by fin_cases i <;> simp <;> fun_prop
  have h1 : C.toMeasure.map (fun p => p 0) = volume := C.marginal_eq 0
  rw [h, Measure.map_map (measurable_pi_apply 0) hm] at h1
  exact h1

theorem zeta_mem (c x : I) : 0 ≤ zeta c x ∧ zeta c x ≤ 1 := by
  have h := congrFun (zeta_eq_quadraticRank c zero_le_one) x
  have hq : (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) x : ℝ) = zeta c x := by
    rw [zeta_eq]
    exact Papers.Rockel2026ExactBlest.quadratic_cdf_at_score (unitInterval.symm c) x
  rw [← hq]
  exact (Papers.Rockel2026ExactBlest.quadraticRank (unitInterval.symm c) x).2

theorem wellDefined18 : wellDefined18 := by
  intro c
  have hT : Measurable (fun x : I => Set.projIcc (0 : ℝ) 1 zero_le_one (zeta c x)) := by
    rw [zeta_eq_quadraticRank]; exact (Papers.Rockel2026ExactBlest.quadraticRank_uniform _).measurable
  have hP : lebesguePreserving (fun x : I => Set.projIcc (0 : ℝ) 1 zero_le_one (zeta c x)) := by
    rw [zeta_eq_quadraticRank]; exact Papers.Rockel2026ExactBlest.quadraticRank_uniform _
  exact ⟨⟨fun x => zeta_mem c x, hT⟩, graph_probMeasure2 hT, graph_measUniformMarginals hP⟩

theorem T_mem (w x : I) : 0 ≤ T w x ∧ T w x ≤ 1 := by
  have h := congrFun (T_eq_graphRank w zero_le_one) x
  have hm := (Papers.Rockel2026ExactBlest.graphRank (unitInterval.symm w) x).2
  rw [← h] at hm
  by_cases hT : T w x ∈ Icc (0 : ℝ) 1
  · exact hT
  · exfalso
    unfold T at hT
    have hx0 := x.2.1
    have hx1 := x.2.2
    have hw0 := w.2.1
    have hw1 := w.2.2
    apply hT
    split_ifs <;> constructor <;> linarith

theorem wellDefined23 : wellDefined23 := by
  intro w
  have hT : Measurable (fun x : I => Set.projIcc (0 : ℝ) 1 zero_le_one (T w x)) := by
    rw [T_eq_graphRank]; exact Papers.Rockel2026ExactBlest.measurable_graphRank _
  have hP : lebesguePreserving (fun x : I => Set.projIcc (0 : ℝ) 1 zero_le_one (T w x)) := by
    rw [T_eq_graphRank]
    exact lebesguePreserving_of_law (Papers.Rockel2026ExactBlest.measurable_graphRank _) _ (Papers.Rockel2026ExactBlest.paperA_graph_law w)
  exact ⟨⟨fun x => T_mem w x, hT⟩, graph_probMeasure2 hT, graph_measUniformMarginals hP⟩

theorem wellDefined26 : wellDefined26 := by
  intro b hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, by linarith [hb.2]⟩
  have e := R_eq_randomRank ⟨b, hbI⟩ hb.1 hb.2 zero_le_one
  have hT : Measurable (fun z : I => Set.projIcc (0 : ℝ) 1 zero_le_one (R b z)) := by
    rw [show (fun z : I => Set.projIcc (0 : ℝ) 1 zero_le_one (R b z)) = _ from e]
    exact Papers.Rockel2026ExactBlest.measurable_randomRank _ _ _
  have hP : lebesguePreserving (fun z : I => Set.projIcc (0 : ℝ) 1 zero_le_one (R b z)) := by
    rw [show (fun z : I => Set.projIcc (0 : ℝ) 1 zero_le_one (R b z)) = _ from e]
    exact lebesguePreserving_of_law' (Papers.Rockel2026ExactBlest.measurable_randomRank _ _ _) _
      (Papers.Rockel2026ExactBlest.paperB_graph_law ⟨b, hbI⟩ hb.1 hb.2)
  have hmem : ∀ z : I, 0 ≤ R b z ∧ R b z ≤ 1 := fun z => by
    have hq := Papers.Rockel2026ExactBlest.paperR_formula (⟨b, hbI⟩ : I) hb.1 hb.2 z
    rw [← R_eq_paperR b z] at hq
    rw [← hq]
    exact (Papers.Rockel2026ExactBlest.randomRank _ _ _ z).2
  exact ⟨⟨fun z => ⟨⟨⟨fun _ => by norm_num, hb⟩, fun _ => ⟨fun _ => by norm_num, hb⟩⟩, hmem z⟩, hT⟩,
    graph_probMeasure2' hT, graph_measUniformMarginals' hP⟩

theorem meaningful49 : meaningful49 := by
  intro T hT N₁ h1 N₂ h2 c hc φ hφ ψ hψ γ
  exact ⟨fun _ => ⟨⟨hψ, hφ, hc⟩, measurableSet_K hc hφ hψ⟩,
    fun _ => ⟨fun _ _ => ⟨hψ, hφ, hc⟩, fun _ => ⟨fun _ _ => ⟨hψ, hφ, hc⟩, fun _ _ _ => hT⟩⟩⟩

end Papers.Rockel2026ExactBlest.Source.Bridge

macro_rules
  | `(tactic| leanify_facts) => `(tactic| first
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.Upsilon_param_unique (by constructor <;> linarith)
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.Lambda_param_unique (by constructor <;> linarith)
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.quantile_unique (by first | assumption | leanify_part) (by constructor <;> linarith)
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.sup_unique' (by assumption) (by assumption) (by assumption) (by assumption) _
          (by assumption) (by assumption))
