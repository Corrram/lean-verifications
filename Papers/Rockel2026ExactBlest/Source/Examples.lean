import Papers.Rockel2026ExactBlest.Source.Defined

/-! # The hypotheses of the article's statements can hold together

Examples for `satisfiedK`: a transport problem whose contact set is the diagonal, and a
random pair `(Y, Z)` with `Y = Z` uniform. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

/-- The cost `-(x - z)^2`, with the potentials `0`: its contact set is the diagonal. -/
noncomputable def exC : I → I → ℝ := fun x z => -((x : ℝ) - z) ^ 2
def exZ : I → ℝ := fun _ => 0

theorem exC_cont : continuousOnSquare exC := by
  unfold continuousOnSquare exC; fun_prop

theorem exZ_cont : continuousOnInterval exZ := by
  unfold continuousOnInterval exZ; fun_prop

theorem ex_Delta (x z : I) : 0 ≤ Delta exC exZ exZ x z := by
  unfold Delta exC exZ; nlinarith [sq_nonneg ((x : ℝ) - z)]

theorem ex_K (x z : I) : K exC exZ exZ x z ↔ x = z := by
  unfold K Delta exC exZ
  constructor
  · intro h
    have h2 : ((x : ℝ) - z) ^ 2 = 0 := by linarith
    exact Subtype.ext (by nlinarith [sq_nonneg ((x : ℝ) - z)])
  · rintro rfl; simp

theorem ex_Gamma : Gamma (gamma id) :=
  ⟨graph_probMeasure2 measurable_id, graph_measUniformMarginals (MeasurePreserving.id volume)⟩

theorem ex_gamma_K : gamma id (K exC exZ exZ) = 1 := by
  show (volume {x : I | K exC exZ exZ x (id x)}).toReal = 1
  have : {x : I | K exC exZ exZ x (id x)} = Set.univ := by
    ext x; simp [ex_K]
  rw [this]; simp

theorem ex_graph (x z : I) (h : K exC exZ exZ x z) :
    (z = id x ∨ (fun _ : I => False) x ∧ 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1) ∨
      (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1) ∧ (fun _ : I => False) z :=
  Or.inl (Or.inl ((ex_K x z).mp h).symm)

theorem ex_graph' (x z : I) (h : K exC exZ exZ x z) :
    (x = id z ∨ (fun _ : I => False) x ∧ 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1) ∨
      (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1) ∧ (fun _ : I => False) z :=
  Or.inl (Or.inl ((ex_K x z).mp h))

theorem ex_finite : finiteSet1 (fun _ : I => False) := by
  unfold finiteSet1; simp

theorem ex_measurable : Leanify.Prelude.measurableSet2 (fun _ _ : I => True) := by
  unfold Leanify.Prelude.measurableSet2; simp

/-! ## A random pair `(Y, Z)` with `Y = Z` uniform -/

/-- The law of `(Z, Z)` for a uniform `Z`. -/
noncomputable def exP : (ℝ → I → Prop) → ℝ := fun A => (volume {z : I | A z z}).toReal

theorem exP_meas : Measurable (fun z : I => ((z : ℝ), z)) := by fun_prop

instance : IsProbabilityMeasure ((volume : Measure I).map fun z : I => ((z : ℝ), z)) :=
  (Measure.isProbabilityMeasure_map_iff exP_meas.aemeasurable).mpr inferInstance

theorem exP_law : jointLaw exP :=
  ⟨(volume : Measure I).map fun z : I => ((z : ℝ), z), inferInstance, fun A hA => by
    rw [Measure.map_apply exP_meas hA]; rfl⟩

theorem exP_uniform : jointUniformSecond exP := fun v => leb_le v

theorem exP_integrable : jointIntegrable exP fun y _ => y := by
  refine ⟨exP_law, ?_⟩
  have := measureOfJoint_prob exP_law
  refine Integrable.of_bound (C := 1) measurable_fst.aestronglyMeasurable ?_
  have hm : MeasurableSet {p : ℝ × I | ¬‖p.1‖ ≤ 1} :=
    MeasurableSet.compl (s := {p : ℝ × I | ‖p.1‖ ≤ 1})
      (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const)
  have h0 : (measureOfJoint exP) {p : ℝ × I | ¬‖p.1‖ ≤ 1} = 0 := by
    have h := measureOfJoint_apply exP_law (fun y _ => ¬‖y‖ ≤ 1) hm
    have he : exP (fun y _ => ¬‖y‖ ≤ 1) = 0 := by
      show (volume {z : I | ¬‖(z : ℝ)‖ ≤ 1}).toReal = 0
      have : {z : I | ¬‖(z : ℝ)‖ ≤ 1} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [z.2.1], z.2.2⟩
      rw [this]; simp
    rw [he] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h.symm |>.resolve_right (measure_ne_top _ _)
  exact h0

theorem exP_distFn (t : ℝ) : jointDistFn exP t = max 0 (min t 1) := by
  show (volume {z : I | (z : ℝ) ≤ t}).toReal = _
  by_cases h0 : t < 0
  · have : {z : I | (z : ℝ) ≤ t} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; linarith [z.2.1]
    rw [this, max_eq_left (by rw [min_eq_left (by linarith)]; linarith)]; simp
  · have ht0 : 0 ≤ t := not_lt.mp h0
    let v : I := ⟨min t 1, le_min ht0 zero_le_one, min_le_right _ _⟩
    have : {z : I | (z : ℝ) ≤ t} = Set.Iic v := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor
      · intro h; exact Subtype.coe_le_coe.mp (le_min h z.2.2)
      · intro h; exact (Subtype.coe_le_coe.mpr h).trans (min_le_left _ _)
    rw [this, unitInterval.volume_Iic, ENNReal.toReal_ofReal v.2.1, max_eq_right v.2.1]

theorem exP_continuous : Leanify.Prelude.continuousOn (jointDistFn exP) fun _ => True := by
  have : jointDistFn exP = fun t => max 0 (min t 1) := funext exP_distFn
  rw [this]
  exact (by fun_prop : Continuous fun t : ℝ => max 0 (min t 1)).continuousOn

end Papers.Rockel2026ExactBlest.Source.Bridge
