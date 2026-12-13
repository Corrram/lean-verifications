import Papers.Rockel2026XiTau.Source.Article
import Copula

/-! # The hypotheses of the claims can hold together

For each claim `K` with hypotheses, `satisfiableK` asks for an example satisfying all of them.
The examples:

* claims 0, 4, 6, 10: the independence copula `Pi` (with the kernel `h(t,v) = v`);
* claim 1: `x = 1`;
* claim 2: the lower bound `W` (with the kernel `h(t,v) = 1_{t + v > 1}`);
* claim 8: `F = G = id` and `H = Pi`;
* claim 9: `η = 0`;
* claim 11: the single interval `(a_0, b_0) = (0, 1)`;
* claims 25, 27: `v = 1/2` and `g = 0`.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

namespace Papers.Rockel2026XiTau.Source.Satisfiable

open Papers.Rockel2026XiTau.Source

theorem coe_projIcc_of {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one x : I) : ℝ) = x := by
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem lambda_of_forall (P : I → Prop) (h : ∀ x, P x) : lambda P = 1 := by
  show ((volume {x : I | P x}).toReal) = 1
  have : {x : I | P x} = univ := eq_univ_of_forall h
  rw [this, measure_univ, ENNReal.toReal_one]

/-! ## The independence copula -/

theorem copulas_Pi : copulas Pi :=
  ⟨Leanify.UnitSquare.distFn2_mul, Leanify.UnitSquare.dfUniformMarginals_mul⟩

/-- The kernel of `Pi`: `h(t,v) = v`. -/
def hPi : I → I → I := fun _ v => v

theorem measurable_hPi : Leanify.UnitSquare.measurableSq fun t v => ((hPi t v : I) : ℝ) :=
  measurable_subtype_coe.comp measurable_snd

theorem Pi_integral (u v : I) :
    Pi u v = Leanify.Prelude.intervalIntegral 0 ↑u
      fun x => ↑(hPi (Set.projIcc 0 1 zero_le_one x) v) := by
  show (u : ℝ) * v = ∫ _ in (0 : ℝ)..(u : ℝ), (v : ℝ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem SI_Pi : stochasticallyIncreasing Pi :=
  ⟨hPi, measurable_hPi, Pi_integral, fun _ _ _ _ => le_refl _⟩

theorem kernelRegular_Pi : kernelRegular Pi := by
  refine ⟨hPi, measurable_hPi, fun _ => True, ⟨MeasurableSet.univ, lambda_of_forall _ fun _ => trivial⟩,
    Pi_integral, fun _ _ _ _ => le_refl _, fun _ _ => ?_, fun _ _ => ?_, ?_, ?_⟩
  · show ((Set.projIcc (0 : ℝ) 1 zero_le_one 0 : I) : ℝ) = 0
    exact coe_projIcc_of le_rfl zero_le_one
  · show ((Set.projIcc (0 : ℝ) 1 zero_le_one 1 : I) : ℝ) = 1
    exact coe_projIcc_of zero_le_one le_rfl
  · intro _ _ a ha b hb hab
    show ((Set.projIcc (0 : ℝ) 1 zero_le_one a : I) : ℝ) < ((Set.projIcc (0 : ℝ) 1 zero_le_one b : I) : ℝ)
    rw [coe_projIcc_of ha.1 ha.2, coe_projIcc_of hb.1 hb.2]
    exact hab
  · intro _ _
    exact (continuous_subtype_val.comp continuous_projIcc).continuousOn

theorem Pi_proj {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Pi (Set.projIcc 0 1 zero_le_one a) (Set.projIcc 0 1 zero_le_one b) = a * b := by
  show ((Set.projIcc (0 : ℝ) 1 zero_le_one a : I) : ℝ) * ((Set.projIcc (0 : ℝ) 1 zero_le_one b : I) : ℝ) = _
  rw [coe_projIcc_of ha0 ha1, coe_projIcc_of hb0 hb1]

theorem LTD_Pi : leftTailDecreasing Pi := by
  intro v hv s hs t ht _
  rw [Pi_proj ht.1.le ht.2 hv.1.le hv.2.le, Pi_proj hs.1.le hs.2 hv.1.le hv.2.le,
    mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ hs.1.ne']

theorem LTI_Pi : leftTailIncreasing Pi := by
  intro v hv s hs t ht _
  rw [Pi_proj ht.1.le ht.2 hv.1.le hv.2.le, Pi_proj hs.1.le hs.2 hv.1.le hv.2.le,
    mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ hs.1.ne']

theorem rt_Pi {v s : ℝ} (hv : 0 < v ∧ v < 1) (hs : 0 ≤ s ∧ s < 1) :
    (v - Pi (Set.projIcc 0 1 zero_le_one s) (Set.projIcc 0 1 zero_le_one v)) / (1 - s) = v := by
  rw [Pi_proj hs.1 hs.2.le hv.1.le hv.2.le, show v - s * v = (1 - s) * v by ring,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs.2.ne')]

theorem RTI_Pi : rightTailIncreasing Pi := by
  intro v hv s hs t ht _
  rw [rt_Pi hv hs, rt_Pi hv ht]

theorem RTD_Pi : rightTailDecreasing Pi := by
  intro v hv s hs t ht _
  rw [rt_Pi hv hs, rt_Pi hv ht]

/-! ## The lower bound `W` -/

theorem copulas_W : copulas W := by
  let C : ProbabilityTheory.Copula 2 := ProbabilityTheory.Copula.countermonotonic
  let e : (Fin 2 → I) ≃ᵐ I × I := MeasurableEquiv.finTwoArrow
  have hW : ∀ u v : I, W u v = C.cdf ![u, v] := by
    intro u v
    show max ((u : ℝ) + v - 1) 0 = _
    rw [ProbabilityTheory.Copula.cdf_countermonotonic, max_comm]
    rfl
  refine ⟨⟨C.toMeasure.map e, inferInstance, fun u v => ?_⟩, fun u => ?_, fun v => ?_⟩
  · have hpre : e ⁻¹' (Iic u ×ˢ Iic v) = Iic ![u, v] := by
      ext x
      simp [e, MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]
    rw [Measure.map_apply e.measurable (measurableSet_Iic.prod measurableSet_Iic), hpre, hW]
    rfl
  · show max ((u : ℝ) + 1 - 1) 0 = u
    rw [add_sub_cancel_right, max_eq_left u.2.1]
  · show max ((1 : ℝ) + v - 1) 0 = v
    rw [add_sub_cancel_left, max_eq_left v.2.1]

/-- The kernel of `W`: `h(t,v) = 1` if `t + v > 1`, else `0`. -/
noncomputable def hW : I → I → I := fun t v => if 1 < (t : ℝ) + v then 1 else 0

theorem coe_hW (t v : I) : ((hW t v : I) : ℝ) = if 1 < (t : ℝ) + v then 1 else 0 := by
  unfold hW
  split_ifs <;> rfl

theorem W_integral (u v : I) :
    W u v = Leanify.Prelude.intervalIntegral 0 ↑u
      fun x => ↑(hW (Set.projIcc 0 1 zero_le_one x) v) := by
  show max ((u : ℝ) + v - 1) 0 = ∫ x in (0 : ℝ)..(u : ℝ), ((hW (Set.projIcc 0 1 zero_le_one x) v : I) : ℝ)
  rw [intervalIntegral.integral_of_le u.2.1]
  have hcongr : ∀ x ∈ Ioc (0 : ℝ) u,
      ((hW (Set.projIcc 0 1 zero_le_one x) v : I) : ℝ) = (Ioi (1 - (v : ℝ))).indicator 1 x := by
    intro x hx
    rw [coe_hW, coe_projIcc_of hx.1.le (hx.2.trans u.2.2)]
    by_cases h : 1 < x + v
    · simp only [h, ↓reduceIte]
      rw [indicator_of_mem (show x ∈ Ioi (1 - (v : ℝ)) from by
        simp only [mem_Ioi]; linarith)]
      rfl
    · simp only [h, ↓reduceIte]
      rw [indicator_of_notMem (show x ∉ Ioi (1 - (v : ℝ)) from by
        simp only [mem_Ioi]; linarith)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_indicator_one measurableSet_Ioi,
    measureReal_restrict_apply measurableSet_Ioi]
  have hset : Ioi (1 - (v : ℝ)) ∩ Ioc 0 u = Ioc (1 - (v : ℝ)) u := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [v.2.2], h3⟩
  rw [hset, Real.volume_real_Ioc]
  ring_nf

theorem SD_W : stochasticallyDecreasing W := by
  refine ⟨hW, ?_, W_integral, fun s t v h => ?_⟩
  · have : (fun p : I × I => ((hW p.1 p.2 : I) : ℝ)) =
        fun p : I × I => if 1 < (p.1 : ℝ) + p.2 then (1 : ℝ) else 0 := by
      funext p; exact coe_hW p.1 p.2
    show Measurable (fun p : I × I => ((hW p.1 p.2 : I) : ℝ))
    rw [this]
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      measurable_const
  · rw [coe_hW, coe_hW]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 (by linarith [h.1])) h2
    · exact zero_le_one
    · exact le_rfl

/-! ## The examples -/

theorem satisfied0_holds : satisfiable0 := ⟨Pi, copulas_Pi, SI_Pi⟩

theorem satisfied2_holds : satisfiable2 := ⟨W, copulas_W, SD_W⟩

theorem satisfied4_holds : satisfiable4 := ⟨Pi, copulas_Pi, LTD_Pi, RTI_Pi⟩

theorem satisfied6_holds : satisfiable6 := ⟨Pi, copulas_Pi, LTI_Pi, RTD_Pi⟩

theorem satisfied8_holds : satisfiable8 := by
  unfold satisfiable8
  have h0 : ((Set.projIcc (0 : ℝ) 1 zero_le_one 0 : I) : ℝ) = 0 := coe_projIcc_of le_rfl zero_le_one
  have h1 : ((Set.projIcc (0 : ℝ) 1 zero_le_one 1 : I) : ℝ) = 1 := coe_projIcc_of zero_le_one le_rfl
  refine ⟨fun t => (t : ℝ), continuous_subtype_val, fun t => (t : ℝ),
    ⟨⟨continuous_subtype_val, rfl, h0⟩, rfl, h1⟩, Pi, ⟨Leanify.UnitSquare.distFn2_mul,
      fun _ _ _ _ => rfl⟩, ⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h, fun _ _ => le_rfl⟩

theorem satisfied9_holds : satisfiable9 :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ hx => ⟨le_rfl, hx.1⟩⟩

theorem satisfied10_holds : satisfiable10 := ⟨Pi, copulas_Pi, SI_Pi, kernelRegular_Pi⟩

/-- `b = 1` at `0` and `0` elsewhere. -/
noncomputable def b11 : ℝ → ℝ := fun x => if x = 0 then 1 else 0

theorem partialSum_b11 (N : ℕ) :
    Leanify.Prelude.partialSum 0 (fun x => b11 x - (fun _ => (0 : ℝ)) x) (N + 1) = 1 := by
  induction N with
  | zero => simp [Leanify.Prelude.partialSum, b11]
  | succ n ih =>
    simp only [Leanify.Prelude.partialSum] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have : ((Int.ceil (0 : ℝ) : ℤ) : ℝ) + ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      rw [Int.ceil_zero, Int.cast_zero, zero_add]; positivity
    simp only [b11, this, ↓reduceIte, sub_zero, add_zero]

theorem tendsto_b11 :
    Tendsto (Leanify.Prelude.partialSum 0 (fun x => b11 x - (fun _ => (0 : ℝ)) x)) atTop (𝓝 1) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact partialSum_b11 n

theorem satisfied11_holds : satisfiable11 := by
  unfold satisfiable11
  have hnat0 : Leanify.Prelude.isNat 0 := ⟨0, Nat.cast_zero⟩
  refine ⟨_, fun _ => 0, fun _ _ => rfl, b11, fun x hx => ?_, fun x _ => ?_,
    ⟨1, tendsto_b11⟩, tendsto_b11.limUnder_eq, fun x _ y _ => ?_, fun _ _ => rfl⟩
  · have : x ≠ 0 := fun h => hx (h ▸ hnat0)
    simp only [b11, this, ↓reduceIte]
  · unfold b11
    split_ifs <;> norm_num
  · by_cases hx : x = 0
    · right
      intro hxy
      have : y ≠ 0 := fun h => hxy (hx.trans h.symm)
      simp only [b11, this, ↓reduceIte, le_refl]
    · left
      simp only [b11, hx, ↓reduceIte, le_refl]

theorem intervalIntegral_zero (x : ℝ) :
    (Leanify.Prelude.intervalIntegral 0 x fun x => (fun _ : I => (0 : ℝ)) (Set.projIcc 0 1 zero_le_one x)) = 0 :=
  intervalIntegral.integral_zero

theorem satisfied25_holds : satisfiable25 := by
  unfold satisfiable25
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ => 0, ⟨⟨0, fun _ => by simp⟩, measurable_const,
    integral_zero _ _⟩, lambda_of_forall _ fun _ => ⟨by norm_num, by norm_num⟩,
    lambda_of_forall _ fun x => ?_, lambda_of_forall _ fun x => ?_,
    lambda_of_forall _ fun x => ?_⟩
  · rw [intervalIntegral_zero]
  · rw [intervalIntegral_zero, mul_zero]
  · rw [intervalIntegral_zero, mul_zero, neg_zero]

theorem satisfied27_holds : satisfiable27 := by
  unfold satisfiable27
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ => 0, ⟨⟨0, fun _ => by simp⟩, measurable_const,
    integral_zero _ _⟩, lambda_of_forall _ fun _ => ⟨by norm_num, by norm_num⟩,
    lambda_of_forall _ fun x => ?_, lambda_of_forall _ fun x => ?_,
    lambda_of_forall _ fun x => ?_, ?_⟩
  · rw [intervalIntegral_zero]
  · rw [intervalIntegral_zero, mul_zero]
  · rw [intervalIntegral_zero, mul_zero, neg_zero]
  · show ∫ x : I, (0 : ℝ) ^ 2 = 2 * ∫ x : I, Leanify.Prelude.intervalIntegral 0 ↑x
      fun x => (fun _ : I => (0 : ℝ)) (Set.projIcc 0 1 zero_le_one x)
    simp only [intervalIntegral_zero, integral_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]

end Papers.Rockel2026XiTau.Source.Satisfiable
