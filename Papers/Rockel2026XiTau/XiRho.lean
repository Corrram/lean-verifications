import Papers.Rockel2026XiTau.SectionLemmas
import Papers.Rockel2026XiTau.Defs
import Copula

/-! # Theorem 1.2: `ξ ≤ ρ` under LTD and RTI, `ξ ≤ -ρ` under LTI and RTD

For each threshold `v`, the section `g_v(u) = h(u,v) - v` with `h = C.conditionalCDF`
satisfies the hypotheses of Lemmas 5.1 and 5.2 (`SectionHyp`) when `C` is LTD and RTI.
Integrating `Q(g_v) ≤ 2B(g_v)` over `v` gives `ξ ≤ ρ`; in the equality case every section
is a section of `Π` or of `M`, and continuity forces `C = Π` or `C = M`. The LTI/RTD case
follows by reflecting the second coordinate. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped unitInterval Topology

namespace Papers.Rockel2026XiTau

open ProbabilityTheory.Copula
open Section5

namespace Section5

/-! ## One-sided derivative bounds -/

theorem le_of_hasDerivAt_of_slope_le {f : ℝ → ℝ} {d x c ε : ℝ} (hd : HasDerivAt f d x)
    (hε : 0 < ε) (h : ∀ b, x < b → b < x + ε → slope f x b ≤ c) : d ≤ c := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun y hy => (ne_of_gt hy : y ≠ x))
  refine le_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + ε)] with b hb
  exact h b hb.1 hb.2

theorem le_of_hasDerivAt_of_le_slope {f : ℝ → ℝ} {d x c ε : ℝ} (hd : HasDerivAt f d x)
    (hε : 0 < ε) (h : ∀ a, x - ε < a → a < x → c ≤ slope f x a) : c ≤ d := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht' : Tendsto (slope f x) (𝓝[<] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun y hy => (ne_of_lt hy : y ≠ x))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : x - ε < x)] with a ha
  exact h a ha.1 ha.2

/-! ## The sections `g_v` -/

/-- The section `g_v(u) = h(u,v) - v`. -/
noncomputable def secFn (C : Copula 2) (v : I) (u : I) : ℝ := C.conditionalCDF u v - v

theorem prim_secFn (C : Copula 2) (v u : I) :
    prim (secFn C v) u = C.cdf ![u, v] - (u : ℝ) * v := by
  unfold prim secFn
  rw [integral_sub (C.integrable_conditionalCDF v).integrableOn (integrable_const _).integrableOn,
    ← C.cdf_eq_integral_conditionalCDF, setIntegral_const, Measure.real, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal u.2.1, smul_eq_mul]

theorem ae_hasDerivAt_cdfSection (C : Copula 2) (v : I) :
    ∀ᵐ u : I, HasDerivAt (Copula.cdfSection C v) (C.conditionalCDF u v) (u : ℝ) := by
  filter_upwards [RankRegion.XiRho.Support.cdfSection_differentiable_ae C v,
    Copula.conditionalCDF_eq_deriv C v] with u hd he
  rw [he]
  exact hd.hasDerivAt

theorem cdfSection_of_mem (C : Copula 2) (v : I) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Copula.cdfSection C v x = C.cdf ![⟨x, hx⟩, v] := by
  unfold Copula.cdfSection
  rw [projIcc_of_mem zero_le_one hx]

/-- LTD gives `u h(u,v) ≤ C(u,v)` at points of differentiability. -/
theorem left_bound_of_isLTD {C : Copula 2} (hC : C.IsLTD) (v u : I) (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1)
    (hd : HasDerivAt (Copula.cdfSection C v) (C.conditionalCDF u v) (u : ℝ)) :
    (u : ℝ) * C.conditionalCDF u v ≤ C.cdf ![u, v] := by
  have key : C.conditionalCDF u v ≤ C.cdf ![u, v] / u := by
    refine le_of_hasDerivAt_of_slope_le hd (sub_pos.mpr hu1) fun b hb1 hb2 => ?_
    have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hu0.le.trans hb1.le, by linarith⟩
    have hl := hC u ⟨b, hbI⟩ v (show (u : ℝ) ≤ b from hb1.le)
    rw [slope_def_field, cdfSection_of_mem C v hbI, cdfSection_of_mem C v u.2]
    simp only [Subtype.coe_eta]
    rw [div_le_div_iff₀ (sub_pos.mpr hb1) hu0]
    simp only at hl
    nlinarith
  rwa [le_div_iff₀ hu0, mul_comm] at key

/-- RTI gives `v - C(u,v) ≤ (1-u) h(u,v)` at points of differentiability. -/
theorem right_bound_of_isRTI {C : Copula 2} (hC : C.IsRTI) (v u : I) (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1)
    (hd : HasDerivAt (Copula.cdfSection C v) (C.conditionalCDF u v) (u : ℝ)) :
    (v : ℝ) - C.cdf ![u, v] ≤ (1 - (u : ℝ)) * C.conditionalCDF u v := by
  have key : ((v : ℝ) - C.cdf ![u, v]) / (1 - u) ≤ C.conditionalCDF u v := by
    refine le_of_hasDerivAt_of_le_slope hd hu0 fun a ha1 ha2 => ?_
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hr := hC ⟨a, haI⟩ u v (show a ≤ (u : ℝ) from ha2.le)
    rw [slope_def_field, cdfSection_of_mem C v haI, cdfSection_of_mem C v u.2]
    simp only [Subtype.coe_eta]
    have h1 : (C.cdf ![⟨a, haI⟩, v] - C.cdf ![u, v]) / (a - u) =
        (C.cdf ![u, v] - C.cdf ![⟨a, haI⟩, v]) / (u - a) := by
      rw [← neg_sub (C.cdf ![u, v]), ← neg_sub (u : ℝ) a, neg_div_neg_eq]
    rw [h1, div_le_div_iff₀ (sub_pos.mpr hu1) (sub_pos.mpr ha2)]
    simp only at hr
    nlinarith
  rwa [div_le_iff₀ (sub_pos.mpr hu1), mul_comm] at key

/-- For an LTD and RTI copula, each section satisfies the hypotheses of Lemma 5.1. -/
theorem sectionHyp_of_isLTD_isRTI {C : Copula 2} (h1 : C.IsLTD) (h2 : C.IsRTI) (v : I) :
    SectionHyp (secFn C v) v := by
  have hpqd := h1.isPQD
  have hfull := ae_mem_Ioo_ne 0
  have hder := ae_hasDerivAt_cdfSection C v
  refine
    { meas := (C.measurable_conditionalCDF_left v).sub measurable_const
      bdd := ⟨1, fun x => ?_⟩
      int_zero := ?_
      range := ae_of_all _ fun x => ?_
      prim_nonneg := ae_of_all _ fun x => ?_
      left := ?_
      right := ?_ }
  · have a0 := C.conditionalCDF_nonneg x v
    have a1 := C.conditionalCDF_le_one x v
    unfold secFn
    rw [abs_le]
    constructor <;> linarith [v.2.1, v.2.2]
  · unfold secFn
    rw [integral_sub (C.integrable_conditionalCDF v) (integrable_const _),
      C.integral_conditionalCDF v, integral_const, probReal_univ, one_smul, sub_self]
  · have a0 := C.conditionalCDF_nonneg x v
    have a1 := C.conditionalCDF_le_one x v
    unfold secFn
    constructor <;> linarith
  · rw [prim_secFn]
    linarith [hpqd x v]
  · filter_upwards [hfull, hder] with x hx hd
    rw [prim_secFn]
    unfold secFn
    have := left_bound_of_isLTD h1 v x hx.1 hx.2.1 hd
    linarith
  · filter_upwards [hfull, hder] with x hx hd
    rw [prim_secFn]
    unfold secFn
    have := right_bound_of_isRTI h2 v x hx.1 hx.2.1 hd
    linarith

theorem integral_secFn_sq (C : Copula 2) (v : I) :
    (∫ u, secFn C v u ^ 2) = (∫ u, C.conditionalCDF u v ^ 2) - (v : ℝ) ^ 2 := by
  have hi := C.integrable_conditionalCDF v
  have hs := C.integrable_conditionalCDF_sq v
  have he : (fun u => secFn C v u ^ 2) =
      fun u => C.conditionalCDF u v ^ 2 - 2 * (v : ℝ) * C.conditionalCDF u v + (v : ℝ) ^ 2 := by
    funext u; unfold secFn; ring
  have hl : Integrable fun u => C.conditionalCDF u v ^ 2 - 2 * (v : ℝ) * C.conditionalCDF u v :=
    hs.sub (hi.const_mul _)
  rw [he, integral_add hl (integrable_const _), integral_sub hs (hi.const_mul _),
    integral_const_mul, C.integral_conditionalCDF v, integral_const, probReal_univ, one_smul]
  ring

theorem integral_prim_secFn (C : Copula 2) (v : I) :
    (∫ u, prim (secFn C v) u) = (∫ u : I, C.cdf ![u, v]) - (v : ℝ) / 2 := by
  simp_rw [prim_secFn]
  have hc : Integrable fun u : I => C.cdf ![u, v] :=
    (C.continuous_cdf.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Integrable fun u : I => (u : ℝ) * v :=
    (Copula.integrable_continuous_unit volume continuous_subtype_val).mul_const _
  rw [integral_sub hc hv, integral_mul_const, Copula.integral_unit_id]
  ring

/-- The sectionwise estimate `∫ h(u,v)² du ≤ 2 ∫ C(u,v) du - v + v²`. -/
theorem conditionalCDF_sq_le_of_isLTD_isRTI {C : Copula 2} (h1 : C.IsLTD) (h2 : C.IsRTI)
    (v : I) :
    (∫ u : I, C.conditionalCDF u v ^ 2) ≤ 2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2 := by
  have h := (sectionHyp_of_isLTD_isRTI h1 h2 v).Q_le_twoB
  rw [integral_secFn_sq, integral_prim_secFn] at h
  linarith

/-! ## The inequality -/

theorem integrable_cdf_rhs (C : Copula 2) :
    Integrable (fun v : I => 2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2) := by
  have hi : Integrable (fun p : I × I => C.cdf ![p.1, p.2])
      ((volume : Measure I).prod volume) :=
    (C.continuous_cdf.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun v : I => (v : ℝ)) :=
    Copula.integrable_continuous_unit volume continuous_subtype_val
  have hs : Integrable (fun v : I => (v : ℝ) ^ 2) :=
    Copula.integrable_continuous_unit volume (by fun_prop)
  exact ((hi.integral_prod_right.const_mul 2).sub hv).add hs

theorem integral_cdf_rhs (C : Copula 2) :
    (∫ v : I, (2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2)) =
      (C.spearmanRho + 3) / 6 - 1 / 6 := by
  have hi : Integrable (fun p : I × I => C.cdf ![p.1, p.2])
      ((volume : Measure I).prod volume) :=
    (C.continuous_cdf.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun v : I => (v : ℝ)) :=
    Copula.integrable_continuous_unit volume continuous_subtype_val
  have hs : Integrable (fun v : I => (v : ℝ) ^ 2) :=
    Copula.integrable_continuous_unit volume (by fun_prop)
  have hd : Integrable (fun v : I => 2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ)) :=
    (hi.integral_prod_right.const_mul 2).sub hv
  rw [integral_add hd hs, integral_sub (hi.integral_prod_right.const_mul 2) hv,
    integral_const_mul, Copula.integral_unit_id, Copula.integral_unit_pow,
    RankRegion.XiBlest.Support.spearmanRho_eq_iterated_cdf]
  norm_num
  ring

theorem xi_eq_integral (C : Copula 2) :
    C.chatterjeeXi = 6 * (∫ t : I, ∫ u : I, C.conditionalCDF u t ^ 2) - 2 := rfl

end Section5

/-- **Theorem 1.2 (first part).** For an LTD and RTI copula, `ξ(C) ≤ ρ(C)`. -/
theorem xi_le_rho_of_isLTD_isRTI (C : Copula 2) (h1 : C.IsLTD) (h2 : C.IsRTI) :
    C.chatterjeeXi ≤ C.spearmanRho := by
  have h := integral_mono C.integrable_integral_conditionalCDF_sq (integrable_cdf_rhs C)
    (conditionalCDF_sq_le_of_isLTD_isRTI h1 h2)
  rw [integral_cdf_rhs] at h
  rw [xi_eq_integral]
  linarith

namespace Section5

/-! ## The equality case -/

/-- `C(·,v) = Π(·,v)`. -/
def SecPi (C : Copula 2) (v : I) : Prop := ∀ u : I, C.cdf ![u, v] = (u : ℝ) * v

/-- `C(·,v) = M(·,v)`. -/
def SecM (C : Copula 2) (v : I) : Prop := ∀ u : I, C.cdf ![u, v] = min (u : ℝ) v

theorem isClosed_secPi (C : Copula 2) : IsClosed {v | SecPi C v} := by
  simp only [SecPi, ofPred_forall]
  exact isClosed_iInter fun u =>
    isClosed_eq (C.continuous_cdf.comp (by fun_prop)) (by fun_prop)

theorem isClosed_secM (C : Copula 2) : IsClosed {v | SecM C v} := by
  simp only [SecM, ofPred_forall]
  exact isClosed_iInter fun u =>
    isClosed_eq (C.continuous_cdf.comp (by fun_prop)) (by fun_prop)

theorem eq_independence_of_secPi {C : Copula 2} (h : ∀ v, SecPi C v) : C = independence 2 := by
  apply Copula.ext_cdf
  intro x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, h, cdf_independence, Fin.prod_univ_two]
  rfl

theorem eq_comonotonic_of_secM {C : Copula 2} (h : ∀ v, SecM C v) : C = comonotonic 2 := by
  apply Copula.ext_cdf
  intro x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, h, cdf_comonotonic_two]
  rfl

/-- Equality `ξ = ρ` forces `Q(g_v) = 2B(g_v)` for almost every `v`. -/
theorem ae_section_eq {C : Copula 2} (h1 : C.IsLTD) (h2 : C.IsRTI)
    (he : C.chatterjeeXi = C.spearmanRho) :
    ∀ᵐ v : I, (∫ u : I, C.conditionalCDF u v ^ 2) =
      2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2 := by
  have hint := (integrable_cdf_rhs C).sub C.integrable_integral_conditionalCDF_sq
  have hnn : 0 ≤ᵐ[volume] fun v : I => (2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2) -
      ∫ u : I, C.conditionalCDF u v ^ 2 :=
    ae_of_all _ fun v => sub_nonneg.mpr (conditionalCDF_sq_le_of_isLTD_isRTI h1 h2 v)
  have hz : (∫ v : I, ((2 * (∫ u : I, C.cdf ![u, v]) - (v : ℝ) + (v : ℝ) ^ 2) -
      ∫ u : I, C.conditionalCDF u v ^ 2)) = 0 := by
    rw [integral_sub (integrable_cdf_rhs C) C.integrable_integral_conditionalCDF_sq,
      integral_cdf_rhs]
    rw [xi_eq_integral] at he
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hz] with v hv
  simp only [Pi.zero_apply] at hv
  linarith

/-- Equality `ξ = ρ` forces every section to be a section of `Π` or of `M`. -/
theorem sec_dichotomy {C : Copula 2} (h1 : C.IsLTD) (h2 : C.IsRTI)
    (he : C.chatterjeeXi = C.spearmanRho) : ∀ v, SecPi C v ∨ SecM C v := by
  have hae : ∀ᵐ v : I, SecPi C v ∨ SecM C v := by
    filter_upwards [ae_section_eq h1 h2 he, ae_mem_Ioo_ne 0] with v hv hI
    have H := sectionHyp_of_isLTD_isRTI h1 h2 v
    have hQ : (∫ u, secFn C v u ^ 2) = 2 * ∫ u, prim (secFn C v) u := by
      rw [integral_secFn_sq, integral_prim_secFn]
      linarith
    rcases H.eq_case hI.1 hI.2.1 hQ with ⟨hP, _⟩ | ⟨hP, _⟩
    · left
      intro u
      have := hP u
      rw [prim_secFn] at this
      linarith
    · right
      intro u
      have := hP u
      rw [prim_secFn] at this
      linarith
  exact forall_of_ae_of_isClosed ((isClosed_secPi C).union (isClosed_secM C)) hae

/-- `Π`-sections and `M`-sections cannot both occur in `(0,1)`. -/
theorem secPi_or_secM {C : Copula 2} (h : ∀ v, SecPi C v ∨ SecM C v) :
    (∀ v, SecPi C v) ∨ (∀ v, SecM C v) := by
  have hcont : Continuous fun x : ℝ =>
      C.cdf ![projIcc 0 1 zero_le_one x, projIcc 0 1 zero_le_one x] :=
    C.continuous_cdf.comp (by fun_prop)
  have hd := dichotomy_of_continuous hcont (show Continuous fun x : ℝ => x ^ 2 by fun_prop)
    continuous_id (fun x hx => by
      show x ^ 2 < x
      nlinarith [hx.1, hx.2])
    (fun x hx => by
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      simp only [projIcc_of_mem zero_le_one hxI, id]
      rcases h ⟨x, hxI⟩ with e | e
      · left; rw [e ⟨x, hxI⟩, sq]
      · right; rw [e ⟨x, hxI⟩, min_self])
  have hfull := ae_mem_Ioo_ne 0
  rcases hd with hd | hd
  · left
    refine forall_of_ae_of_isClosed (isClosed_secPi C) ?_
    filter_upwards [hfull] with v hv
    rcases h v with e | e
    · exact e
    · exfalso
      have h1 := hd v ⟨hv.1, hv.2.1⟩
      have h2 := e v
      simp only [projIcc_val, min_self] at h1 h2
      rw [h1] at h2
      nlinarith [hv.1, hv.2.1]
  · right
    refine forall_of_ae_of_isClosed (isClosed_secM C) ?_
    filter_upwards [hfull] with v hv
    rcases h v with e | e
    · exfalso
      have h1 := hd v ⟨hv.1, hv.2.1⟩
      have h2 := e v
      simp only [projIcc_val, id] at h1 h2
      rw [h1] at h2
      nlinarith [hv.1, hv.2.1]
    · exact e

end Section5

/-- **Theorem 1.2 (equality case).** For an LTD and RTI copula, `ξ(C) = ρ(C)` iff
`C = Π` or `C = M`. -/
theorem xi_eq_rho_iff_of_isLTD_isRTI (C : Copula 2) (h1 : C.IsLTD) (h2 : C.IsRTI) :
    C.chatterjeeXi = C.spearmanRho ↔ C = independence 2 ∨ C = comonotonic 2 := by
  constructor
  · intro he
    rcases secPi_or_secM (sec_dichotomy h1 h2 he) with h | h
    · exact Or.inl (eq_independence_of_secPi h)
    · exact Or.inr (eq_comonotonic_of_secM h)
  · rintro (rfl | rfl)
    · simp
    · simp

namespace Section5

/-! ## The LTI and RTD case by reflection -/

theorem isLTD_reflect_of_isLTI {C : Copula 2} (h : IsLTI C) : (C.reflect {1}).IsLTD := by
  intro a b v hab
  have := h a b (unitInterval.symm v) hab
  simp only [Copula.cdf_reflect_second]
  nlinarith

theorem isRTI_reflect_of_isRTD {C : Copula 2} (h : IsRTD C) : (C.reflect {1}).IsRTI := by
  intro a b v hab
  have := h a b (unitInterval.symm v) hab
  simp only [Copula.cdf_reflect_second]
  rw [unitInterval.coe_symm_eq] at this
  nlinarith

theorem reflect_independence_second : (independence 2).reflect {1} = independence 2 := by
  apply Copula.ext_cdf
  intro x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, Copula.cdf_reflect_second, cdf_independence, cdf_independence, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq]
  ring

end Section5

/-- **Theorem 1.2 (second part).** For an LTI and RTD copula, `ξ(C) ≤ -ρ(C)`. -/
theorem xi_le_neg_rho_of_isLTI_isRTD (C : Copula 2) (h1 : IsLTI C) (h2 : IsRTD C) :
    C.chatterjeeXi ≤ -C.spearmanRho := by
  have h := xi_le_rho_of_isLTD_isRTI (C.reflect {1}) (isLTD_reflect_of_isLTI h1)
    (isRTI_reflect_of_isRTD h2)
  rwa [RankRegion.XiBlest.Support.xi_reflect_second, Copula.spearmanRho_reflect_second] at h

/-- **Theorem 1.2 (second equality case).** For an LTI and RTD copula,
`ξ(C) = -ρ(C)` iff `C = Π` or `C = W`. -/
theorem xi_eq_neg_rho_iff_of_isLTI_isRTD (C : Copula 2) (h1 : IsLTI C) (h2 : IsRTD C) :
    C.chatterjeeXi = -C.spearmanRho ↔ C = independence 2 ∨ C = countermonotonic := by
  have h := xi_eq_rho_iff_of_isLTD_isRTI (C.reflect {1}) (isLTD_reflect_of_isLTI h1)
    (isRTI_reflect_of_isRTD h2)
  rw [RankRegion.XiBlest.Support.xi_reflect_second, Copula.spearmanRho_reflect_second] at h
  rw [h]
  constructor
  · rintro (e | e)
    · left
      have := congrArg (fun D : Copula 2 => D.reflect {1}) e
      simpa only [Copula.reflect_reflect, reflect_independence_second] using this
    · right
      have := congrArg (fun D : Copula 2 => D.reflect {1}) e
      simpa only [Copula.reflect_reflect, reflect_comonotonic_eq_countermonotonic] using this
  · rintro (rfl | rfl)
    · left; exact reflect_independence_second
    · right
      rw [← reflect_comonotonic_eq_countermonotonic, Copula.reflect_reflect]

end Papers.Rockel2026XiTau
