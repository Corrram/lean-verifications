import Papers.Rockel2026XiTau.Source.Article

/-! # The one-dimensional lemmas of Section 5 (Lemmas 5.1 and 5.2)

For a bounded measurable `g : I → ℝ` with antiderivative `prim g u = ∫_{[0,u]} g`, the
quantities `Q(g) = ∫ g²`, `P(g) = ∫ g⁺` and `B(g) = ∫ prim g` satisfy the two deficit
identities of Lemma 5.1, hence `Q ≤ P ≤ 2B` under the sign constraints, and Lemma 5.2:
`Q = 2B` forces `g = 0` a.e. or `g = 1_{u ≤ v} - v` a.e. (and then `prim g = 0`, resp.
`prim g u = min u v - u v`, everywhere).

The general lemmas are stated in Mathlib terms (`Section5.SectionHyp`, helpers in the namespace `Section5`); the Leanify forms
`claim25_holds`, `claim26_holds`, `claim27_holds` are derived at the end. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

namespace Papers.Rockel2026XiTau

namespace Section5

/-! ## Bounded functions on the unit interval -/

/-- A function on `I` bounded in absolute value. -/
def Bdd (f : I → ℝ) : Prop := ∃ K, ∀ x, |f x| ≤ K

theorem Bdd.integrable {f : I → ℝ} (hb : Bdd f) (hm : Measurable f) : Integrable f := by
  obtain ⟨K, hK⟩ := hb
  exact Integrable.of_bound hm.aestronglyMeasurable K
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hK x)

theorem Bdd.add {f h : I → ℝ} (hf : Bdd f) (hh : Bdd h) : Bdd (fun x => f x + h x) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun x => (abs_add_le _ _).trans (add_le_add (hK x) (hL x))⟩

theorem Bdd.sub {f h : I → ℝ} (hf : Bdd f) (hh : Bdd h) : Bdd (fun x => f x - h x) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun x => (abs_sub _ _).trans (add_le_add (hK x) (hL x))⟩

theorem Bdd.mul {f h : I → ℝ} (hf : Bdd f) (hh : Bdd h) : Bdd (fun x => f x * h x) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hh
  refine ⟨K * L, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK x) (hL x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))

theorem Bdd.neg {f : I → ℝ} (hf : Bdd f) : Bdd (fun x => -f x) := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, fun x => by show |-f x| ≤ K; rw [abs_neg]; exact hK x⟩

theorem Bdd.sq {f : I → ℝ} (hf : Bdd f) : Bdd (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Bdd.max0 {f : I → ℝ} (hf : Bdd f) : Bdd (fun x => max (f x) 0) := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K, fun x => ?_⟩
  show |max (f x) 0| ≤ K
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h]; exact hK x
  · rw [max_eq_right h, abs_zero]; exact (abs_nonneg _).trans (hK x)

theorem bdd_const (c : ℝ) : Bdd (fun _ : I => c) := ⟨|c|, fun _ => le_rfl⟩

theorem bdd_coe : Bdd (fun x : I => (x : ℝ)) :=
  ⟨1, fun x => by rw [abs_of_nonneg x.2.1]; exact x.2.2⟩

theorem bdd_ite (p : I → Prop) [DecidablePred p] : Bdd (fun x => if p x then (1 : ℝ) else 0) :=
  ⟨1, fun x => by show |(if p x then (1 : ℝ) else 0)| ≤ 1; split_ifs <;> simp⟩

theorem bdd_of_continuous {f : I → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨K, fun x => by simpa [Real.norm_eq_abs] using hK x (mem_univ x)⟩

/-! ## Measure-theoretic facts on `I` -/

theorem volume_pos_of_isOpen {U : Set I} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < volume U := by
  obtain ⟨a, b, hab, hs⟩ := hU.exists_Ioo_subset hne
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [unitInterval.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- A closed property holding almost everywhere on `I` holds everywhere. -/
theorem forall_of_ae_of_isClosed {p : I → Prop} (hc : IsClosed {x | p x})
    (h : ∀ᵐ x, p x) (x : I) : p x := by
  by_contra hx
  have hpos := volume_pos_of_isOpen hc.isOpen_compl ⟨x, hx⟩
  rw [ae_iff] at h
  rw [compl_ofPred] at hpos
  exact hpos.ne' h

/-- Almost every point of `I` lies in `(0,1)` and differs from a given real `v`. -/
theorem ae_mem_Ioo_ne (v : ℝ) : ∀ᵐ x : I, 0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧ (x : ℝ) ≠ v := by
  have h0 : ∀ᵐ x : I, x ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ x : I, x ≠ 1 := by simp [ae_iff]
  have hv : ∀ᵐ x : I, (x : ℝ) ≠ v := by
    rw [ae_iff]
    push Not
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    exact Subtype.ext ((show (a : ℝ) = v from ha).trans (show (b : ℝ) = v from hb).symm)
  filter_upwards [h0, h1, hv] with x hx0 hx1 hxv
  refine ⟨lt_of_le_of_ne x.2.1 fun e => hx0 (Subtype.ext e.symm),
    lt_of_le_of_ne x.2.2 fun e => hx1 (Subtype.ext e), hxv⟩

/-- Two-valued continuous functions on `(0,1)`: a continuous `f` with `f = a` or `f = b`
pointwise, where `a < b`, agrees with one of them on all of `(0,1)`. -/
theorem dichotomy_of_continuous {f a b : ℝ → ℝ} (hf : Continuous f) (ha : Continuous a)
    (hb : Continuous b) (hlt : ∀ x ∈ Ioo (0 : ℝ) 1, a x < b x)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = a x ∨ f x = b x) :
    (∀ x ∈ Ioo (0 : ℝ) 1, f x = a x) ∨ (∀ x ∈ Ioo (0 : ℝ) 1, f x = b x) := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hne
  have e1 : f x1 = b x1 := (h x1 hx1).resolve_left h1
  have e2 : f x2 = a x2 := (h x2 hx2).resolve_right h2
  have hk : Continuous fun x => f x - (a x + b x) / 2 := by fun_prop
  have hsub : uIcc x1 x2 ⊆ Ioo 0 1 := ordConnected_Ioo.uIcc_subset hx1 hx2
  have l1 := hlt x1 hx1
  have l2 := hlt x2 hx2
  have h0 : (0 : ℝ) ∈ uIcc (f x1 - (a x1 + b x1) / 2) (f x2 - (a x2 + b x2) / 2) := by
    rw [mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨c, hc, hkc⟩ := intermediate_value_uIcc hk.continuousOn h0
  have hc' := hsub hc
  have lc := hlt c hc'
  simp only at hkc
  rcases h c hc' with e | e <;> rw [e] at hkc <;> linarith

/-! ## The antiderivative -/

/-- The antiderivative `G(u) = ∫_0^u g`. -/
noncomputable def prim (g : I → ℝ) (u : I) : ℝ := ∫ t in Iic u, g t

theorem prim_eq_interval (g : I → ℝ) (u : I) :
    prim g u = ∫ t in (0 : ℝ)..(u : ℝ), g (projIcc 0 1 zero_le_one t) := by
  unfold prim
  have h := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe
    (fun t => g (projIcc 0 1 zero_le_one t)) (Iic (u : ℝ))
  have hs : Iic (u : ℝ) ∩ Icc 0 1 = Icc 0 (u : ℝ) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨ht, h0, _⟩; exact ⟨h0, ht⟩
    · rintro ⟨h0, ht⟩; exact ⟨ht, h0, ht.trans u.property.2⟩
  simpa only [projIcc_val, show ((↑) : I → ℝ) ⁻¹' Iic (u : ℝ) = Iic u from rfl,
    Measure.restrict_restrict measurableSet_Iic, hs,
    intervalIntegral.integral_of_le u.property.1, integral_Icc_eq_integral_Ioc] using h

/-- The Leanify spelling of the antiderivative. -/
theorem leanG_eq (g : I → ℝ) (h : (0 : ℝ) ≤ 1) (x : I) :
    Leanify.Prelude.intervalIntegral 0 (x : ℝ) (fun t => g (projIcc 0 1 h t)) = prim g x :=
  (prim_eq_interval g x).symm

variable {g : I → ℝ}

theorem intervalIntegrable_ext (hm : Measurable g) (hb : Bdd g) (a b : ℝ) :
    IntervalIntegrable (fun t => g (projIcc 0 1 zero_le_one t)) volume a b := by
  obtain ⟨K, hK⟩ := hb
  refine (intervalIntegrable_const (c := K)).mono_fun
    (hm.comp continuous_projIcc.measurable).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs]
  exact (hK _).trans (le_abs_self K)

theorem continuous_primR (hm : Measurable g) (hb : Bdd g) :
    Continuous fun x : ℝ => ∫ t in (0 : ℝ)..x, g (projIcc 0 1 zero_le_one t) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_ext hm hb) 0

theorem continuous_prim (hm : Measurable g) (hb : Bdd g) : Continuous (prim g) := by
  have he : prim g = (fun x : ℝ => ∫ t in (0 : ℝ)..x, g (projIcc 0 1 zero_le_one t)) ∘
      (Subtype.val : I → ℝ) := funext fun u => prim_eq_interval g u
  rw [he]
  exact (continuous_primR hm hb).comp continuous_subtype_val

/-- `∫_0^1 G = ∫_0^1 (1 - t) g(t) dt`. -/
theorem integral_prim (hm : Measurable g) (hb : Bdd g) :
    ∫ u : I, prim g u = ∫ w : I, (1 - (w : ℝ)) * g w := by
  classical
  obtain ⟨K, hK⟩ := hb
  have hker : Integrable (fun p : I × I => if p.2 ≤ p.1 then g p.2 else 0)
      ((volume : Measure I).prod volume) := by
    refine (integrable_const K).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hm.comp measurable_snd).ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const).aestronglyMeasurable
    · split_ifs
      · simpa only [Real.norm_eq_abs] using hK p.2
      · simpa using (abs_nonneg (g p.2)).trans (hK p.2)
  calc
    (∫ u : I, prim g u) = ∫ u : I, ∫ w : I, if w ≤ u then g w else 0 := by
      unfold prim
      simp_rw [← integral_indicator measurableSet_Iic]
      rfl
    _ = ∫ w : I, ∫ u : I, if w ≤ u then g w else 0 :=
      integral_integral_swap hker
    _ = _ := by
      congr 1
      funext w
      have he : (fun u : I => if w ≤ u then g w else 0) = (Ici w).indicator (fun _ => g w) := by
        funext u
        simp only [indicator, mem_Ici]
      rw [he, integral_indicator measurableSet_Ici, setIntegral_const, Measure.real,
        unitInterval.volume_Ici, ENNReal.toReal_ofReal (by linarith [w.2.2]), smul_eq_mul]

theorem prim_le_left (hm : Measurable g) (hb : Bdd g) {c : ℝ} (hc : ∀ᵐ x, g x ≤ c) (u : I) :
    prim g u ≤ (u : ℝ) * c := by
  calc
    prim g u = ∫ t in Iic u, g t := rfl
    _ ≤ ∫ t in Iic u, c := setIntegral_mono_ae_restrict (hb.integrable hm).integrableOn
      (integrable_const c).integrableOn (ae_restrict_of_ae hc)
    _ = (u : ℝ) * c := by
      rw [setIntegral_const, Measure.real, unitInterval.volume_Iic,
        ENNReal.toReal_ofReal u.2.1, smul_eq_mul]

theorem prim_le_right (hm : Measurable g) (hb : Bdd g) (h0 : ∫ x, g x = 0) {v : ℝ}
    (hc : ∀ᵐ x, -v ≤ g x) (u : I) : prim g u ≤ (1 - (u : ℝ)) * v := by
  have hi := hb.integrable hm
  have hsplit := integral_add_compl (measurableSet_Iic (a := u)) hi
  rw [h0, compl_Iic] at hsplit
  have hle : ∫ _ in Ioi u, (-v) ≤ ∫ t in Ioi u, g t :=
    setIntegral_mono_ae_restrict (integrable_const _).integrableOn hi.integrableOn
      (ae_restrict_of_ae hc)
  rw [setIntegral_const, Measure.real, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (by linarith [u.2.2]), smul_eq_mul] at hle
  change ∫ t in Iic u, g t ≤ _
  linarith

/-! ## Lemma 5.1: the two deficit identities -/

/-- `P(g) - Q(g) = ∫ g⁺((1-v) - g⁺) + ∫ g⁻(v - g⁻)`. -/
theorem P_sub_Q_eq (hm : Measurable g) (hb : Bdd g) (h0 : ∫ x, g x = 0) (v : ℝ) :
    (∫ x, max (g x) 0) - (∫ x, g x ^ 2) =
      (∫ x, max (g x) 0 * (1 - v - max (g x) 0)) +
        ∫ x, max (-g x) 0 * (v - max (-g x) 0) := by
  have i1 : Integrable fun x => max (g x) 0 * (1 - v - max (g x) 0) :=
    (hb.max0.mul ((bdd_const _).sub hb.max0)).integrable (by fun_prop)
  have i2 : Integrable fun x => max (-g x) 0 * (v - max (-g x) 0) :=
    (hb.neg.max0.mul ((bdd_const _).sub hb.neg.max0)).integrable (by fun_prop)
  have ip : Integrable fun x => max (g x) 0 := hb.max0.integrable (by fun_prop)
  have iq : Integrable fun x => g x ^ 2 := hb.sq.integrable (by fun_prop)
  have ig := hb.integrable hm
  rw [← integral_add i1 i2]
  have hpt : ∀ x, max (g x) 0 * (1 - v - max (g x) 0) + max (-g x) 0 * (v - max (-g x) 0) =
      max (g x) 0 - g x ^ 2 - v * g x := by
    intro x
    rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have ipq : Integrable fun x => max (g x) 0 - g x ^ 2 := ip.sub iq
  simp_rw [hpt]
  rw [integral_sub ipq (ig.const_mul v), integral_sub ip iq, integral_const_mul, h0]
  ring

/-- `2B(g) - P(g) = ∫ 1_{g>0}(G - ug) + ∫ 1_{g<0}(G + (1-u)g) + ∫ 1_{g=0} G`. -/
theorem twoB_sub_P_eq (hm : Measurable g) (hb : Bdd g) :
    2 * (∫ x, prim g x) - (∫ x, max (g x) 0) =
      (∫ x, (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x)) +
        (∫ x, (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x)) +
          ∫ x, (if g x = 0 then (1 : ℝ) else 0) * prim g x := by
  have hc := continuous_prim hm hb
  have bP : Bdd (prim g) := bdd_of_continuous hc
  have mP : Measurable (prim g) := hc.measurable
  have m1 : Measurable fun x => if 0 < g x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have m2 : Measurable fun x => if g x < 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have m3 : Measurable fun x => if g x = 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const
  have i1 : Integrable fun x => (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x) :=
    ((bdd_ite _).mul (bP.sub (bdd_coe.mul hb))).integrable
      (m1.mul (mP.sub (measurable_subtype_coe.mul hm)))
  have i2 : Integrable fun x =>
      (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x) :=
    ((bdd_ite _).mul (bP.add (((bdd_const 1).sub bdd_coe).mul hb))).integrable
      (m2.mul (mP.add ((measurable_const.sub measurable_subtype_coe).mul hm)))
  have i3 : Integrable fun x => (if g x = 0 then (1 : ℝ) else 0) * prim g x :=
    ((bdd_ite _).mul bP).integrable (m3.mul mP)
  have iP : Integrable (prim g) := bP.integrable mP
  have ip : Integrable fun x => max (g x) 0 := hb.max0.integrable (by fun_prop)
  have iw : Integrable fun x : I => (1 - (x : ℝ)) * g x :=
    (((bdd_const 1).sub bdd_coe).mul hb).integrable
      ((measurable_const.sub measurable_subtype_coe).mul hm)
  have i12 : Integrable fun x : I =>
      (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x) +
        (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x) := i1.add i2
  rw [← integral_add i1 i2, ← integral_add i12 i3]
  have hpt : ∀ x : I, (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x) +
      (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x) +
      (if g x = 0 then (1 : ℝ) else 0) * prim g x =
      prim g x - max (g x) 0 + (1 - (x : ℝ)) * g x := by
    intro x
    rcases lt_trichotomy (g x) 0 with h | h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_right h.ne, max_eq_right h.le]; ring
    · rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_right (by rw [h]; exact lt_irrefl _),
        ite_eq_left h, h, max_self]; ring
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne', max_eq_left h.le]; ring
  have iPp : Integrable fun x => prim g x - max (g x) 0 := iP.sub ip
  simp_rw [hpt]
  rw [integral_add iPp iw, integral_sub iP ip, ← integral_prim hm hb]
  ring

/-! ## Lemma 5.1: the estimate `Q ≤ P ≤ 2B` -/

/-- The hypotheses of Lemmas 5.1 and 5.2 for a section `g` at level `v`. -/
structure SectionHyp (g : I → ℝ) (v : ℝ) : Prop where
  meas : Measurable g
  bdd : Bdd g
  int_zero : ∫ x, g x = 0
  range : ∀ᵐ x : I, -v ≤ g x ∧ g x ≤ 1 - v
  prim_nonneg : ∀ᵐ x : I, 0 ≤ prim g x
  left : ∀ᵐ x : I, (x : ℝ) * g x ≤ prim g x
  right : ∀ᵐ x : I, -((1 - (x : ℝ)) * g x) ≤ prim g x

namespace SectionHyp

variable {v : ℝ}

theorem nonneg_plus (h : SectionHyp g v) :
    0 ≤ᵐ[volume] fun x => max (g x) 0 * (1 - v - max (g x) 0) := by
  filter_upwards [h.range] with x hx
  rcases le_total 0 (g x) with hg | hg
  · rw [max_eq_left hg]; exact mul_nonneg hg (by linarith [hx.2])
  · rw [max_eq_right hg]; simp

theorem nonneg_minus (h : SectionHyp g v) :
    0 ≤ᵐ[volume] fun x => max (-g x) 0 * (v - max (-g x) 0) := by
  filter_upwards [h.range] with x hx
  rcases le_total 0 (-g x) with hg | hg
  · rw [max_eq_left hg]; exact mul_nonneg hg (by linarith [hx.1])
  · rw [max_eq_right hg]; simp

theorem nonneg_pos (h : SectionHyp g v) :
    0 ≤ᵐ[volume] fun x => (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x) := by
  filter_upwards [h.left] with x hx
  simp only [Pi.zero_apply]
  split_ifs
  · rw [one_mul]; linarith
  · simp

theorem nonneg_neg (h : SectionHyp g v) :
    0 ≤ᵐ[volume] fun x =>
      (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x) := by
  filter_upwards [h.right] with x hx
  simp only [Pi.zero_apply]
  split_ifs
  · rw [one_mul]; linarith
  · simp

theorem nonneg_zero (h : SectionHyp g v) :
    0 ≤ᵐ[volume] fun x => (if g x = 0 then (1 : ℝ) else 0) * prim g x := by
  filter_upwards [h.prim_nonneg] with x hx
  simp only [Pi.zero_apply]
  split_ifs
  · rw [one_mul]; exact hx
  · simp

theorem Q_le_P (h : SectionHyp g v) : (∫ x, g x ^ 2) ≤ ∫ x, max (g x) 0 := by
  have e := P_sub_Q_eq h.meas h.bdd h.int_zero v
  have n1 := integral_nonneg_of_ae h.nonneg_plus
  have n2 := integral_nonneg_of_ae h.nonneg_minus
  linarith

theorem P_le_twoB (h : SectionHyp g v) : (∫ x, max (g x) 0) ≤ 2 * ∫ x, prim g x := by
  have e := twoB_sub_P_eq h.meas h.bdd
  have n1 := integral_nonneg_of_ae h.nonneg_pos
  have n2 := integral_nonneg_of_ae h.nonneg_neg
  have n3 := integral_nonneg_of_ae h.nonneg_zero
  linarith

theorem Q_le_twoB (h : SectionHyp g v) : (∫ x, g x ^ 2) ≤ 2 * ∫ x, prim g x :=
  h.Q_le_P.trans h.P_le_twoB

/-! ## Lemma 5.2: the equality case -/

/-- In the equality case `Q = 2B`, almost every point is of one of three kinds. -/
theorem classify (h : SectionHyp g v) (hQ : (∫ x, g x ^ 2) = 2 * ∫ x, prim g x) :
    ∀ᵐ x, (g x = 1 - v ∧ prim g x = (x : ℝ) * (1 - v)) ∨ (g x = 0 ∧ prim g x = 0) ∨
      (g x = -v ∧ prim g x = (1 - (x : ℝ)) * v) := by
  have hm := h.meas
  have hb := h.bdd
  have e1 := P_sub_Q_eq hm hb h.int_zero v
  have e2 := twoB_sub_P_eq hm hb
  have hQP := h.Q_le_P
  have hPB := h.P_le_twoB
  have hc := continuous_prim hm hb
  have bP : Bdd (prim g) := bdd_of_continuous hc
  have mP : Measurable (prim g) := hc.measurable
  have i1 : Integrable fun x => max (g x) 0 * (1 - v - max (g x) 0) :=
    (hb.max0.mul ((bdd_const _).sub hb.max0)).integrable (by fun_prop)
  have i2 : Integrable fun x => max (-g x) 0 * (v - max (-g x) 0) :=
    (hb.neg.max0.mul ((bdd_const _).sub hb.neg.max0)).integrable (by fun_prop)
  have m1 : Measurable fun x => if 0 < g x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have m2 : Measurable fun x => if g x < 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have m3 : Measurable fun x => if g x = 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const
  have i3 : Integrable fun x => (if 0 < g x then (1 : ℝ) else 0) * (prim g x - (x : ℝ) * g x) :=
    ((bdd_ite _).mul (bP.sub (bdd_coe.mul hb))).integrable
      (m1.mul (mP.sub (measurable_subtype_coe.mul hm)))
  have i4 : Integrable fun x =>
      (if g x < 0 then (1 : ℝ) else 0) * (prim g x + (1 - (x : ℝ)) * g x) :=
    ((bdd_ite _).mul (bP.add (((bdd_const 1).sub bdd_coe).mul hb))).integrable
      (m2.mul (mP.add ((measurable_const.sub measurable_subtype_coe).mul hm)))
  have i5 : Integrable fun x => (if g x = 0 then (1 : ℝ) else 0) * prim g x :=
    ((bdd_ite _).mul bP).integrable (m3.mul mP)
  have n1 := integral_nonneg_of_ae h.nonneg_plus
  have n2 := integral_nonneg_of_ae h.nonneg_minus
  have n3 := integral_nonneg_of_ae h.nonneg_pos
  have n4 := integral_nonneg_of_ae h.nonneg_neg
  have n5 := integral_nonneg_of_ae h.nonneg_zero
  have a1 := (integral_eq_zero_iff_of_nonneg_ae h.nonneg_plus i1).mp (by linarith)
  have a2 := (integral_eq_zero_iff_of_nonneg_ae h.nonneg_minus i2).mp (by linarith)
  have a3 := (integral_eq_zero_iff_of_nonneg_ae h.nonneg_pos i3).mp (by linarith)
  have a4 := (integral_eq_zero_iff_of_nonneg_ae h.nonneg_neg i4).mp (by linarith)
  have a5 := (integral_eq_zero_iff_of_nonneg_ae h.nonneg_zero i5).mp (by linarith)
  filter_upwards [a1, a2, a3, a4, a5] with x h1 h2 h3 h4 h5
  simp only [Pi.zero_apply] at h1 h2 h3 h4 h5
  rcases lt_trichotomy (g x) 0 with hn | hz | hp
  · right; right
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -g x)] at h2
    have hgv : g x = -v := by
      rcases mul_eq_zero.mp h2 with e | e <;> linarith
    rw [ite_eq_left hn, one_mul, hgv] at h4
    exact ⟨hgv, by linarith⟩
  · right; left
    rw [ite_eq_left hz, one_mul] at h5
    exact ⟨hz, h5⟩
  · left
    rw [max_eq_left hp.le] at h1
    have hgv : g x = 1 - v := by
      rcases mul_eq_zero.mp h1 with e | e <;> linarith
    rw [ite_eq_left hp, one_mul, hgv] at h3
    exact ⟨hgv, by linarith⟩

/-- **Lemma 5.2.** If `Q(g) = 2B(g)` then `g = 0` a.e. (and `G = 0`), or
`g = 1_{u ≤ v} - v` a.e. (and `G(u) = min u v - u v`). -/
theorem eq_case (h : SectionHyp g v) (hv0 : 0 < v) (hv1 : v < 1)
    (hQ : (∫ x, g x ^ 2) = 2 * ∫ x, prim g x) :
    ((∀ x, prim g x = 0) ∧ ∀ᵐ x, g x = 0) ∨
      ((∀ x, prim g x = min (x : ℝ) v - (x : ℝ) * v) ∧
        ∀ᵐ x, g x = (if (x : ℝ) ≤ v then 1 else 0) - v) := by
  have hm := h.meas
  have hb := h.bdd
  have cls := h.classify hQ
  have hc := continuous_prim hm hb
  have hup1 : ∀ u, prim g u ≤ (u : ℝ) * (1 - v) :=
    prim_le_left hm hb (h.range.mono fun x hx => hx.2)
  have hup2 : ∀ u, prim g u ≤ (1 - (u : ℝ)) * v :=
    prim_le_right hm hb h.int_zero (h.range.mono fun x hx => hx.1)
  have two : ∀ᵐ x, prim g x = 0 ∨ prim g x = min (x : ℝ) v - (x : ℝ) * v := by
    filter_upwards [cls] with x hx
    rcases hx with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · right
      have h2 := hup2 x
      rw [hp] at h2 ⊢
      have hxv : (x : ℝ) ≤ v := by nlinarith
      rw [min_eq_left hxv]; ring
    · left; exact hp
    · right
      have h1 := hup1 x
      rw [hp] at h1 ⊢
      have hvx : v ≤ (x : ℝ) := by nlinarith
      rw [min_eq_right hvx]; ring
  have closed : IsClosed {x : I | prim g x = 0 ∨ prim g x = min (x : ℝ) v - (x : ℝ) * v} :=
    (isClosed_eq hc continuous_const).union (isClosed_eq hc (by fun_prop))
  have all := forall_of_ae_of_isClosed closed two
  -- endpoints: the tent vanishes at `0` and `1`
  have hend : ∀ x : I, ¬ (0 < (x : ℝ) ∧ (x : ℝ) < 1) → min (x : ℝ) v - (x : ℝ) * v = 0 := by
    intro x hx
    rcases eq_or_lt_of_le x.2.1 with h0 | h0
    · rw [← h0]; simp [hv0.le]
    · have h1 : (x : ℝ) = 1 := by
        by_contra hne; exact hx ⟨h0, lt_of_le_of_ne x.2.2 hne⟩
      rw [h1, min_eq_right hv1.le]; ring
  have hd := dichotomy_of_continuous (continuous_primR hm hb) continuous_const
    (show Continuous fun x : ℝ => min x v - x * v by fun_prop)
    (fun x hx => by
      show (0 : ℝ) < min x v - x * v
      rcases le_total x v with hxv | hxv
      · rw [min_eq_left hxv]; nlinarith [hx.1, hx.2]
      · rw [min_eq_right hxv]; nlinarith [hx.1, hx.2])
    (fun x hx => by
      have := all ⟨x, hx.1.le, hx.2.le⟩
      rwa [prim_eq_interval] at this)
  have hfull := ae_mem_Ioo_ne v
  rcases hd with hd | hd
  · have hP : ∀ x, prim g x = 0 := by
      intro x
      by_cases hx : 0 < (x : ℝ) ∧ (x : ℝ) < 1
      · rw [prim_eq_interval]; exact hd x hx
      · rcases all x with e | e
        · exact e
        · rw [e, hend x hx]
    refine Or.inl ⟨hP, ?_⟩
    filter_upwards [cls, hfull] with x hx hI
    rcases hx with ⟨_, hp⟩ | ⟨hz, _⟩ | ⟨_, hp⟩
    · rw [hP x] at hp
      nlinarith [hI.1, hI.2.1]
    · exact hz
    · rw [hP x] at hp
      nlinarith [hI.1, hI.2.1]
  · have hP : ∀ x, prim g x = min (x : ℝ) v - (x : ℝ) * v := by
      intro x
      by_cases hx : 0 < (x : ℝ) ∧ (x : ℝ) < 1
      · rw [prim_eq_interval]; exact hd x hx
      · rcases all x with e | e
        · rw [e, hend x hx]
        · exact e
    refine Or.inr ⟨hP, ?_⟩
    filter_upwards [cls, hfull] with x hx hI
    obtain ⟨hx0, hx1, hxv⟩ := hI
    rw [hP x] at hx
    rcases lt_or_gt_of_ne hxv with hlt | hlt
    · rw [ite_eq_left hlt.le, min_eq_left hlt.le] at *
      rcases hx with ⟨hg, _⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
      · exact hg
      · nlinarith
      · exfalso; nlinarith
    · rw [ite_eq_right (not_le.mpr hlt), min_eq_right hlt.le] at *
      rcases hx with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hg, _⟩
      · exfalso; nlinarith
      · nlinarith
      · rw [hg]; ring

end SectionHyp

/-! ## The Leanify forms of claims 25, 26 and 27 -/

theorem ae_of_leb {p : I → Prop} (hp : MeasurableSet {x | p x})
    (h : Leanify.Prelude.leb p = 1) : ∀ᵐ x, p x := by
  unfold Leanify.Prelude.leb at h
  have h1 : volume {x | p x} = volume (univ : Set I) := by
    rw [measure_univ, ← ENNReal.ofReal_toReal (measure_ne_top _ _), h, ENNReal.ofReal_one]
  have h2 := ae_eq_univ.mp ((ae_eq_univ_iff_measure_eq hp.nullMeasurableSet).mpr h1)
  rw [ae_iff]
  simpa only [compl_ofPred] using h2

theorem leb_of_ae {p : I → Prop} (h : ∀ᵐ x, p x) : Leanify.Prelude.leb p = 1 := by
  unfold Leanify.Prelude.leb
  have h2 : volume {x | p x}ᶜ = 0 := by
    rw [ae_iff] at h
    simpa only [compl_ofPred] using h
  rw [measure_congr (ae_eq_univ.mpr h2), measure_univ, ENNReal.toReal_one]

/-- The hypotheses of claims 25–27 give `SectionHyp`. -/
theorem sectionHyp_of_leanify {v : ℝ} {g : I → ℝ}
    (h1 : (∃ K, ∀ x, |g x| ≤ K) ∧ Measurable g ∧ ∫ x, g x = 0)
    (h2 : Source.lambda (fun x => -v ≤ g x ∧ g x ≤ 1 - v) = 1)
    (h3 : Source.lambda (fun x : I => 0 ≤ Leanify.Prelude.intervalIntegral 0 (x : ℝ)
      fun t => g (projIcc 0 1 zero_le_one t)) = 1)
    (h4 : Source.lambda (fun x : I => (x : ℝ) * g x ≤ Leanify.Prelude.intervalIntegral 0 (x : ℝ)
      fun t => g (projIcc 0 1 zero_le_one t)) = 1)
    (h5 : Source.lambda (fun x : I => -((1 - (x : ℝ)) * g x) ≤
      Leanify.Prelude.intervalIntegral 0 (x : ℝ) fun t => g (projIcc 0 1 zero_le_one t)) = 1) :
    SectionHyp g v := by
  obtain ⟨hb, hm, h0⟩ := h1
  simp only [Source.lambda, leanG_eq] at h2 h3 h4 h5
  have mP : Measurable (prim g) := (continuous_prim hm hb).measurable
  exact
    { meas := hm
      bdd := hb
      int_zero := h0
      range := ae_of_leb ((measurableSet_le measurable_const hm).inter
        (measurableSet_le hm measurable_const)) h2
      prim_nonneg := ae_of_leb (measurableSet_le measurable_const mP) h3
      left := ae_of_leb (measurableSet_le (measurable_subtype_coe.mul hm) mP) h4
      right := ae_of_leb (measurableSet_le
        ((measurable_const.sub measurable_subtype_coe).mul hm).neg mP) h5 }

end Section5

open Section5

/-- Claim 25 (Lemma 5.1, the deficit identities). -/
theorem claim25_holds : Source.claim25 := by
  intro v _ g h1 _ _ _ _
  obtain ⟨hb, hm, h0⟩ := h1
  simp only [Source.P, Source.Q, Source.B, leanG_eq]
  refine ⟨P_sub_Q_eq hm hb h0 v, ?_⟩
  convert twoB_sub_P_eq hm hb using 0

/-- Claim 26 (Lemma 5.1, `Q ≤ P ≤ 2B`). -/
theorem claim26_holds : Source.claim26 := by
  intro v _ g h1 h2 h3 h4 h5
  have H : SectionHyp g v := sectionHyp_of_leanify h1 h2 h3 h4 h5
  simp only [Source.P, Source.Q, Source.B, leanG_eq]
  exact ⟨H.Q_le_P, H.P_le_twoB⟩

/-- Claim 27 (Lemma 5.2, the equality case). -/
theorem claim27_holds : Source.claim27 := by
  intro v hv g h1 h2 h3 h4 h5 hQ
  have H : SectionHyp g v := sectionHyp_of_leanify h1 h2 h3 h4 h5
  simp only [Source.Q, Source.B, leanG_eq] at hQ
  rcases H.eq_case hv.1 hv.2 hQ with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl (leb_of_ae h)
  · refine Or.inr (leb_of_ae (h.mono fun x hx => ?_))
    rw [hx]

end Papers.Rockel2026XiTau
