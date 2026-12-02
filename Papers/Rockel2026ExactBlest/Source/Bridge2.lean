import Papers.Rockel2026ExactBlest.Source.Bridge

/-! # The article's statements and the formalization of its results, continued:
the derivative of `Φ(r) - r`, and the dual potentials of Propositions 4.3 and 4.4 -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

theorem claim28 : claim28 := by
  intro x hx
  rw [Phi_eq ⟨hx.1, by linarith [hx.2]⟩, Papers.Rockel2026ExactBlest.rhoBoundary]
  by_cases h0 : 0 ≤ x
  · have : x = 0 := le_antisymm hx.2 h0
    subst this
    norm_num
  · rw [ite_eq_right h0]; ring

theorem claim30 : claim30 := by
  intro x hx
  rw [Phi_eq ⟨by linarith [hx.1], hx.2⟩, Papers.Rockel2026ExactBlest.rhoBoundary, ite_eq_left hx.1]
  ring

theorem claim29 : claim29 := by
  intro x hx
  refine ⟨?_, fun hlt => ?_⟩
  · have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ (4 / 3 : ℝ)) (1 * (4 / 3) * (1 + x) ^ ((4 / 3 : ℝ) - 1)) x :=
      ((hasDerivAt_id' x).const_add 1).rpow_const (Or.inr (by norm_num))
    have h2 : HasDerivAt (fun y : ℝ => y + 1 - 3 / 4 * (1 + y) ^ (4 / 3 : ℝ))
        (1 - 3 / 4 * (1 * (4 / 3) * (1 + x) ^ ((4 / 3 : ℝ) - 1))) x :=
      ((hasDerivAt_id' x).add_const 1).sub (h1.const_mul (3 / 4))
    have he : (1 : ℝ) - 3 / 4 * (1 * (4 / 3) * (1 + x) ^ ((4 / 3 : ℝ) - 1)) = 1 - (1 + x) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]; ring
    rw [he] at h2
    exact h2.hasDerivWithinAt
  · have : (1 + x) ^ (1 / 3 : ℝ) < 1 := Real.rpow_lt_one (by linarith [hx.1]) (by linarith) (by norm_num)
    linarith

theorem claim31 : claim31 := by
  intro x hx
  refine ⟨?_, fun hlt => ?_⟩
  · have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ (4 / 3 : ℝ)) (-1 * (4 / 3) * (1 - x) ^ ((4 / 3 : ℝ) - 1)) x :=
      ((hasDerivAt_id' x).const_sub 1).rpow_const (Or.inr (by norm_num))
    have h2 : HasDerivAt (fun y : ℝ => 1 - y - 3 / 4 * (1 - y) ^ (4 / 3 : ℝ))
        (-1 - 3 / 4 * (-1 * (4 / 3) * (1 - x) ^ ((4 / 3 : ℝ) - 1))) x :=
      ((hasDerivAt_id' x).const_sub 1).sub (h1.const_mul (3 / 4))
    have he : (-1 : ℝ) - 3 / 4 * (-1 * (4 / 3) * (1 - x) ^ ((4 / 3 : ℝ) - 1)) = (1 - x) ^ (1 / 3 : ℝ) - 1 := by
      rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]; ring
    rw [he] at h2
    exact h2.hasDerivWithinAt
  · have : (1 - x) ^ (1 / 3 : ℝ) < 1 := Real.rpow_lt_one (by linarith [hx.2]) (by linarith) (by norm_num)
    linarith

/-! ## Potentials given by their derivatives -/

/-- A function that is `p` up to `c` and `q` after it is interval integrable. -/
theorem intervalIntegrable_ite_le {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (c a b : ℝ) :
    IntervalIntegrable (fun x => if x ≤ c then p x else q x) volume a b := by
  rw [intervalIntegrable_iff]
  have he : (fun x => if x ≤ c then p x else q x) = (Set.Iic c).piecewise p q := by
    funext x
    simp [Set.piecewise]
  rw [he]
  have hpI : Integrable p (volume.restrict (Set.uIoc a b)) :=
    (hp.integrableOn_uIcc).mono_set Set.uIoc_subset_uIcc
  have hqI : Integrable q (volume.restrict (Set.uIoc a b)) :=
    (hq.integrableOn_uIcc).mono_set Set.uIoc_subset_uIcc
  exact Integrable.piecewise measurableSet_Iic hpI.integrableOn hqI.integrableOn

/-- A continuous function that vanishes at `a` and has the derivative `g'` off a countable
set is the integral from `a` of any `g` that agrees with `g'` off that set. -/
theorem eq_integral_of_deriv {f g g' : ℝ → ℝ} {a x : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hf : Continuous f) (hfa : f a = 0) (hd : ∀ t, t ∉ s → HasDerivAt f (g' t) t)
    (hi : IntervalIntegrable g' volume a x) (hgg : ∀ t ∈ Set.uIoc a x, t ∉ s → g t = g' t) :
    0 + Leanify.Prelude.intervalIntegral a x g = f x := by
  unfold Leanify.Prelude.intervalIntegral
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a x → g t = g' t := by
    filter_upwards [hs.ae_notMem volume] with t ht hmem
    exact hgg t hmem ht
  rw [intervalIntegral.integral_congr_ae hae,
    integral_eq_of_hasDerivAt_off_countable f g' hs hf.continuousOn (fun t ht => hd t ht.2) hi, hfa]
  ring

/-! ## Proposition 4.3 -/

theorem varphi_eq {w : ℝ} (hw : 1 / 2 ≤ w ∧ w < 1) (x : I) :
    varphi w x = Papers.Rockel2026ExactBlest.paperPhiA w x := by
  have hx0 := x.2.1
  have hx1 := x.2.2
  refine eq_integral_of_deriv (s := {1 - w, 1}) (by simp) (Papers.Rockel2026ExactBlest.continuous_phiA _)
    (Papers.Rockel2026ExactBlest.paperPotentialsA_normalized w (by linarith [hw.1])).1
    (fun t ht => Papers.Rockel2026ExactBlest.hasDerivAt_paperPhiA w t (fun h => ht (by simp [h])))
    (intervalIntegrable_ite_le (by fun_prop) (by fun_prop) _ _ _) ?_
  intro t ht hts
  have ht1 : t ≠ 1 - w := fun h => hts (by simp [h])
  have ht2 : t ≠ 1 := fun h => hts (by simp [h])
  have hmem : min (1 - w) (x : ℝ) < t ∧ t ≤ max (1 - w) (x : ℝ) := ht
  have hpos : 0 < t := lt_of_le_of_lt (le_min (by linarith [hw.2]) hx0) hmem.1
  have hle : t ≤ 1 := le_trans hmem.2 (max_le (by linarith [hw.1]) hx1)
  have hlt : t < 1 := lt_of_le_of_ne hle ht2
  unfold kappa
  by_cases h : t ≤ 1 - w
  · rw [ite_eq_left (show 0 < t ∧ t < 1 - w from ⟨hpos, lt_of_le_of_ne h ht1⟩), ite_eq_left h]
  · rw [ite_eq_right (show ¬(0 < t ∧ t < 1 - w) from fun h' => h h'.2.le),
      ite_eq_left (show 1 - w < t ∧ t < 1 from ⟨not_le.mp h, hlt⟩), ite_eq_right h]

theorem psi_eq {w : ℝ} (hw : 1 / 2 ≤ w ∧ w < 1) (z : I) :
    psi w z = Papers.Rockel2026ExactBlest.paperPsiA w z := by
  have hz0 := z.2.1
  have hz1 := z.2.2
  refine eq_integral_of_deriv (s := {w, 1}) (by simp) (Papers.Rockel2026ExactBlest.continuous_psiA _)
    (Papers.Rockel2026ExactBlest.paperPotentialsA_normalized w (by linarith [hw.1])).2
    (fun t ht => Papers.Rockel2026ExactBlest.hasDerivAt_paperPsiA w t (fun h => ht (by simp [h])))
    (intervalIntegrable_ite_le (by fun_prop) (by fun_prop) _ _ _) ?_
  intro t ht hts
  have ht1 : t ≠ w := fun h => hts (by simp [h])
  have ht2 : t ≠ 1 := fun h => hts (by simp [h])
  have hmem : min 0 (z : ℝ) < t ∧ t ≤ max 0 (z : ℝ) := ht
  have hpos : 0 < t := by rw [min_eq_left hz0] at hmem; exact hmem.1
  have hle : t ≤ 1 := le_trans hmem.2 (max_le (by norm_num) hz1)
  have hlt : t < 1 := lt_of_le_of_ne hle ht2
  unfold kappa
  by_cases h : t ≤ w
  · rw [ite_eq_left (show 0 < t ∧ t < w from ⟨hpos, lt_of_le_of_ne h ht1⟩), ite_eq_left h]
  · rw [ite_eq_right (show ¬(0 < t ∧ t < w) from fun h' => h h'.2.le),
      ite_eq_left (show w < t ∧ t < 1 from ⟨not_le.mp h, hlt⟩), ite_eq_right h]

theorem d_eq (k x z : ℝ) : d k x z = Papers.Rockel2026ExactBlest.cost k x z := rfl

theorem claim51 : claim51 := by
  intro w hw x z
  rw [varphi_eq hw, psi_eq hw, d_eq]
  exact Papers.Rockel2026ExactBlest.paper_dualA w x z hw.1 hw.2.le x.2 z.2

theorem contactA_iff {w : ℝ} (hw : 1 / 2 ≤ w ∧ w < 1) (x z : I) :
    varphi w x + psi w z = d (kappa w) x z ↔
      ((x : ℝ) ≤ 1 - w ∧ (z : ℝ) = 1 - x) ∨ (1 - w ≤ (x : ℝ) ∧ (z : ℝ) = x + w - 1) ∨
        (w = 1 / 2 ∧ 1 / 2 ≤ (x : ℝ) ∧ (z : ℝ) = 1 / 2) := by
  rw [varphi_eq hw, psi_eq hw, d_eq, ← Papers.Rockel2026ExactBlest.paper_contactA w x z hw.1 hw.2 x.2 z.2]
  exact sub_eq_zero.symm

theorem S_iff (w : ℝ) (x z : I) :
    S w x z ↔ ((x : ℝ) ≤ 1 - w ∧ (z : ℝ) = 1 - x) ∨ (1 - w ≤ (x : ℝ) ∧ (z : ℝ) = x + w - 1) := by
  unfold S
  constructor
  · rintro (⟨t, ht, rfl, hz⟩ | ⟨t, ht, rfl, hz⟩)
    · exact Or.inl ⟨ht.2, hz⟩
    · exact Or.inr ⟨ht.1, hz⟩
  · rintro (h | h)
    · exact Or.inl ⟨x, ⟨x.2.1, h.1⟩, rfl, h.2⟩
    · exact Or.inr ⟨x, ⟨h.1, x.2.2⟩, rfl, h.2⟩

theorem claim52 : claim52 := by
  intro w hw hlt x z
  rw [contactA_iff hw, S_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.1 (ne_of_gt hlt)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem claim53 : claim53 := by
  intro w hw he x z
  rw [contactA_iff hw]
  subst he
  rw [S_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨⟨h.2.1, x.2.2⟩, h.2.2⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, h.1.1, h.2⟩)

/-! ## Proposition 4.4 -/

/-- A function that is `p` up to `c` and an interval integrable `q` after it is interval
integrable. -/
theorem intervalIntegrable_ite_le' {p q : ℝ → ℝ} (hp : Continuous p)
    (hq : ∀ a b : ℝ, IntervalIntegrable q volume a b) (c a b : ℝ) :
    IntervalIntegrable (fun x => if x ≤ c then p x else q x) volume a b := by
  rw [intervalIntegrable_iff]
  have he : (fun x => if x ≤ c then p x else q x) = (Set.Iic c).piecewise p q := by
    funext x
    simp [Set.piecewise]
  rw [he]
  have hpI : Integrable p (volume.restrict (Set.uIoc a b)) :=
    (hp.integrableOn_uIcc).mono_set Set.uIoc_subset_uIcc
  have hqI : Integrable q (volume.restrict (Set.uIoc a b)) := intervalIntegrable_iff.mp (hq a b)
  exact Integrable.piecewise measurableSet_Iic hpI.integrableOn hqI.integrableOn

theorem kappa38_eq {b : ℝ} (hb : 0 < b ∧ b < 1 / 2) : kappa38 b = 2 * (1 - b) / b := by
  unfold kappa38
  rw [ite_eq_right (show ¬(1 / 2 ≤ b ∧ b < 1) from fun h => by linarith [h.1, hb.2]), ite_eq_left hb]

theorem varphi41_eq {b : ℝ} (hb : 0 < b ∧ b < 1 / 2) (x : I) :
    varphi41 b x = Papers.Rockel2026ExactBlest.paperPhiB b x := by
  have hx0 := x.2.1
  have hx1 := x.2.2
  unfold varphi41
  rw [ite_eq_right (show ¬(1 / 2 ≤ b ∧ b < 1) from fun h => by linarith [h.1, hb.2]), ite_eq_left hb]
  refine eq_integral_of_deriv (s := {1 - b, 1}) (by simp) (Papers.Rockel2026ExactBlest.continuous_phiB _)
    (Papers.Rockel2026ExactBlest.paperPotentialsB_normalized b hb.1 hb.2).1
    (fun t ht => Papers.Rockel2026ExactBlest.hasDerivAt_paperPhiB b t (by linarith [hb.2]) (fun h => ht (by simp [h])))
    (intervalIntegrable_ite_le (by fun_prop) (by fun_prop) _ _ _) ?_
  intro t ht hts
  have ht1 : t ≠ 1 - b := fun h => hts (by simp [h])
  have ht2 : t ≠ 1 := fun h => hts (by simp [h])
  have hmem : min (1 - b) (x : ℝ) < t ∧ t ≤ max (1 - b) (x : ℝ) := ht
  have hpos : 0 < t := lt_of_le_of_lt (le_min (by linarith [hb.2]) hx0) hmem.1
  have hle : t ≤ 1 := le_trans hmem.2 (max_le (by linarith [hb.1]) hx1)
  have hlt : t < 1 := lt_of_le_of_ne hle ht2
  rw [kappa38_eq hb]
  unfold zMinus
  by_cases h : t ≤ 1 - b
  · rw [ite_eq_left (show 0 < t ∧ t < 1 - b from ⟨hpos, lt_of_le_of_ne h ht1⟩), ite_eq_left h]
  · rw [ite_eq_right (show ¬(0 < t ∧ t < 1 - b) from fun h' => h h'.2.le),
      ite_eq_left (show 1 - b < t ∧ t < 1 from ⟨not_le.mp h, hlt⟩), ite_eq_right h]

theorem psi42_eq {b : ℝ} (hb : 0 < b ∧ b < 1 / 2) (z : I) :
    psi42 b z = Papers.Rockel2026ExactBlest.paperPsiB b z := by
  have hz0 := z.2.1
  have hz1 := z.2.2
  have h1b : 0 < 1 - 2 * b := by linarith [hb.2]
  unfold psi42
  rw [ite_eq_right (show ¬(1 / 2 ≤ b ∧ b < 1) from fun h => by linarith [h.1, hb.2]), ite_eq_left hb]
  have hg' : (fun t : ℝ => Papers.Rockel2026ExactBlest.paperR b t * (Papers.Rockel2026ExactBlest.paperR b t - 2 * (2 * (1 - b) / b) * t)) =
      fun t => if t ≤ b / (2 * (1 - b)) then
          (2 * (1 - b) * t + 1 - b) * ((2 * (1 - b) * t + 1 - b) - 2 * (2 * (1 - b) / b) * t)
        else (fun t => if t ≤ b then
          ((1 - b) * (1 - 2 * t) / (1 - 2 * b)) * (((1 - b) * (1 - 2 * t) / (1 - 2 * b)) - 2 * (2 * (1 - b) / b) * t)
          else (1 - t) * ((1 - t) - 2 * (2 * (1 - b) / b) * t)) t := by
    funext t
    unfold Papers.Rockel2026ExactBlest.paperR
    beta_reduce
    split_ifs <;> rfl
  refine eq_integral_of_deriv (s := {b / (2 * (1 - b)), b, 1}) (by simp)
    (Papers.Rockel2026ExactBlest.continuous_psiB _ (by linarith [hb.2]) (by linarith [hb.1]))
    (Papers.Rockel2026ExactBlest.paperPotentialsB_normalized b hb.1 hb.2).2
    (fun t ht => Papers.Rockel2026ExactBlest.hasDerivAt_paperPsiB b t (fun h => ht (by simp [h])) (fun h => ht (by simp [h])))
    (by
      rw [hg']
      exact intervalIntegrable_ite_le' (by fun_prop)
        (fun a b' => intervalIntegrable_ite_le (by fun_prop) (by fun_prop) _ _ _) _ _ _) ?_
  intro t ht hts
  have ht1 : t ≠ b / (2 * (1 - b)) := fun h => hts (by simp [h])
  have ht2 : t ≠ b := fun h => hts (by simp [h])
  have ht3 : t ≠ 1 := fun h => hts (by simp [h])
  have hmem : min 0 (z : ℝ) < t ∧ t ≤ max 0 (z : ℝ) := ht
  have hpos : 0 < t := by rw [min_eq_left hz0] at hmem; exact hmem.1
  have hle : t ≤ 1 := le_trans hmem.2 (max_le (by norm_num) hz1)
  have hlt : t < 1 := lt_of_le_of_ne hle ht3
  rw [kappa38_eq hb]
  unfold RMinus RPlus Papers.Rockel2026ExactBlest.Source.z Papers.Rockel2026ExactBlest.paperR
  by_cases h1 : t ≤ b / (2 * (1 - b))
  · rw [ite_eq_left (show 0 < t ∧ t < b / (2 * (1 - b)) from ⟨hpos, lt_of_le_of_ne h1 ht1⟩), ite_eq_left h1]
  · by_cases h2 : t ≤ b
    · rw [ite_eq_right (show ¬(0 < t ∧ t < b / (2 * (1 - b))) from fun h' => h1 h'.2.le),
        ite_eq_left (show b / (2 * (1 - b)) < t ∧ t < b from ⟨not_le.mp h1, lt_of_le_of_ne h2 ht2⟩),
        ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right (show ¬(0 < t ∧ t < b / (2 * (1 - b))) from fun h' => h1 h'.2.le),
        ite_eq_right (show ¬(b / (2 * (1 - b)) < t ∧ t < b) from fun h' => h2 h'.2.le),
        ite_eq_left (show b < t ∧ t < 1 from ⟨not_le.mp h2, hlt⟩), ite_eq_right h1, ite_eq_right h2]

theorem claim54 : claim54 := by
  intro b hb x z
  rw [varphi41_eq hb, psi42_eq hb, d_eq, kappa38_eq hb]
  exact Papers.Rockel2026ExactBlest.paper_dualB b x z hb.1 hb.2 x.2 z.2

theorem claim55 : claim55 := by
  intro b hb x z
  rw [varphi41_eq hb, psi42_eq hb, d_eq, kappa38_eq hb, R_eq_paperR,
    ← Papers.Rockel2026ExactBlest.paper_contactB b x z hb.1 hb.2 x.2 z.2]
  exact sub_eq_zero.symm

/-! ## The integral formula for `η` and the coupling representation (Lemma 2.1) -/

open Papers.Rockel2026XiBlest

theorem claim6 : claim6 := by
  intro F hF
  obtain ⟨C, rfl⟩ := exists_toLF hF
  have hc : Continuous (fun p : I × I => C.cdf ![p.1, p.2]) := by fun_prop
  have hint : ∀ g : I × I → ℝ, Continuous g → Integrable g ((volume : Measure I).prod volume) :=
    fun g hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun p : I × I => (1 - (p.1 : ℝ)) * C.cdf ![p.1, p.2]) ((volume : Measure I).prod volume) :=
    hint _ (by fun_prop)
  have h2 : Integrable (fun p : I × I => (1 - (p.2 : ℝ)) * C.cdf ![p.1, p.2]) ((volume : Measure I).prod volume) :=
    hint _ (by fun_prop)
  have h3 : Integrable (fun p : I × I => (2 - (p.1 : ℝ) - p.2) * C.cdf ![p.1, p.2]) ((volume : Measure I).prod volume) :=
    hint _ (by fun_prop)
  have eA : (∫ v : I, ∫ u : I, (1 - (u : ℝ)) * toLF C u v) =
      ∫ p : I × I, (1 - (p.1 : ℝ)) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume) :=
    (integral_prod_symm _ h1).symm
  have eB : (∫ a : I, ∫ b : I, (1 - (b : ℝ)) * transpose (toLF C) b a) =
      ∫ p : I × I, (1 - (p.2 : ℝ)) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume) :=
    (integral_prod _ h2).symm
  have eT : (∫ v : I, ∫ u : I, (2 - (u : ℝ) - v) * toLF C u v) =
      ∫ p : I × I, (2 - (p.1 : ℝ) - p.2) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume) :=
    (integral_prod_symm _ h3).symm
  show (((24 * ∫ v : I, ∫ u : I, (1 - (u : ℝ)) * toLF C u v) - 2) +
      ((24 * ∫ a : I, ∫ b : I, (1 - (b : ℝ)) * transpose (toLF C) b a) - 2)) / 2 =
    (12 * ∫ v : I, ∫ u : I, (2 - (u : ℝ) - v) * toLF C u v) - 2
  rw [eA, eB, eT]
  have hsum : (∫ p : I × I, (2 - (p.1 : ℝ) - p.2) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume)) =
      (∫ p : I × I, (1 - (p.1 : ℝ)) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume)) +
        ∫ p : I × I, (1 - (p.2 : ℝ)) * C.cdf ![p.1, p.2] ∂((volume : Measure I).prod volume) := by
    rw [← integral_add h1 h2]
    congr 1
    funext p
    ring
  rw [hsum]
  ring

theorem measureOf_toLF (C : Copula 2) : measureOf (toLF C) = sqMeasure C :=
  measureOf_eq (toLF_apply C)

/-- An expectation under the coupling associated with a copula. -/
theorem couplingExpectation_toLF (C : Copula 2) (f : I → I → ℝ) :
    couplingExpectation (couplingOfCopula (toLF C)) f =
      ∫ y, f (unitInterval.symm (y 0)) (unitInterval.symm (y 1)) ∂C.toMeasure := by
  rw [couplingExpectation_couplingOfCopula (copulas_toLF C).1, measureOf_toLF, sqMeasure, integral_map_equiv]
  rfl

theorem rho_moment (C : Copula 2) :
    C.spearmanRho = 12 * (∫ y, (1 - (y 0 : ℝ)) * (1 - (y 1 : ℝ)) ∂C.toMeasure) - 3 := by
  rw [← Copula.spearmanRho_survivalCopula C, Copula.spearmanRho, Copula.survivalCopula,
    Copula.integral_reflect _ _ _ (by fun_prop)]
  simp only [Copula.reflectPoint, Finset.mem_univ, ite_true, unitInterval.coe_symm_eq]

theorem claim7 : claim7 := by
  intro F hF γ hγ
  obtain ⟨C, rfl⟩ := exists_toLF hF
  have e : γ = couplingOfCopula (toLF C) := funext hγ
  subst e
  rw [transpose_toLF, rho_toLF, nu_toLF, nu_toLF, eta_toLF]
  simp only [couplingExpectation_toLF, unitInterval.coe_symm_eq]
  refine ⟨rho_moment C, Papers.Rockel2026ExactBlest.nu_moment C, Papers.Rockel2026ExactBlest.nu_transpose_moment C, ?_⟩
  rw [Papers.Rockel2026ExactBlest.eta_moment]
  congr 3
  funext y
  ring

end Papers.Rockel2026ExactBlest.Source.Bridge
