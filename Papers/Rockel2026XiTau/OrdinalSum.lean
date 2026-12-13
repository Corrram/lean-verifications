import Papers.Rockel2026XiTau.Source.Article
import Copula

/-! # Ordinal sums of product copulas (Proposition 4.3, `prop:ordinal-sum`)

The data are countably many pairwise disjoint intervals `(a_n, b_n) ⊆ [0,1]`, some of them
possibly degenerate, whose lengths `L_n = b_n - a_n` sum to `1`. The function
`F(u,v) = ∑ₙ wₙ(u) wₙ(v) / Lₙ`, with `wₙ(u) = min(max(u - aₙ, 0), Lₙ)`, is the ordinal sum of
product copulas on these intervals.

* `Data`: the intervals indexed by `ℕ`; `Data.K`: the conditional distribution function
  `K(t,v) = clamp((v - aₙ)/Lₙ)` for `t ∈ (aₙ, bₙ)` and `K(t,v) = 1_{t ≤ v}` for `t` in no
  interval. It is nonincreasing in `t`, and `F(u,v) = ∫₀ᵘ K(t,v) dt` because the complement of
  the intervals in `[0,1]` is null.
* `claim11_holds`, `claim13_holds`: the article's statements (copula and SI).
* `ordinal_xi`, `ordinal_tau`: for a library copula `C` with this distribution function,
  `ξ(C) = τ(C) = 1 - ∑ₙ Lₙ²`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval Topology

namespace Papers.Rockel2026XiTau

namespace OrdinalSum

/-- Countably many pairwise disjoint subintervals of `[0,1]` with total length `1`. -/
structure Data where
  a : ℕ → ℝ
  b : ℕ → ℝ
  a_nonneg : ∀ n, 0 ≤ a n
  a_le_b : ∀ n, a n ≤ b n
  b_le_one : ∀ n, b n ≤ 1
  disj : ∀ n m, n ≠ m → b n ≤ a m ∨ b m ≤ a n
  tsum_L : ∑' n, (b n - a n) = 1

namespace Data

variable (D : Data)

/-- Length of the `n`th interval. -/
def L (n : ℕ) : ℝ := D.b n - D.a n

/-- The `n`th open interval. -/
def blk (n : ℕ) : Set ℝ := Ioo (D.a n) (D.b n)

/-- The union of the intervals. -/
def U : Set ℝ := ⋃ n, D.blk n

/-- `w n u = |(a_n, b_n) ∩ (-∞, u]|`. -/
noncomputable def w (n : ℕ) (u : ℝ) : ℝ := min (max (u - D.a n) 0) (D.L n)

/-- The local coordinate `clamp((v - a_n)/L_n)` (zero for a degenerate interval). -/
noncomputable def g (n : ℕ) (v : ℝ) : ℝ := D.w n v / D.L n

open Classical in
/-- The conditional distribution function of the ordinal sum. -/
noncomputable def K (x v : ℝ) : ℝ :=
  if x ∈ D.U then ∑' n, (if x ∈ D.blk n then D.g n v else 0) else if x ≤ v then 1 else 0

/-- The distribution function of the ordinal sum. -/
noncomputable def G (u v : ℝ) : ℝ := ∑' n, D.w n u * D.w n v / D.L n

variable {D}

theorem L_nonneg (n : ℕ) : 0 ≤ D.L n := sub_nonneg.2 (D.a_le_b n)

theorem L_le_one (n : ℕ) : D.L n ≤ 1 := by
  unfold L; linarith [D.a_nonneg n, D.b_le_one n]

theorem w_nonneg (n : ℕ) (u : ℝ) : 0 ≤ D.w n u := le_min (le_max_right _ _) (L_nonneg n)

theorem w_le_L (n : ℕ) (u : ℝ) : D.w n u ≤ D.L n := min_le_right _ _

theorem w_mono (n : ℕ) : Monotone (D.w n) := fun _ _ h =>
  min_le_min (max_le_max (sub_le_sub_right h _) le_rfl) le_rfl

theorem continuous_w (n : ℕ) : Continuous (D.w n) :=
  ((continuous_id.sub continuous_const).max continuous_const).min continuous_const

theorem w_of_le {n : ℕ} {u : ℝ} (h : u ≤ D.a n) : D.w n u = 0 := by
  unfold w; rw [max_eq_right (by linarith)]; exact min_eq_left (L_nonneg n)

theorem w_of_ge {n : ℕ} {u : ℝ} (h : D.b n ≤ u) : D.w n u = D.L n := by
  unfold w L; rw [max_eq_left (by linarith [D.a_le_b n])]; exact min_eq_right (by linarith)

theorem w_of_mem {n : ℕ} {u : ℝ} (h1 : D.a n ≤ u) (h2 : u ≤ D.b n) : D.w n u = u - D.a n := by
  unfold w L; rw [max_eq_left (by linarith)]; exact min_eq_left (by linarith)

theorem w_of_L_eq_zero {n : ℕ} (h : D.L n = 0) (u : ℝ) : D.w n u = 0 :=
  le_antisymm ((w_le_L n u).trans h.le) (w_nonneg n u)

theorem w_one (n : ℕ) : D.w n 1 = D.L n := w_of_ge (D.b_le_one n)

theorem w_zero (n : ℕ) : D.w n 0 = 0 := w_of_le (D.a_nonneg n)

theorem g_nonneg (n : ℕ) (v : ℝ) : 0 ≤ D.g n v := div_nonneg (w_nonneg n v) (L_nonneg n)

theorem g_le_one (n : ℕ) (v : ℝ) : D.g n v ≤ 1 := by
  rcases (L_nonneg (D := D) n).eq_or_lt with h | h
  · unfold g; rw [← h, div_zero]; exact zero_le_one
  · exact div_le_one_of_le₀ (w_le_L n v) (L_nonneg n)

theorem g_mono (n : ℕ) : Monotone (D.g n) := fun _ _ h =>
  div_le_div_of_nonneg_right (w_mono n h) (L_nonneg n)

theorem continuous_g (n : ℕ) : Continuous (D.g n) := (continuous_w n).div_const _

theorem g_of_le {n : ℕ} {v : ℝ} (h : v ≤ D.a n) : D.g n v = 0 := by
  unfold g; rw [w_of_le h, zero_div]

theorem g_of_ge {n : ℕ} {v : ℝ} (h : D.b n ≤ v) (hL : 0 < D.L n) : D.g n v = 1 := by
  unfold g; rw [w_of_ge h]; exact div_self hL.ne'

theorem g_of_mem {n : ℕ} {v : ℝ} (h1 : D.a n ≤ v) (h2 : v ≤ D.b n) :
    D.g n v = (v - D.a n) / D.L n := by
  unfold g; rw [w_of_mem h1 h2]

theorem L_mul_g (n : ℕ) (v : ℝ) : D.L n * D.g n v = D.w n v := by
  rcases (L_nonneg (D := D) n).eq_or_lt with h | h
  · rw [← h, zero_mul, w_of_L_eq_zero h.symm]
  · unfold g; exact mul_div_cancel₀ _ h.ne'

theorem w_mul_g (n : ℕ) (u v : ℝ) : D.w n u * D.g n v = D.w n u * D.w n v / D.L n := by
  unfold g; ring

theorem L_pos_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ D.blk n) : 0 < D.L n := by
  unfold L; linarith [hx.1, hx.2]

theorem not_mem_of_ne {j n : ℕ} {x : ℝ} (hx : x ∈ D.blk j) (hn : n ≠ j) : x ∉ D.blk n := by
  intro hx'
  rcases D.disj n j hn with h | h
  · linarith [hx.1, hx'.2]
  · linarith [hx.2, hx'.1]

theorem blk_disjoint : Pairwise (Function.onFun Disjoint D.blk) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  exact not_mem_of_ne hx hnm.symm hx'

theorem measurableSet_blk (n : ℕ) : MeasurableSet (D.blk n) := measurableSet_Ioo

theorem measurableSet_U : MeasurableSet D.U := MeasurableSet.iUnion fun n => measurableSet_blk n

theorem mem_U {x : ℝ} : x ∈ D.U ↔ ∃ n, x ∈ D.blk n := Set.mem_iUnion

theorem U_subset : D.U ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_U.1 hx
  exact ⟨(D.a_nonneg n).trans hn.1.le, hn.2.le.trans (D.b_le_one n)⟩

theorem K_of_mem {j : ℕ} {x : ℝ} (hx : x ∈ D.blk j) (v : ℝ) : D.K x v = D.g j v := by
  classical
  unfold K
  rw [ite_eq_left (mem_U.2 ⟨j, hx⟩), tsum_eq_single j (fun n hn => ite_eq_right (not_mem_of_ne hx hn)),
    ite_eq_left hx]

theorem K_of_not_mem {x : ℝ} (hx : x ∉ D.U) (v : ℝ) :
    D.K x v = if x ≤ v then 1 else 0 := by
  classical
  unfold K
  rw [ite_eq_right hx]

theorem K_nonneg (x v : ℝ) : 0 ≤ D.K x v := by
  by_cases hx : x ∈ D.U
  · obtain ⟨j, hj⟩ := mem_U.1 hx
    rw [K_of_mem hj]; exact g_nonneg j v
  · rw [K_of_not_mem hx]; split_ifs <;> norm_num

theorem K_le_one (x v : ℝ) : D.K x v ≤ 1 := by
  by_cases hx : x ∈ D.U
  · obtain ⟨j, hj⟩ := mem_U.1 hx
    rw [K_of_mem hj]; exact g_le_one j v
  · rw [K_of_not_mem hx]; split_ifs <;> norm_num

/-- The kernel is nonincreasing in the conditioning variable. -/
theorem K_anti {x y : ℝ} (hxy : x ≤ y) (v : ℝ) : D.K y v ≤ D.K x v := by
  by_cases hy : y ∈ D.U <;> by_cases hx : x ∈ D.U
  · obtain ⟨k, hk⟩ := mem_U.1 hy
    obtain ⟨j, hj⟩ := mem_U.1 hx
    rw [K_of_mem hk, K_of_mem hj]
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    rcases D.disj j k hjk with h | h
    · by_cases hv : v ≤ D.a k
      · rw [g_of_le hv]; exact g_nonneg j v
      · rw [g_of_ge (by linarith) (L_pos_of_mem hj)]; exact g_le_one k v
    · exfalso; linarith [hj.1, hk.2]
  · obtain ⟨k, hk⟩ := mem_U.1 hy
    rw [K_of_mem hk, K_of_not_mem hx]
    split_ifs with hv
    · exact g_le_one k v
    · have hxa : x ≤ D.a k := by
        by_contra h
        exact hx (mem_U.2 ⟨k, ⟨lt_of_not_ge h, hxy.trans_lt hk.2⟩⟩)
      rw [g_of_le (by linarith)]
  · obtain ⟨j, hj⟩ := mem_U.1 hx
    rw [K_of_not_mem hy, K_of_mem hj]
    split_ifs with hv
    · have hyb : D.b j ≤ y := by
        by_contra h
        exact hy (mem_U.2 ⟨j, ⟨hj.1.trans_le hxy, lt_of_not_ge h⟩⟩)
      rw [g_of_ge (hyb.trans hv) (L_pos_of_mem hj)]
    · exact g_nonneg j v
  · rw [K_of_not_mem hy, K_of_not_mem hx]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · exact zero_le_one
    · exact le_rfl

theorem measurable_K : Measurable (fun p : ℝ × ℝ => D.K p.1 p.2) := by
  classical
  unfold K
  refine Measurable.ite (measurableSet_U.preimage measurable_fst) ?_ ?_
  · refine Measurable.tsum fun n => ?_
    exact Measurable.ite ((measurableSet_blk n).preimage measurable_fst)
      ((continuous_g n).measurable.comp measurable_snd) measurable_const
  · exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
      measurable_const

theorem measurable_K_left (v : ℝ) : Measurable (fun x => D.K x v) :=
  measurable_K.comp (measurable_id.prodMk measurable_const)

/-! ## The intervals fill `[0,1]` up to a null set -/

theorem volume_U_eq : volume D.U = ∑' n, ENNReal.ofReal (D.L n) := by
  unfold U
  rw [measure_iUnion blk_disjoint measurableSet_blk]
  congr 1
  funext n
  unfold blk L
  exact Real.volume_Ioo

theorem summable_L : Summable D.L := by
  have h : ∑' n, ENNReal.ofReal (D.L n) ≠ ⊤ := by
    rw [← volume_U_eq]
    refine ne_top_of_le_ne_top ?_ (measure_mono U_subset)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_ofReal (L_nonneg _)] using this

theorem hasSum_L : HasSum D.L 1 := by
  have := summable_L (D := D).hasSum
  rwa [show ∑' n, D.L n = 1 from D.tsum_L] at this

theorem volume_U : volume D.U = 1 := by
  rw [volume_U_eq, ← ENNReal.ofReal_tsum_of_nonneg L_nonneg summable_L,
    show ∑' n, D.L n = 1 from D.tsum_L, ENNReal.ofReal_one]

theorem U_ae_eq : D.U =ᵐ[volume] Icc (0 : ℝ) 1 := by
  rw [ae_eq_set]
  constructor
  · rw [sdiff_eq_empty.2 U_subset, measure_empty]
  · rw [measure_sdiff U_subset measurableSet_U.nullMeasurableSet (by rw [volume_U]; simp),
      volume_U, Real.volume_Icc]
    simp

/-- An integral over `[0,1]` is the sum of the integrals over the intervals. -/
theorem integral_blocks (f : ℝ → ℝ) (hf : IntegrableOn f (Icc 0 1)) :
    ∫ x in Icc 0 1, f x = ∑' n, ∫ x in D.blk n, f x := by
  rw [← setIntegral_congr_set U_ae_eq]
  exact integral_iUnion measurableSet_blk blk_disjoint (hf.mono_set U_subset)

theorem integrableOn_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {s : Set ℝ}
    (hs : volume s ≠ ⊤) : IntegrableOn f s :=
  Measure.integrableOn_of_bounded (M := 1) hs hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem abs_K_le (x v : ℝ) : |D.K x v| ≤ 1 := by
  rw [abs_of_nonneg (K_nonneg x v)]; exact K_le_one x v

theorem volume_blk_inter_Iic (n : ℕ) (u : ℝ) :
    volume (D.blk n ∩ Iic u) = ENNReal.ofReal (D.w n u) := by
  unfold blk
  rcases le_total u (D.a n) with h | h
  · rw [w_of_le h]
    have : Ioo (D.a n) (D.b n) ∩ Iic u = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false]
      intro ⟨⟨h1, _⟩, h3⟩; linarith
    rw [this, measure_empty, ENNReal.ofReal_zero]
  rcases le_total (D.b n) u with h' | h'
  · rw [w_of_ge h', show Ioo (D.a n) (D.b n) ∩ Iic u = Ioo (D.a n) (D.b n) from
      inter_eq_left.2 fun x hx => mem_Iic.2 (hx.2.le.trans h'), Real.volume_Ioo]; rfl
  · rw [w_of_mem h h']
    have : Ioo (D.a n) (D.b n) ∩ Iic u =ᵐ[volume] Ioc (D.a n) u := by
      rcases h'.eq_or_lt with h'' | h''
      · rw [h'', show Ioo (D.a n) (D.b n) ∩ Iic (D.b n) = Ioo (D.a n) (D.b n) from
          inter_eq_left.2 fun x hx => mem_Iic.2 hx.2.le]
        exact Ioo_ae_eq_Ioc
      · apply Filter.EventuallyEq.of_eq
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2.trans_lt h''⟩, h.2⟩
    rw [measure_congr this, Real.volume_Ioc]

/-- `∫₀ᵘ K(x,v) dx = F(u,v)`. -/
theorem integral_K (u v : ℝ) (hu1 : u ≤ 1) :
    ∫ x in Icc 0 u, D.K x v = ∑' n, D.w n u * D.g n v := by
  have h1 : ∫ x in Icc 0 u, D.K x v = ∫ x in Icc 0 1, (Iic u).indicator (fun x => D.K x v) x := by
    rw [setIntegral_indicator measurableSet_Iic]
    congr 2
    ext x; simp only [mem_Icc, mem_inter_iff, mem_Iic]
    constructor
    · exact fun h => ⟨⟨h.1, h.2.trans hu1⟩, h.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [h1, integral_blocks]
  · congr 1
    funext n
    rw [setIntegral_indicator measurableSet_Iic,
      setIntegral_congr_fun ((measurableSet_blk n).inter measurableSet_Iic)
        (g := fun _ => D.g n v) (fun x hx => K_of_mem hx.1 v),
      setIntegral_const, smul_eq_mul, Measure.real, volume_blk_inter_Iic,
      ENNReal.toReal_ofReal (w_nonneg n u)]
  · refine integrableOn_of_bdd ((measurable_K_left v).indicator measurableSet_Iic) (fun x => ?_)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    by_cases hx : x ∈ Iic u
    · rw [indicator_of_mem hx]; exact abs_K_le x v
    · rw [indicator_of_notMem hx]; simp

/-! ## The distribution function -/

theorem summable_wg (u v : ℝ) : Summable (fun n => D.w n u * D.g n v) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (w_nonneg n u) (g_nonneg n v))
    (fun n => (mul_le_of_le_one_right (w_nonneg n u) (g_le_one n v)).trans (w_le_L n u))
    summable_L

theorem G_eq (u v : ℝ) : D.G u v = ∑' n, D.w n u * D.g n v := by
  unfold G; exact tsum_congr fun n => (w_mul_g n u v).symm

theorem G_comm (u v : ℝ) : D.G u v = D.G v u := by
  unfold G; exact tsum_congr fun n => by ring

theorem K_one {x : ℝ} (hx : x ≤ 1) : D.K x 1 = 1 := by
  by_cases hU : x ∈ D.U
  · obtain ⟨j, hj⟩ := mem_U.1 hU
    rw [K_of_mem hj, g_of_ge (D.b_le_one j) (L_pos_of_mem hj)]
  · rw [K_of_not_mem hU, ite_eq_left hx]

theorem w_mul_g_one (n : ℕ) (u : ℝ) : D.w n u * D.g n 1 = D.w n u := by
  rcases (L_nonneg (D := D) n).eq_or_lt with h | h
  · rw [w_of_L_eq_zero h.symm, zero_mul]
  · rw [g_of_ge (D.b_le_one n) h, mul_one]

theorem hasSum_w {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : HasSum (fun n => D.w n u) u := by
  have h := integral_K (D := D) u 1 hu1
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ))
    (fun x hx => K_one (hx.2.trans hu1)), setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hu0, sub_zero] at h
  simp_rw [w_mul_g_one] at h
  have hs : Summable (fun n => D.w n u) :=
    Summable.of_nonneg_of_le (fun n => w_nonneg n u) (fun n => w_le_L n u) summable_L
  have h2 := hs.hasSum
  rw [← h] at h2
  exact h2

theorem G_zero_left (v : ℝ) : D.G 0 v = 0 := by
  unfold G; simp [w_zero]

theorem G_zero_right (u : ℝ) : D.G u 0 = 0 := by
  unfold G; simp [w_zero]

theorem G_one_left {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : D.G 1 v = v := by
  rw [G_comm, G_eq]; simp_rw [w_mul_g_one]; exact (hasSum_w hv0 hv1).tsum_eq

theorem G_one_right {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : D.G u 1 = u := by
  rw [G_eq]; simp_rw [w_mul_g_one]; exact (hasSum_w hu0 hu1).tsum_eq

theorem G_rect {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    0 ≤ D.G b e - D.G a e - D.G b c + D.G a c := by
  simp only [G_eq]
  have h := (((summable_wg (D := D) b e).hasSum.sub (summable_wg (D := D) a e).hasSum).sub
    (summable_wg (D := D) b c).hasSum).add (summable_wg (D := D) a c).hasSum
  refine h.nonneg fun n => ?_
  have h1 := sub_nonneg.2 (w_mono (D := D) n hab)
  have h2 := sub_nonneg.2 (g_mono (D := D) n hce)
  have : D.w n b * D.g n e - D.w n a * D.g n e - D.w n b * D.g n c + D.w n a * D.g n c =
      (D.w n b - D.w n a) * (D.g n e - D.g n c) := by ring
  rw [this]; exact mul_nonneg h1 h2

variable (D) in
theorem isClassical :
    Copula.IsClassical (fun u : Fin 2 → I => (fun u v : I => D.G u v) (u 0) (u 1)) :=
  Copula.IsClassical.ofBivariate (fun u v : I => D.G u v) (fun _ => G_zero_left _) (fun _ => G_zero_right _)
    (fun v => G_one_left v.2.1 v.2.2) (fun u => G_one_right u.2.1 u.2.2)
    (fun _ _ _ _ hab hce => G_rect hab hce)

variable (D) in
/-- The ordinal sum as a library copula. -/
noncomputable def copula : Copula 2 := Copula.ofClassical _ (isClassical D)

theorem cdf_copula (u v : I) : (copula D).cdf ![u, v] = D.G u v :=
  congrFun (Copula.cdf_ofClassical _ (isClassical D)) ![u, v]

/-! ## The kernel as a function on the square -/

/-- The kernel with values in `[0,1]`. -/
noncomputable def kI (D : Data) (t v : I) : I := projIcc 0 1 zero_le_one (D.K t v)

theorem coe_kI (t v : I) : (kI D t v : ℝ) = D.K t v :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨K_nonneg _ _, K_le_one _ _⟩)

theorem integral_kI (u v : I) :
    ∫ x in (0 : ℝ)..(u : ℝ), (kI D (projIcc 0 1 zero_le_one x) v : ℝ) = D.G u v := by
  rw [intervalIntegral.integral_congr (g := fun x => D.K x v), intervalIntegral.integral_of_le u.2.1,
    ← integral_Icc_eq_integral_Ioc, integral_K _ _ u.2.2, G_eq]
  intro x hx
  rw [uIcc_of_le u.2.1] at hx
  simp only [coe_kI]
  rw [projIcc_of_mem zero_le_one ⟨hx.1, hx.2.trans u.2.2⟩]

theorem measurable_kI : Measurable (fun p : I × I => (kI D p.1 p.2 : ℝ)) := by
  simp only [coe_kI]
  exact measurable_K.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)

end Data

/-! ## The article's hypotheses -/

open Leanify.Prelude in
theorem series_eq_tsum (f : ℝ → ℝ) (hf : Summable fun n : ℕ => f n) :
    series 0 f = ∑' n : ℕ, f n := by
  unfold series
  have : partialSum 0 f = fun N => ∑ n ∈ Finset.range N, f n := by
    funext N; simp [partialSum]
  rw [this]
  exact hf.hasSum.tendsto_sum_nat.limUnder_eq

theorem summable_of_disj (a b : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ b n)
    (h2 : ∀ n, b n ≤ 1) (hd : ∀ n m, n ≠ m → b n ≤ a m ∨ b m ≤ a n) :
    Summable (fun n => b n - a n) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n => Ioo (a n) (b n)) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rcases hd n m hnm with h | h
    · linarith [hx.2, hx'.1]
    · linarith [hx.1, hx'.2]
  have hU : volume (⋃ n, Ioo (a n) (b n)) = ∑' n, ENNReal.ofReal (b n - a n) := by
    rw [measure_iUnion hdisj (fun n => measurableSet_Ioo)]
    exact tsum_congr fun n => Real.volume_Ioo
  have hsub : (⋃ n, Ioo (a n) (b n)) ⊆ Icc 0 1 := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact ⟨(h0 n).trans hn.1.le, hn.2.le.trans (h2 n)⟩
  have h : ∑' n, ENNReal.ofReal (b n - a n) ≠ ⊤ := by
    rw [← hU]
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_ofReal (sub_nonneg.2 (h1 _))] using this

open Leanify.Prelude in
/-- The data of the article's ordinal sum, indexed by `ℕ`. -/
noncomputable def Data.ofFun (a b : ℝ → ℝ)
    (hab : ∀ x, isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hs : series 0 (fun x => b x - a x) = 1)
    (hd : ∀ x, isNat x → ∀ y, isNat y → b x ≤ a y ∨ (¬x = y → b y ≤ a x)) : Data where
  a n := a n
  b n := b n
  a_nonneg n := (hab n ⟨n, rfl⟩).1
  a_le_b n := (hab n ⟨n, rfl⟩).2.1
  b_le_one n := (hab n ⟨n, rfl⟩).2.2
  disj n m hnm := (hd n ⟨n, rfl⟩ m ⟨m, rfl⟩).imp_right fun h => h (by exact_mod_cast hnm)
  tsum_L := by
    have hsum : Summable (fun n : ℕ => b n - a n) :=
      summable_of_disj (fun n : ℕ => a n) (fun n : ℕ => b n)
        (fun n => (hab n ⟨n, rfl⟩).1) (fun n => (hab n ⟨n, rfl⟩).2.1)
        (fun n => (hab n ⟨n, rfl⟩).2.2)
        (fun n m hnm => (hd n ⟨n, rfl⟩ m ⟨m, rfl⟩).imp_right fun h => h (by exact_mod_cast hnm))
    have h := series_eq_tsum (fun x => b x - a x) hsum
    rw [h] at hs
    exact hs

open Leanify.Prelude in
theorem series_F_eq (a b : ℝ → ℝ)
    (hab : ∀ x, isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hs : series 0 (fun x => b x - a x) = 1)
    (hd : ∀ x, isNat x → ∀ y, isNat y → b x ≤ a y ∨ (¬x = y → b y ≤ a x)) (u v : ℝ) :
    (series 0 fun x => if a x < b x then
        min (max (u - a x) 0) (b x - a x) * min (max (v - a x) 0) (b x - a x) / (b x - a x)
      else if a x = b x then 0 else 0) = (Data.ofFun a b hab hs hd).G u v := by
  set D := Data.ofFun a b hab hs hd
  have hterm : ∀ n : ℕ, (if a n < b n then
        min (max (u - a n) 0) (b n - a n) * min (max (v - a n) 0) (b n - a n) / (b n - a n)
      else if a n = b n then (0 : ℝ) else 0) = D.w n u * D.w n v / D.L n := by
    intro n
    split_ifs with h1 h2
    · rfl
    · have hL : D.L n = 0 := by
        show b n - a n = 0
        rw [h2, sub_self]
      rw [hL, div_zero]
    · exact absurd (lt_of_le_of_ne (hab n ⟨n, rfl⟩).2.1 h2) h1
  rw [series_eq_tsum, Data.G]
  · exact tsum_congr hterm
  · simp_rw [hterm, ← Data.w_mul_g]
    exact Data.summable_wg u v

/-! ## Claims 11 and 13 -/

open Data in
theorem copulas_of (D : Data) (F : I → I → ℝ) (hF : ∀ u v : I, F u v = D.G u v) :
    Source.copulas F := by
  let C := copula D
  let e : (Fin 2 → I) ≃ᵐ I × I := MeasurableEquiv.finTwoArrow
  refine ⟨⟨C.toMeasure.map e, inferInstance, fun u v => ?_⟩, fun u => ?_, fun v => ?_⟩
  · have hpre : e ⁻¹' (Iic u ×ˢ Iic v) = Iic ![u, v] := by
      ext x
      simp [e, MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]
    rw [Measure.map_apply e.measurable (measurableSet_Iic.prod measurableSet_Iic), hpre, hF,
      ← cdf_copula]
    rfl
  · rw [hF, ← cdf_copula]; exact Copula.cdf_two_one_right C u
  · rw [hF, ← cdf_copula]; exact Copula.cdf_two_one_left C v

open Data in
theorem stochasticallyIncreasing_of (D : Data) (F : I → I → ℝ)
    (hF : ∀ u v : I, F u v = D.G u v) : Source.stochasticallyIncreasing F := by
  refine ⟨kI D, measurable_kI, fun u v => ?_, fun s t v h => ?_⟩
  · rw [hF, ← integral_kI u v]; rfl
  · rw [coe_kI, coe_kI]; exact K_anti h.1 v

theorem _root_.Papers.Rockel2026XiTau.claim11_holds : Source.claim11 := by
  unfold Source.claim11
  intro F a _ b _ hab _ hs hd hF
  have hG : ∀ u v : I, F u v = (Data.ofFun a b hab hs hd).G u v := fun u v =>
    (hF u v).trans (series_F_eq a b hab hs hd u v)
  exact ⟨copulas_of _ F hG, stochasticallyIncreasing_of _ F hG⟩

theorem _root_.Papers.Rockel2026XiTau.claim13_holds : Source.claim13 := by
  unfold Source.claim13
  intro F a _ b _ hab _ hs hd hF
  have hG : ∀ u v : I, F u v = (Data.ofFun a b hab hs hd).G u v := fun u v =>
    (hF u v).trans (series_F_eq a b hab hs hd u v)
  exact stochasticallyIncreasing_of _ F hG

/-! ## Integrals of the local coordinates -/

namespace Data

variable {D : Data}

theorem integral_I (f : ℝ → ℝ) : ∫ t : I, f t = ∫ x in Icc (0 : ℝ) 1, f x :=
  integral_subtype_comap measurableSet_Icc f

theorem integral_blk_const (n : ℕ) (c : ℝ) : ∫ _ in D.blk n, c = D.L n * c := by
  rw [setIntegral_const, smul_eq_mul]
  unfold blk L
  rw [Real.volume_real_Ioo_of_le (D.a_le_b n)]

/-- `∫ₐᵇ g = L/2`. -/
theorem integral_blk_g (n : ℕ) : ∫ x in D.blk n, D.g n x = D.L n / 2 := by
  unfold blk
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (D.a_le_b n),
    intervalIntegral.integral_congr (g := fun x => (x - D.a n) / D.L n)]
  · rw [intervalIntegral.integral_comp_sub_right (fun x => x / D.L n), intervalIntegral.integral_div,
      sub_self, integral_id]
    rcases (L_nonneg (D := D) n).eq_or_lt with h | h
    · unfold L at h ⊢; rw [← h]; simp
    · unfold L at h ⊢; field_simp; ring
  · intro x hx
    rw [uIcc_of_le (D.a_le_b n)] at hx
    exact g_of_mem hx.1 hx.2

/-- `∫₀¹ g(1-g) = L/6`. -/
theorem integral_g_one_sub (n : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, D.g n x * (1 - D.g n x) = D.L n / 6 := by
  rcases (L_nonneg (D := D) n).eq_or_lt with h | h
  · have hz : ∀ x, D.g n x = 0 := fun x => by unfold g; rw [← h, div_zero]
    simp only [hz, zero_mul, integral_zero]
    rw [← h]; norm_num
  have hc : Continuous fun x => D.g n x * (1 - D.g n x) :=
    (continuous_g n).mul (continuous_const.sub (continuous_g n))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := D.a n) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := D.a n) (b := D.b n)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h0 : ∫ x in (0 : ℝ)..D.a n, D.g n x * (1 - D.g n x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le (D.a_nonneg n)] at hx
    simp only [g_of_le hx.2, zero_mul]
  have h1 : ∫ x in D.b n..1, D.g n x * (1 - D.g n x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le (D.b_le_one n)] at hx
    simp only [g_of_ge hx.1 h, sub_self, mul_zero]
  have hm : ∫ x in D.a n..D.b n, D.g n x * (1 - D.g n x) = D.L n / 6 := by
    rw [intervalIntegral.integral_congr
      (g := fun x => (fun y => 1 / D.L n * y ^ 1 - 1 / D.L n ^ 2 * y ^ 2) (x - D.a n))]
    · rw [intervalIntegral.integral_comp_sub_right
        (fun y => 1 / D.L n * y ^ 1 - 1 / D.L n ^ 2 * y ^ 2) (D.a n), sub_self,
        intervalIntegral.integral_sub (f := fun x => 1 / D.L n * x ^ 1)
          (g := fun x => 1 / D.L n ^ 2 * x ^ 2)
          ((continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
        integral_pow]
      have : D.b n - D.a n = D.L n := rfl
      rw [this]
      field_simp
      ring
    · intro x hx
      rw [uIcc_of_le (D.a_le_b n)] at hx
      simp only [g_of_mem hx.1 hx.2]
      field_simp
  rw [h0, h1, hm, zero_add, add_zero]

/-! ## The conditional distribution function of a copula with this distribution function -/

theorem integrable_K_I (v : ℝ) : Integrable (fun t : I => D.K t v) :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_K_left v).comp measurable_subtype_coe).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_K_le _ _)

theorem conditionalCDF_ae (C : Copula 2) (hC : ∀ u v : I, C.cdf ![u, v] = D.G u v) (v : I) :
    (fun t => C.conditionalCDF t v) =ᵐ[volume] fun t : I => D.K t v := by
  refine C.conditionalCDF_ae_eq_of_integral v (integrable_K_I v) (fun t => K_nonneg _ _)
    fun u => ?_
  rw [Copula.integral_Iic_unit_eq_interval, hC, ← integral_kI u v]
  simp only [coe_kI]

/-! ## Chatterjee's xi -/

theorem integral_K_sq (v : I) :
    ∫ t : I, D.K t v ^ 2 = (v : ℝ) - ∑' n, D.L n * (D.g n v * (1 - D.g n v)) := by
  rw [integral_I (fun x => D.K x v ^ 2), integral_blocks (D := D)]
  · have hblk : ∀ n, ∫ x in D.blk n, D.K x v ^ 2 = D.L n * D.g n v ^ 2 := fun n => by
      rw [setIntegral_congr_fun (measurableSet_blk n) (g := fun _ => D.g n v ^ 2)
        (fun x hx => by simp only [K_of_mem hx]), integral_blk_const]
    simp_rw [hblk]
    have h1 : HasSum (fun n => D.L n * D.g n v) v := by
      simp_rw [L_mul_g]; exact hasSum_w v.2.1 v.2.2
    have hs2 : Summable (fun n => D.L n * (D.g n v * (1 - D.g n v))) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (L_nonneg n)
        (mul_nonneg (g_nonneg n v) (sub_nonneg.2 (g_le_one n v)))) (fun n => ?_) (summable_L (D := D))
      refine mul_le_of_le_one_right (L_nonneg n) ?_
      nlinarith [g_nonneg (D := D) n v, g_le_one (D := D) n v]
    refine ((h1.sub hs2.hasSum).congr_fun fun n => ?_).tsum_eq
    ring
  · refine integrableOn_of_bdd (((measurable_K_left v)).pow_const 2) (fun x => ?_)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_K_le x v)

theorem integral_tsum_L_g (D : Data) :
    ∫ v : I, ∑' n, D.L n * (D.g n v * (1 - D.g n v)) = ∑' n, D.L n * (D.L n / 6) := by
  rw [integral_I (fun x => ∑' n, D.L n * (D.g n x * (1 - D.g n x)))]
  have hc : ∀ n, Continuous fun x => D.L n * (D.g n x * (1 - D.g n x)) := fun n =>
    continuous_const.mul ((continuous_g n).mul (continuous_const.sub (continuous_g n)))
  have hi : ∀ n, ∫ x in Icc (0 : ℝ) 1, D.L n * (D.g n x * (1 - D.g n x)) = D.L n * (D.L n / 6) :=
    fun n => by rw [integral_const_mul, integral_g_one_sub]
  have h := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun n x => D.L n * (D.g n x * (1 - D.g n x)))
    (fun n => (hc n).integrableOn_Icc) ?_
  · simp only [hi] at h
    exact h.tsum_eq.symm
  · have hn : ∀ n, ∫ x in Icc (0 : ℝ) 1, ‖D.L n * (D.g n x * (1 - D.g n x))‖ =
        D.L n * (D.L n / 6) := fun n => by
      rw [← hi n]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (L_nonneg n)
        (mul_nonneg (g_nonneg n x) (sub_nonneg.2 (g_le_one n x))))]
    simp_rw [hn]
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (L_nonneg n) (by linarith [L_nonneg (D := D) n]))
      (fun n => mul_le_of_le_one_right (L_nonneg n) (by linarith [L_le_one (D := D) n])) (summable_L (D := D))

theorem chatterjeeXi_eq (C : Copula 2) (hC : ∀ u v : I, C.cdf ![u, v] = D.G u v) :
    C.chatterjeeXi = 1 - ∑' n, D.L n ^ 2 := by
  have h1 : ∀ v : I, ∫ t : I, C.conditionalCDF t v ^ 2 =
      (v : ℝ) - ∑' n, D.L n * (D.g n v * (1 - D.g n v)) := fun v => by
    rw [← integral_K_sq v]
    exact integral_congr_ae ((conditionalCDF_ae C hC v).mono fun t ht => by simp only [ht])
  unfold Copula.chatterjeeXi
  simp_rw [h1]
  have hm : Measurable fun v : I => ∑' n, D.L n * (D.g n v * (1 - D.g n v)) :=
    Measurable.tsum fun n => (measurable_const.mul ((continuous_g n).measurable.mul
      (measurable_const.sub (continuous_g n).measurable))).comp measurable_subtype_coe
  have hb : Integrable fun v : I => ∑' n, D.L n * (D.g n v * (1 - D.g n v)) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have hnn : ∀ n, 0 ≤ D.L n * (D.g n v * (1 - D.g n v)) := fun n =>
      mul_nonneg (L_nonneg n) (mul_nonneg (g_nonneg n v) (sub_nonneg.2 (g_le_one n v)))
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hnn)]
    calc ∑' n, D.L n * (D.g n v * (1 - D.g n v)) ≤ ∑' n, D.L n :=
          Summable.tsum_le_tsum (fun n => mul_le_of_le_one_right (L_nonneg n) (by
            nlinarith [g_nonneg (D := D) n v, g_le_one (D := D) n v]))
            (Summable.of_nonneg_of_le hnn (fun n => mul_le_of_le_one_right (L_nonneg n) (by
              nlinarith [g_nonneg (D := D) n v, g_le_one (D := D) n v])) (summable_L (D := D))) (summable_L (D := D))
      _ = 1 := D.tsum_L
  rw [integral_sub (Copula.integrable_continuous_unit volume continuous_subtype_val) hb,
    Copula.integral_unit_id, integral_tsum_L_g D]
  have : ∑' n, D.L n * (D.L n / 6) = (∑' n, D.L n ^ 2) / 6 := by
    rw [← tsum_div_const]; exact tsum_congr fun n => by ring
  rw [this]; ring

/-! ## Kendall's tau -/

theorem integral_K_mul_K {j : ℕ} {u : ℝ} (hu : u ∈ D.blk j) :
    ∫ x in Icc (0 : ℝ) 1, D.K u x * D.K x u = D.L j / 2 * D.g j u := by
  rw [integral_blocks (D := D)]
  · rw [tsum_eq_single j]
    · rw [setIntegral_congr_fun (measurableSet_blk j) (g := fun x => D.g j x * D.g j u)
        (fun x hx => by simp only [K_of_mem hu, K_of_mem hx]), integral_mul_const, integral_blk_g]
    · intro n hn
      rw [setIntegral_congr_fun (measurableSet_blk n) (g := fun _ => (0 : ℝ)), integral_zero]
      intro x hx
      simp only [K_of_mem hu, K_of_mem hx]
      rcases D.disj n j hn with h | h
      · rw [g_of_le (show x ≤ D.a j by linarith [hx.2]), zero_mul]
      · rw [g_of_le (show u ≤ D.a n by linarith [hu.2]), mul_zero]
  · refine integrableOn_of_bdd ((measurable_K.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_K_left u)) (fun x => ?_) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    show |D.K u x * D.K x u| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (abs_K_le _ _) (abs_K_le _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem integral_integral_K_mul_K (D : Data) :
    ∫ u : I, ∫ v : I, D.K u v * D.K v u = ∑' n, D.L n ^ 2 / 4 := by
  have hin : ∀ u : I, ∫ v : I, D.K u v * D.K v u = ∫ x in Icc (0 : ℝ) 1, D.K u x * D.K x u :=
    fun u => integral_I (fun x => D.K u x * D.K x u)
  simp_rw [hin]
  rw [integral_I (fun y => ∫ x in Icc (0 : ℝ) 1, D.K y x * D.K x y), integral_blocks (D := D)]
  · refine tsum_congr fun n => ?_
    rw [setIntegral_congr_fun (measurableSet_blk n) (g := fun y => D.L n / 2 * D.g n y)
      (fun y hy => integral_K_mul_K hy), integral_const_mul, integral_blk_g]
    ring
  · let μ := volume.restrict (Icc (0 : ℝ) 1)
    have hf : Integrable (fun p : ℝ × ℝ => D.K p.1 p.2 * D.K p.2 p.1) (μ.prod μ) := by
      refine (integrable_const (1 : ℝ)).mono'
        (measurable_K.mul (measurable_K.comp measurable_swap)).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_K_le _ _) (abs_K_le _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact hf.integral_prod_left

theorem kendallTau_eq (C : Copula 2) (hC : ∀ u v : I, C.cdf ![u, v] = D.G u v) :
    C.kendallTau = 1 - ∑' n, D.L n ^ 2 := by
  have hT : C.transpose = C := Copula.ext_cdf_two fun u v => by
    rw [Copula.cdf_transpose, hC, hC, G_comm]
  rw [Copula.kendallTau_conditional_product, hT]
  have hmeas : MeasurableSet {p : I × I | C.conditionalCDF p.1 p.2 = D.K p.1 p.2} :=
    measurableSet_eq_fun (C.measurable_conditionalCDF.comp measurable_swap)
      (measurable_K.comp (measurable_subtype_coe.prodMap measurable_subtype_coe))
  have h1 : ∀ᵐ u : I, ∀ᵐ v : I, C.conditionalCDF u v = D.K u v :=
    (Measure.ae_ae_comm hmeas).2 (ae_of_all _ fun v => conditionalCDF_ae C hC v)
  have h2 : ∫ u : I, ∫ v : I, C.conditionalCDF u v * C.conditionalCDF v u =
      ∫ u : I, ∫ v : I, D.K u v * D.K v u := by
    refine integral_congr_ae (h1.mono fun u hu => integral_congr_ae ?_)
    filter_upwards [hu, conditionalCDF_ae C hC u] with v hv hv'
    rw [hv, hv']
  rw [h2, integral_integral_K_mul_K D]
  have : ∑' n, D.L n ^ 2 / 4 = (∑' n, D.L n ^ 2) / 4 := tsum_div_const
  rw [this]; ring

end Data

/-! ## Xi and tau of the ordinal sum -/

open Leanify.Prelude in
theorem series_L_sq (a b : ℝ → ℝ)
    (hab : ∀ x, isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hs : series 0 (fun x => b x - a x) = 1)
    (hd : ∀ x, isNat x → ∀ y, isNat y → b x ≤ a y ∨ (¬x = y → b y ≤ a x)) :
    (series 0 fun x => (b x - a x) ^ 2) = ∑' n, (Data.ofFun a b hab hs hd).L n ^ 2 := by
  set D := Data.ofFun a b hab hs hd
  rw [series_eq_tsum (fun x => (b x - a x) ^ 2)]
  · rfl
  · show Summable fun n => D.L n ^ 2
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => by nlinarith [Data.L_nonneg (D := D) n, Data.L_le_one (D := D) n]) (Data.summable_L (D := D))

open Leanify.Prelude in
/-- Chatterjee's xi of the ordinal sum of product copulas: `ξ(C) = 1 - ∑ (bₙ - aₙ)²`. -/
theorem _root_.Papers.Rockel2026XiTau.ordinal_xi (a b : ℝ → ℝ)
    (hab : ∀ x, isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hs : series 0 (fun x => b x - a x) = 1)
    (hd : ∀ x, isNat x → ∀ y, isNat y → b x ≤ a y ∨ (¬x = y → b y ≤ a x))
    (C : Copula 2)
    (hC : ∀ u v : I, C.cdf ![u, v] = series 0 fun x => if a x < b x then
        min (max ((u : ℝ) - a x) 0) (b x - a x) * min (max ((v : ℝ) - a x) 0) (b x - a x) /
          (b x - a x)
      else if a x = b x then 0 else 0) :
    C.chatterjeeXi = 1 - series 0 fun x => (b x - a x) ^ 2 := by
  rw [series_L_sq a b hab hs hd]
  exact Data.chatterjeeXi_eq C fun u v => (hC u v).trans (series_F_eq a b hab hs hd u v)

open Leanify.Prelude in
/-- Kendall's tau of the ordinal sum of product copulas: `τ(C) = 1 - ∑ (bₙ - aₙ)²`. -/
theorem _root_.Papers.Rockel2026XiTau.ordinal_tau (a b : ℝ → ℝ)
    (hab : ∀ x, isNat x → 0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1)
    (hs : series 0 (fun x => b x - a x) = 1)
    (hd : ∀ x, isNat x → ∀ y, isNat y → b x ≤ a y ∨ (¬x = y → b y ≤ a x))
    (C : Copula 2)
    (hC : ∀ u v : I, C.cdf ![u, v] = series 0 fun x => if a x < b x then
        min (max ((u : ℝ) - a x) 0) (b x - a x) * min (max ((v : ℝ) - a x) 0) (b x - a x) /
          (b x - a x)
      else if a x = b x then 0 else 0) :
    C.kendallTau = 1 - series 0 fun x => (b x - a x) ^ 2 := by
  rw [series_L_sq a b hab hs hd]
  exact Data.kendallTau_eq C fun u v => (hC u v).trans (series_F_eq a b hab hs hd u v)

end OrdinalSum

end Papers.Rockel2026XiTau
