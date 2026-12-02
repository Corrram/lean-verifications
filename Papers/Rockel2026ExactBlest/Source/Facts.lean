import Papers.Rockel2026ExactBlest.Source.Bridge3
import Lean
import Copula.Rank.Spearman

/-! # Facts for the definedness conditions of the article

That the copulas the article names are copulas, as rules of `leanify_facts`, which
`definedness` uses for its leaves. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology
open Leanify.UnitSquare

namespace Papers.Rockel2026ExactBlest.Source.Bridge

theorem copulas_B29 {x : ℝ} (h : 0 < x ∧ x < 1 / 2 ∨ x = 1 / 2) : copulas (B29 x) := by
  have hx : 0 < x ∧ x ≤ 1 / 2 := by rcases h with h | h <;> constructor <;> linarith
  rw [B29_eq ⟨x, hx.1.le, by linarith⟩ hx.1 hx.2]
  exact copulas_toLF _

theorem copulas_B {x : ℝ} (h : 0 < x ∧ x < 1 / 2) : copulas (B x) := by
  rw [B_eq ⟨x, h.1.le, by linarith⟩ h.1 h.2]
  exact copulas_toLF _

/-- A disjunction of a strict case and its endpoint, from the weak inequality. -/
macro "bridge_half" : tactic => `(tactic|
  (apply Classical.byContradiction; intro hn;
   simp only [not_or, not_and_or, not_lt, not_le] at hn;
   obtain ⟨h1, h2⟩ := hn; apply h2; rcases h1 with h1 | h1 <;> linarith))

/-- `bridge_copulas` proves that a copula the article names is one. It looks at the head
of the goal only (unification up to definitions would find a transpose in everything). -/
syntax "bridge_copulas" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| bridge_copulas) => do
    let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
    unless t.isAppOfArity ``Papers.Rockel2026ExactBlest.Source.copulas 1 do throwError "bridge_copulas: not about a copula"
    let rec1 (lem : Name) : TacticM Unit := do
      evalTactic (← `(tactic| refine $(mkIdent lem) ?_))
      evalTactic (← `(tactic| bridge_copulas))
    match (t.getArg! 0).consumeMData.getAppFn.constName? with
    | some ``Papers.Rockel2026ExactBlest.Source.M => evalTactic (← `(tactic| exact copulas_M))
    | some ``Papers.Rockel2026ExactBlest.Source.W => evalTactic (← `(tactic| exact copulas_W))
    | some ``Papers.Rockel2026ExactBlest.Source.Pi => evalTactic (← `(tactic| exact copulas_Pi))
    | some ``Papers.Rockel2026ExactBlest.Source.D => evalTactic (← `(tactic| exact copulas_D _))
    | some ``Papers.Rockel2026ExactBlest.Source.A => evalTactic (← `(tactic| exact copulas_A _))
    | some ``Papers.Rockel2026ExactBlest.Source.Bridge.toLF => evalTactic (← `(tactic| exact copulas_toLF _))
    | some ``Papers.Rockel2026ExactBlest.Source.B29 => evalTactic (← `(tactic| (refine copulas_B29 ?_; first | assumption | (left; constructor <;> linarith; done) | (right; linarith; done) | (norm_num; done) | bridge_half)))
    | some ``Papers.Rockel2026ExactBlest.Source.B => evalTactic (← `(tactic| (refine copulas_B ?_; first | assumption | (constructor <;> linarith))))
    | some ``Papers.Rockel2026ExactBlest.Source.transpose => rec1 ``Papers.Rockel2026ExactBlest.Source.Bridge.copulas_transpose
    | some ``Papers.Rockel2026ExactBlest.Source.survival => rec1 ``Papers.Rockel2026ExactBlest.Source.Bridge.copulas_survival
    | some ``Papers.Rockel2026ExactBlest.Source.reflections => rec1 ``Papers.Rockel2026ExactBlest.Source.Bridge.copulas_reflections
    | some ``Papers.Rockel2026ExactBlest.Source.Star2 => rec1 ``Papers.Rockel2026ExactBlest.Source.Bridge.copulas_Star2
    | _ => evalTactic (← `(tactic| assumption))

/-! ## Ranges -/

theorem rho_lower {F : I → I → ℝ} (h : copulas F) : -1 ≤ rho F := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [rho_toLF]; exact (Copula.spearmanRho_mem_Icc C).1

theorem rho_upper {F : I → I → ℝ} (h : copulas F) : rho F ≤ 1 := by
  obtain ⟨C, rfl⟩ := exists_toLF h
  rw [rho_toLF]; exact (Copula.spearmanRho_mem_Icc C).2

theorem e_range {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : -1 ≤ e x ∧ e x ≤ 1 := by
  have hr := Papers.Rockel2026ExactBlest.paperEtaB_range ⟨x, h0.le, by linarith⟩ h1
  exact ⟨hr.1, by have := hr.2; change Papers.Rockel2026ExactBlest.paperEtaB x ≤ -3 / 4 at this; rw [e_eq]; linarith⟩

theorem n_range {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : -1 ≤ n x ∧ n x ≤ 1 := by
  have hmem := Papers.Rockel2026ExactBlest.paperNB_bijOn.2.mapsTo (show x ∈ Ioo (0 : ℝ) (1 / 2) from ⟨h0, h1⟩)
  exact ⟨hmem.1.le, by have := hmem.2; change Papers.Rockel2026ExactBlest.paperNB x < -7 / 8 at this; show Papers.Rockel2026ExactBlest.paperNB x ≤ 1; linarith⟩

theorem pow4_range {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : -1 ≤ 2 * x ^ 4 - 1 ∧ 2 * x ^ 4 - 1 ≤ 1 := by
  have h4 : x ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have h4' : 0 ≤ x ^ 4 := pow_nonneg h0 4
  constructor <;> linarith

/-- The inverse of `Λ` is well defined on `[-1,1]`. -/
theorem LambdaInv_unique {y : ℝ} (hy : -1 ≤ y ∧ y ≤ 1) :
    ∃ x : ℝ, ((-1 ≤ x ∧ x ≤ 1) ∧ Lambda x = y) ∧ ∀ x₁ : ℝ, (-1 ≤ x₁ ∧ x₁ ≤ 1) ∧ Lambda x₁ = y → x₁ = x := by
  have hm := Papers.Rockel2026ExactBlest.LambdaInv_mem y hy
  refine ⟨Papers.Rockel2026ExactBlest.LambdaInv y, ⟨hm, by rw [Lambda_eq hm]; exact Papers.Rockel2026ExactBlest.Lambda_LambdaInv y hy⟩, fun x₁ h => ?_⟩
  have h2 := h.2
  rw [Lambda_eq h.1] at h2
  exact Papers.Rockel2026ExactBlest.Lambda_strictMonoOn.injOn h.1 hm (h2.trans (Papers.Rockel2026ExactBlest.Lambda_LambdaInv y hy).symm)

end Papers.Rockel2026ExactBlest.Source.Bridge

macro_rules
  | `(tactic| leanify_facts) => `(tactic| bridge_copulas)

macro_rules
  | `(tactic| leanify_facts) => `(tactic| first
      | (with_reducible refine Papers.Rockel2026ExactBlest.Source.Bridge.rho_lower ?_; bridge_copulas)
      | (with_reducible refine Papers.Rockel2026ExactBlest.Source.Bridge.rho_upper ?_; bridge_copulas)
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.e_range (by linarith) (by linarith)).1
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.e_range (by linarith) (by linarith)).2
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.e_range (by linarith) (by linarith)
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.n_range (by linarith) (by linarith)).1
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.n_range (by linarith) (by linarith)).2
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.n_range (by linarith) (by linarith)
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.pow4_range (by linarith) (by linarith)).1
      | exact (Papers.Rockel2026ExactBlest.Source.Bridge.pow4_range (by linarith) (by linarith)).2
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.LambdaInv_unique (by constructor <;> linarith)
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.measurableSet_K (by assumption) (by assumption) (by assumption)
      | exact Papers.Rockel2026ExactBlest.Source.Bridge.meaningful43
      | (refine Leanify.UnitSquare.couplingIntegrable_of_continuous ?_ ?_
         · exact (by assumption : Papers.Rockel2026ExactBlest.Source.Gamma _).1
         · assumption))
