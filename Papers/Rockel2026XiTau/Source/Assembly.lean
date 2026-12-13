import Papers.Rockel2026XiTau.Source.Bridge
import Papers.Rockel2026XiTau.XiTau
import Papers.Rockel2026XiTau.XiRho
import Papers.Rockel2026XiTau.Pairwise
import Papers.Rockel2026XiTau.OrdinalSum
import Papers.Rockel2026XiTau.Checkerboards
import Papers.Rockel2026XiTau.Sharpness

/-! # The claims of `article.tex`, from the formalization

Each `claimK_ok : claimK` states claim `K` exactly as Leanify reads it and proves it from the
formalization in the parent folder, through the bridge `toLF C u v = C.cdf ![u, v]` between the
article's copulas (functions on the square) and the library's (`Copula 2`). -/

open ProbabilityTheory Set
open scoped unitInterval

namespace Papers.Rockel2026XiTau.Source.Assembly

open Papers.Rockel2026XiTau.Source Papers.Rockel2026XiTau.Source.Bridge
open Papers.Rockel2026XiTau (IsLTI IsRTD)

theorem cdf_of_toLF {C : Copula 2} {F : I → I → ℝ} (h : toLF C = F) (u v : I) :
    C.cdf ![u, v] = F u v := congrFun (congrFun h u) v

theorem toLF_eq_Pi_iff (C : Copula 2) : toLF C = Pi ↔ C = Copula.independence 2 := by
  rw [Pi_eq]; exact toLF_injective.eq_iff

theorem toLF_eq_M_iff (C : Copula 2) : toLF C = M ↔ C = Copula.comonotonic 2 := by
  rw [M_eq]; exact toLF_injective.eq_iff

theorem toLF_eq_W_iff (C : Copula 2) : toLF C = W ↔ C = Copula.countermonotonic := by
  rw [W_eq]; exact toLF_injective.eq_iff

/-! ## Theorem 1.1 -/

theorem claim0_ok : claim0 := by
  rintro F ⟨hF, hS⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, tau_toLF]
  exact Papers.Rockel2026XiTau.xi_le_tau_of_isSI C ((SI_toLF C).mp hS)

theorem claim1_ok : claim1 := by
  intro x
  obtain ⟨C, hS, hxi, htau⟩ := Papers.Rockel2026XiTau.Sharpness.exists_isSI x x.2.1 x.2.2
  refine ⟨toLF C, ⟨copulas_toLF C, (SI_toLF C).mpr hS⟩, ?_, ?_⟩
  · rw [xi_toLF, tau_toLF, hxi, htau]
  · rw [tau_toLF, htau]

theorem claim2_ok : claim2 := by
  rintro F ⟨hF, hS⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, tau_toLF]
  exact Papers.Rockel2026XiTau.xi_le_neg_tau_of_isSD C ((SD_toLF C).mp hS)

theorem claim3_ok : claim3 := by
  intro x
  obtain ⟨C, hS, hxi, htau⟩ := Papers.Rockel2026XiTau.Sharpness.exists_isSD x x.2.1 x.2.2
  refine ⟨toLF C, ⟨copulas_toLF C, (SD_toLF C).mpr hS⟩, ?_, ?_⟩
  · rw [xi_toLF, tau_toLF, hxi, htau]
  · rw [tau_toLF, htau]

/-! ## Theorem 1.2 -/

theorem claim4_ok : claim4 := by
  rintro F ⟨hF, h1, h2⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, rho_toLF]
  exact Papers.Rockel2026XiTau.xi_le_rho_of_isLTD_isRTI C ((LTD_toLF C).mp h1) ((RTI_toLF C).mp h2)

theorem claim5_ok : claim5 := by
  rintro F ⟨hF, h1, h2⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, rho_toLF, toLF_eq_Pi_iff, toLF_eq_M_iff]
  exact Papers.Rockel2026XiTau.xi_eq_rho_iff_of_isLTD_isRTI C ((LTD_toLF C).mp h1) ((RTI_toLF C).mp h2)

theorem claim6_ok : claim6 := by
  rintro F ⟨hF, h1, h2⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, rho_toLF]
  exact Papers.Rockel2026XiTau.xi_le_neg_rho_of_isLTI_isRTD C ((LTI_toLF C).mp h1) ((RTD_toLF C).mp h2)

theorem claim7_ok : claim7 := by
  rintro F ⟨hF, h1, h2⟩
  obtain ⟨C, rfl⟩ := exists_toLF hF
  rw [xi_toLF, rho_toLF, toLF_eq_Pi_iff, toLF_eq_W_iff]
  exact Papers.Rockel2026XiTau.xi_eq_neg_rho_iff_of_isLTI_isRTD C ((LTI_toLF C).mp h1)
    ((RTD_toLF C).mp h2)

/-! ## Section 3 and Proposition 4.2 -/

theorem claim8_ok : claim8 := Papers.Rockel2026XiTau.claim8_holds
theorem claim9_ok : claim9 := Papers.Rockel2026XiTau.claim9_holds

theorem claim10_ok : claim10 := fun F h => claim0_ok F ⟨h.1, h.2.1⟩

/-! ## Proposition 4.3 -/

theorem claim11_ok : claim11 := Papers.Rockel2026XiTau.claim11_holds
theorem claim13_ok : claim13 := Papers.Rockel2026XiTau.claim13_holds

theorem claim12_ok : claim12 := by
  intro F a ha b hb hab hc hs hd hF
  obtain ⟨C, rfl⟩ := exists_toLF (claim11_holds F a ha b hb hab hc hs hd hF).1
  rw [xi_toLF, tau_toLF, Papers.Rockel2026XiTau.ordinal_xi a b hab hs hd C hF,
    Papers.Rockel2026XiTau.ordinal_tau a b hab hs hd C hF]
  exact ⟨rfl, rfl⟩

theorem claim14_ok : claim14 := by
  intro F a ha b hb hab hc hs hd hF
  exact (claim12_ok F a ha b hb hab hc hs hd hF).1

/-! ## The checkerboard examples -/

theorem claim15_ok : claim15 := Papers.Rockel2026XiTau.claim15_holds
theorem claim16_ok : claim16 := Papers.Rockel2026XiTau.claim16_holds
theorem claim17_ok : claim17 := Papers.Rockel2026XiTau.claim17_holds
theorem claim20_ok : claim20 := Papers.Rockel2026XiTau.claim20_holds
theorem claim21_ok : claim21 := Papers.Rockel2026XiTau.claim21_holds
theorem claim22_ok : claim22 := Papers.Rockel2026XiTau.claim22_holds
theorem claim29_ok : claim29 := Papers.Rockel2026XiTau.claim29_holds
theorem claim30_ok : claim30 := Papers.Rockel2026XiTau.claim30_holds
theorem claim32_ok : claim32 := Papers.Rockel2026XiTau.claim32_holds
theorem claim33_ok : claim33 := Papers.Rockel2026XiTau.claim33_holds
theorem claim34_ok : claim34 := Papers.Rockel2026XiTau.claim34_holds
theorem claim35_ok : claim35 := Papers.Rockel2026XiTau.claim35_holds
theorem claim37_ok : claim37 := Papers.Rockel2026XiTau.claim37_holds
theorem claim39_ok : claim39 := Papers.Rockel2026XiTau.claim39_holds
theorem claim41_ok : claim41 := Papers.Rockel2026XiTau.claim41_holds

theorem claim18_ok : claim18 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.claim15_holds
  unfold claim18; rw [← hC, xi_toLF]; exact Papers.Rockel2026XiTau.CI_xi C (cdf_of_toLF hC)

theorem claim19_ok : claim19 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.claim15_holds
  unfold claim19; rw [← hC, tau_toLF]; exact Papers.Rockel2026XiTau.CI_tau C (cdf_of_toLF hC)

theorem claim23_ok : claim23 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.claim21_holds
  unfold claim23; rw [← hC, transpose_toLF, xi_toLF]
  exact Papers.Rockel2026XiTau.CII_transpose_xi C (cdf_of_toLF hC)

theorem claim24_ok : claim24 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.claim21_holds
  unfold claim24; rw [← hC, tau_toLF]; exact Papers.Rockel2026XiTau.CII_tau C (cdf_of_toLF hC)

theorem claim31_ok : claim31 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.copulas_CIII
  unfold claim31; rw [← hC, xi_toLF]; exact Papers.Rockel2026XiTau.CIII_xi C (cdf_of_toLF hC)

theorem claim36_ok : claim36 := by
  obtain ⟨C, hC⟩ := exists_toLF Papers.Rockel2026XiTau.copulas_CIV
  unfold claim36; rw [← hC, xi_toLF]; exact Papers.Rockel2026XiTau.CIV_xi C (cdf_of_toLF hC)

theorem claim38_ok : claim38 := by
  have h36 := claim36_ok
  have h37 := claim37_ok
  unfold claim36 at h36; unfold claim37 at h37; unfold claim38
  rw [h36, h37]; norm_num

theorem CII25_eq_CII : CII25 = CII := rfl

theorem claim40_ok : claim40 := by
  have h := claim23_ok
  unfold claim23 at h; unfold claim40; rw [CII25_eq_CII]; exact h

theorem claim42_ok : claim42 := by
  have h40 := claim40_ok
  have h41 := claim41_ok
  unfold claim40 at h40; unfold claim41 at h41; unfold claim42
  rw [h40, h41]; norm_num

/-! ## Section 5 -/

theorem claim25_ok : claim25 := Papers.Rockel2026XiTau.claim25_holds
theorem claim26_ok : claim26 := Papers.Rockel2026XiTau.claim26_holds
theorem claim27_ok : claim27 := Papers.Rockel2026XiTau.claim27_holds

theorem claim28_ok : claim28 := claim4_ok

end Papers.Rockel2026XiTau.Source.Assembly
