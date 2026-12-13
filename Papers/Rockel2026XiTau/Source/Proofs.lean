import Papers.Rockel2026XiTau.Source.Assembly
import Papers.Rockel2026XiTau.Source.Satisfiable

/-! # Proofs of the definitions and claims of `article.tex`

* `definedI : wellDefinedI`: definition `I` makes sense (no division by zero, every
  argument in its domain). `definedness [h₁, …]` proves most of these; give it the
  facts it cannot find.
* `proofK : obligationK`: claim `K` holds. `intro_premises` introduces
  `cJ : claimJ` for each premise `J` (in a proof, the earlier steps and the cited
  results). A claim the text derives (a proof step, or a result with a compiled
  proof) may use only its premises, Mathlib and the article: `#leanify_certify`
  audits this.
* `companionK : obligationK` instead of `proofK` justifies a claim the text derives by a
  proof that is not the derivation of the text (from a formalization of the result, say):
  the claim is reported as justified by a companion proof, and it is not audited.
* `refuteK : meaningfulK ∧ ¬ claimK` instead records that claim `K` is false as
  stated; readers and the PDF margin then mark it.
* `satisfiedK : satisfiableK`: the hypotheses of claim `K` can hold together (give
  values for its variables: `leanify_values 1 2`). A claim whose hypotheses cannot all
  hold is true for an empty reason, and a step of a proof under them was not checked;
  the report says for which claims this is shown. It is asked once for each set of
  hypotheses, and not of the steps of a proof by contradiction.

`leanify_step` is the standard tactic for a whole obligation. The certificate reports
which claims that the text derives it closes.

A proof that still uses `sorry` leaves its claim unverified, and `lake build`
certifies the others. -/

namespace Papers.Rockel2026XiTau.Source.Proofs
open Papers.Rockel2026XiTau.Source

/-- Definition 0: `copulas` (`\mathcal{C}`) is well defined. -/
theorem defined0 : wellDefined0 := Bridge.wellDefined0_holds

/-- Definition 1: `lambda` (`\lambda`) is well defined. -/
theorem defined1 : wellDefined1 := Bridge.wellDefined1_holds

/-- Definition 2: `Pi` (`\Pi`) is well defined. -/
theorem defined2 : wellDefined2 := Bridge.wellDefined2_holds

/-- Definition 3: `M` is well defined. -/
theorem defined3 : wellDefined3 := Bridge.wellDefined3_holds

/-- Definition 4: `W` is well defined. -/
theorem defined4 : wellDefined4 := Bridge.wellDefined4_holds

/-- Definition 5: `n1` (`\@n1`) is well defined. -/
theorem defined5 : wellDefined5 := Bridge.wellDefined5_holds

/-- Definition 6: `stochasticallyIncreasing` (`\operatorname{SI}`) is well defined. -/
theorem defined6 : wellDefined6 := Bridge.wellDefined6_holds

/-- Definition 7: `stochasticallyDecreasing` (`\operatorname{SD}`) is well defined. -/
theorem defined7 : wellDefined7 := Bridge.wellDefined7_holds

/-- Definition 8: `leftTailDecreasing` (`\operatorname{LTD}`) is well defined. -/
theorem defined8 : wellDefined8 := Bridge.wellDefined8_holds

/-- Definition 9: `rightTailIncreasing` (`\operatorname{RTI}`) is well defined. -/
theorem defined9 : wellDefined9 := Bridge.wellDefined9_holds

/-- Definition 10: `leftTailIncreasing` (`\operatorname{LTI}`) is well defined. -/
theorem defined10 : wellDefined10 := Bridge.wellDefined10_holds

/-- Definition 11: `rightTailDecreasing` (`\operatorname{RTD}`) is well defined. -/
theorem defined11 : wellDefined11 := Bridge.wellDefined11_holds

/-- Definition 12: `rho` (`\rho`) is well defined. -/
theorem defined12 : wellDefined12 := Bridge.wellDefined12_holds

/-- Definition 13: `tau` (`\tau`) is well defined. -/
theorem defined13 : wellDefined13 := Bridge.wellDefined13_holds

/-- Definition 14: `xi` (`\xi`) is well defined. -/
theorem defined14 : wellDefined14 := Bridge.wellDefined14_holds

/-- Definition 15: `transpose` (`^\top`) is well defined. -/
theorem defined15 : wellDefined15 := Bridge.wellDefined15_holds

/-- Definition 16: `kernelRegular` (`\text{kernel-regular}`) is well defined. -/
theorem defined16 : wellDefined16 := Bridge.wellDefined16_holds

/-- Definition 17: `ell` (`\ell_{\cdot}`) is well defined. -/
theorem defined17 : wellDefined17 := Bridge.wellDefined17_holds

/-- Definition 18: `CI` (`C_I`) is well defined. -/
theorem defined18 : wellDefined18 := Bridge.wellDefined18_holds

/-- Definition 19: `CII` (`C_II`) is well defined. -/
theorem defined19 : wellDefined19 := Bridge.wellDefined19_holds

/-- Definition 20: `Q` is well defined. -/
theorem defined20 : wellDefined20 := Bridge.wellDefined20_holds

/-- Definition 21: `B` is well defined. -/
theorem defined21 : wellDefined21 := Bridge.wellDefined21_holds

/-- Definition 22: `P` is well defined. -/
theorem defined22 : wellDefined22 := Bridge.wellDefined22_holds

/-- Definition 23: `CIII` (`C_III`) is well defined. -/
theorem defined23 : wellDefined23 := Bridge.wellDefined23_holds

/-- Definition 24: `CIV` (`C_IV`) is well defined. -/
theorem defined24 : wellDefined24 := Bridge.wellDefined24_holds

/-- Definition 25: `CII25` (`C_II`) is well defined. -/
theorem defined25 : wellDefined25 := Bridge.wellDefined25_holds

/-- Claim 0, statement (theorem at line 97; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SI}(x)\Rightarrow \xi(x)\le \tau(x)` -/
theorem proof0 : obligation0 := by
  intro_premises
  exact ⟨Bridge.meaningful0_holds, Assembly.claim0_ok⟩

/-- The hypotheses of claim 0 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SI}(x)` -/
theorem satisfied0 : satisfiable0 := Satisfiable.satisfied0_holds

/-- Claim 1, statement (theorem at line 101; no premises):
`\forall x\in [0,1],\ \exists y\in [0,1]\to [0,1]\to \mathbb{R},\ (\mathcal{C}(y)\land \operatorname{SI}(y))\land \xi(y)=\tau(y)\land \tau(y)=x` -/
theorem proof1 : obligation1 := by
  intro_premises
  exact ⟨Bridge.meaningful1_holds, Assembly.claim1_ok⟩

/-- Claim 2, statement (theorem at line 102; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SD}(x)\Rightarrow \xi(x)\le -\tau(x)` -/
theorem proof2 : obligation2 := by
  intro_premises
  exact ⟨Bridge.meaningful2_holds, Assembly.claim2_ok⟩

/-- The hypotheses of claim 2 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SD}(x)` -/
theorem satisfied2 : satisfiable2 := Satisfiable.satisfied2_holds

/-- Claim 3, statement (theorem at line 103; no premises):
`\forall x\in [0,1],\ \exists y\in [0,1]\to [0,1]\to \mathbb{R},\ (\mathcal{C}(y)\land \operatorname{SD}(y))\land \xi(y)=-\tau(y)\land -\tau(y)=x` -/
theorem proof3 : obligation3 := by
  intro_premises
  exact ⟨Bridge.meaningful3_holds, Assembly.claim3_ok⟩

/-- Claim 4, statement (theorem at line 127; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTD}(x)\land \operatorname{RTI}(x)\Rightarrow \xi(x)\le \rho(x)` -/
theorem proof4 : obligation4 := by
  intro_premises
  exact ⟨Bridge.meaningful4_holds, Assembly.claim4_ok⟩

/-- The hypotheses of claim 4 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTD}(x)\land \operatorname{RTI}(x)` -/
theorem satisfied4 : satisfiable4 := Satisfiable.satisfied4_holds

/-- Claim 5, statement (theorem at line 127; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTD}(x)\land \operatorname{RTI}(x)\Rightarrow (\xi(x)=\rho(x)\Leftrightarrow x=\Pi\lor x=M)` -/
theorem proof5 : obligation5 := by
  intro_premises
  exact ⟨Bridge.meaningful5_holds, Assembly.claim5_ok⟩

/-- Claim 6, statement (theorem at line 132; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTI}(x)\land \operatorname{RTD}(x)\Rightarrow \xi(x)\le -\rho(x)` -/
theorem proof6 : obligation6 := by
  intro_premises
  exact ⟨Bridge.meaningful6_holds, Assembly.claim6_ok⟩

/-- The hypotheses of claim 6 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTI}(x)\land \operatorname{RTD}(x)` -/
theorem satisfied6 : satisfiable6 := Satisfiable.satisfied6_holds

/-- Claim 7, statement (theorem at line 132; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTI}(x)\land \operatorname{RTD}(x)\Rightarrow (\xi(x)=-\rho(x)\Leftrightarrow x=\Pi\lor x=W)` -/
theorem proof7 : obligation7 := by
  intro_premises
  exact ⟨Bridge.meaningful7_holds, Assembly.claim7_ok⟩

/-- Claim 8, statement (theorem at line 416; no premises):
`\forall x\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ (\operatorname{Continuous}(y)\land x(0)=y(0)\land y(0)=0)\land x(1)=y(1)\land y(1)=1\Rightarrow (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{DistFn}_{[0,1]^2}(z)\land (\forall a\in \mathbb{R},\ 0\le a\land a\le 1\Rightarrow (\forall b\in \mathbb{R},\ 0\le b\land b\le 1\Rightarrow z(\langle a\rangle_{[0,1]},\langle b\rangle_{[0,1]})=x(\langle a\rangle_{[0,1]})\,y(\langle b\rangle_{[0,1]})))\Rightarrow (\forall t\in [0,1],\ \forall a\in [0,1],\ t\le a\Rightarrow x(t)\le x(a))\land (\forall t\in [0,1],\ \forall a\in [0,1],\ t\le a\Rightarrow y(t)\le y(a))\Rightarrow (\forall t\in [0,1],\ \forall a\in [0,1],\ t<a\Rightarrow x(t)<x(a))\Rightarrow (\forall s\in \mathbb{R},\ 0\le s\land s\le 1\Rightarrow y(\langle s\rangle_{[0,1]})\le x(\langle s\rangle_{[0,1]}))\Rightarrow P_{z}\bigl((s\in \mathbb{R}\to [0,1]\mapsto (t\in \mathbb{R}\to [0,1]\mapsto t(1)<s(1)))\bigr)\le \frac{3}{2}\,(\mathbb{E}_{z}\bigl[(s\in \mathbb{R}\to [0,1]\mapsto (t\in \mathbb{R}\to [0,1]\mapsto x(t(1))\,(1-x(t(1)))))\bigr]+\mathbb{E}_{z}\bigl[(s\in \mathbb{R}\to [0,1]\mapsto (t\in \mathbb{R}\to [0,1]\mapsto y(s(1))\,(1-y(s(1)))))\bigr])))` -/
theorem proof8 : obligation8 := by
  intro_premises
  exact ⟨Bridge.meaningful8_holds, Assembly.claim8_ok⟩

/-- The hypotheses of claim 8 can hold together:
`\exists x\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\land (\exists y\in [0,1]\to \mathbb{R},\ ((\operatorname{Continuous}(y)\land x(0)=y(0)\land y(0)=0)\land x(1)=y(1)\land y(1)=1)\land (\exists z\in [0,1]\to [0,1]\to \mathbb{R},\ (\operatorname{DistFn}_{[0,1]^2}(z)\land (\forall a\in \mathbb{R},\ 0\le a\land a\le 1\Rightarrow (\forall b\in \mathbb{R},\ 0\le b\land b\le 1\Rightarrow z(\langle a\rangle_{[0,1]},\langle b\rangle_{[0,1]})=x(\langle a\rangle_{[0,1]})\,y(\langle b\rangle_{[0,1]}))))\land ((\forall t\in [0,1],\ \forall a\in [0,1],\ t\le a\Rightarrow x(t)\le x(a))\land (\forall t\in [0,1],\ \forall a\in [0,1],\ t\le a\Rightarrow y(t)\le y(a)))\land (\forall t\in [0,1],\ \forall a\in [0,1],\ t<a\Rightarrow x(t)<x(a))\land (\forall s\in \mathbb{R},\ 0\le s\land s\le 1\Rightarrow y(\langle s\rangle_{[0,1]})\le x(\langle s\rangle_{[0,1]}))))` -/
theorem satisfied8 : satisfiable8 := Satisfiable.satisfied8_holds

/-- Claim 9, statement (lemma at line 470; no premises):
`\forall x\in [0,1]\to \mathbb{R},\ (\forall s\in [0,1],\ \forall t\in [0,1],\ s\le t\Rightarrow x(s)\le x(t))\land (\forall s\in \mathbb{R},\ 0\le s\land s\le 1\Rightarrow 0\le x(\langle s\rangle_{[0,1]})\land x(\langle s\rangle_{[0,1]})\le s)\Rightarrow \int_0^1 {(y-x(y))}^{2}\,dy\le \frac{2}{3}\,\int_0^1 (y-x(y))\,dy` -/
theorem proof9 : obligation9 := by
  intro_premises
  exact ⟨Bridge.meaningful9_holds, Assembly.claim9_ok⟩

/-- The hypotheses of claim 9 can hold together:
`\exists x\in [0,1]\to \mathbb{R},\ (\forall s\in [0,1],\ \forall t\in [0,1],\ s\le t\Rightarrow x(s)\le x(t))\land (\forall s\in \mathbb{R},\ 0\le s\land s\le 1\Rightarrow 0\le x(\langle s\rangle_{[0,1]})\land x(\langle s\rangle_{[0,1]})\le s)` -/
theorem satisfied9 : satisfiable9 := Satisfiable.satisfied9_holds

/-- Claim 10, statement (proposition at line 743; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SI}(x)\land \text{kernel-regular}(x)\Rightarrow \xi(x)\le \tau(x)` -/
theorem proof10 : obligation10 := by
  intro_premises
  exact ⟨Bridge.meaningful10_holds, Assembly.claim10_ok⟩

/-- The hypotheses of claim 10 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{SI}(x)\land \text{kernel-regular}(x)` -/
theorem satisfied10 : satisfiable10 := Satisfiable.satisfied10_holds

/-- Claim 11, statement (proposition at line 852; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \forall y\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg s\in \mathbb{N}\Rightarrow y(s)=0)\Rightarrow (\forall z\in \mathbb{R}\to \mathbb{R},\ (\forall t\in \mathbb{R},\ \neg t\in \mathbb{N}\Rightarrow z(t)=0)\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 0\le y(s)\land y(s)\le z(s)\land z(s)\le 1)\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))\text{ converges}\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))=1\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow (\forall t\in \mathbb{R},\ t\in \mathbb{N}\Rightarrow z(s)\le y(t)\lor (\neg (s=t)\Rightarrow z(t)\le y(s))))\Rightarrow (\forall s\in [0,1],\ \forall t\in [0,1],\ x(s,t)=\sum_{a=0}^{\infty}\begin{cases}\frac{\min\{\max\{s-y(a),0\},z(a)-y(a)\}\,\min\{\max\{t-y(a),0\},z(a)-y(a)\}}{z(a)-y(a)}&y(a)<z(a)\\0&y(a)=z(a)\\\end{cases})\Rightarrow \mathcal{C}(x)\land \operatorname{SI}(x))` -/
theorem proof11 : obligation11 := by
  intro_premises
  exact ⟨Bridge.meaningful11_holds, Assembly.claim11_ok⟩

/-- The hypotheses of claim 11 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \exists y\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg s\in \mathbb{N}\Rightarrow y(s)=0)\land (\exists z\in \mathbb{R}\to \mathbb{R},\ (\forall t\in \mathbb{R},\ \neg t\in \mathbb{N}\Rightarrow z(t)=0)\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 0\le y(s)\land y(s)\le z(s)\land z(s)\le 1)\land \sum_{s=0}^{\infty}(z(s)-y(s))\text{ converges}\land \sum_{s=0}^{\infty}(z(s)-y(s))=1\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow (\forall t\in \mathbb{R},\ t\in \mathbb{N}\Rightarrow z(s)\le y(t)\lor (\neg (s=t)\Rightarrow z(t)\le y(s))))\land (\forall s\in [0,1],\ \forall t\in [0,1],\ x(s,t)=\sum_{a=0}^{\infty}\begin{cases}\frac{\min\{\max\{s-y(a),0\},z(a)-y(a)\}\,\min\{\max\{t-y(a),0\},z(a)-y(a)\}}{z(a)-y(a)}&y(a)<z(a)\\0&y(a)=z(a)\\\end{cases}))` -/
theorem satisfied11 : satisfiable11 := Satisfiable.satisfied11_holds

/-- Claim 12, statement (proposition at line 853; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \forall y\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg s\in \mathbb{N}\Rightarrow y(s)=0)\Rightarrow (\forall z\in \mathbb{R}\to \mathbb{R},\ (\forall t\in \mathbb{R},\ \neg t\in \mathbb{N}\Rightarrow z(t)=0)\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 0\le y(s)\land y(s)\le z(s)\land z(s)\le 1)\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))\text{ converges}\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))=1\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow (\forall t\in \mathbb{R},\ t\in \mathbb{N}\Rightarrow z(s)\le y(t)\lor (\neg (s=t)\Rightarrow z(t)\le y(s))))\Rightarrow (\forall s\in [0,1],\ \forall t\in [0,1],\ x(s,t)=\sum_{a=0}^{\infty}\begin{cases}\frac{\min\{\max\{s-y(a),0\},z(a)-y(a)\}\,\min\{\max\{t-y(a),0\},z(a)-y(a)\}}{z(a)-y(a)}&y(a)<z(a)\\0&y(a)=z(a)\\\end{cases})\Rightarrow \xi(x)=\tau(x)\land \tau(x)=1-\sum_{s=0}^{\infty}{(z(s)-y(s))}^{2})` -/
theorem proof12 : obligation12 := by
  intro_premises
  exact ⟨Bridge.meaningful12_of Assembly.claim11_ok, Assembly.claim12_ok⟩

/-- Claim 13, proof step (proof at line 870; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \forall y\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg s\in \mathbb{N}\Rightarrow y(s)=0)\Rightarrow (\forall z\in \mathbb{R}\to \mathbb{R},\ (\forall t\in \mathbb{R},\ \neg t\in \mathbb{N}\Rightarrow z(t)=0)\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 0\le y(s)\land y(s)\le z(s)\land z(s)\le 1)\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))\text{ converges}\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))=1\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow (\forall t\in \mathbb{R},\ t\in \mathbb{N}\Rightarrow z(s)\le y(t)\lor (\neg (s=t)\Rightarrow z(t)\le y(s))))\Rightarrow (\forall s\in [0,1],\ \forall t\in [0,1],\ x(s,t)=\sum_{a=0}^{\infty}\begin{cases}\frac{\min\{\max\{s-y(a),0\},z(a)-y(a)\}\,\min\{\max\{t-y(a),0\},z(a)-y(a)\}}{z(a)-y(a)}&y(a)<z(a)\\0&y(a)=z(a)\\\end{cases})\Rightarrow \operatorname{SI}(x))` -/
theorem companion13 : obligation13 := by
  intro_premises
  exact ⟨Bridge.meaningful13_of Assembly.claim11_ok, Assembly.claim13_ok⟩

/-- Claim 14, proof step (proof at line 931; premises: claim 13):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \forall y\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg s\in \mathbb{N}\Rightarrow y(s)=0)\Rightarrow (\forall z\in \mathbb{R}\to \mathbb{R},\ (\forall t\in \mathbb{R},\ \neg t\in \mathbb{N}\Rightarrow z(t)=0)\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 0\le y(s)\land y(s)\le z(s)\land z(s)\le 1)\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))\text{ converges}\Rightarrow \sum_{s=0}^{\infty}(z(s)-y(s))=1\Rightarrow (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow (\forall t\in \mathbb{R},\ t\in \mathbb{N}\Rightarrow z(s)\le y(t)\lor (\neg (s=t)\Rightarrow z(t)\le y(s))))\Rightarrow (\forall s\in [0,1],\ \forall t\in [0,1],\ x(s,t)=\sum_{a=0}^{\infty}\begin{cases}\frac{\min\{\max\{s-y(a),0\},z(a)-y(a)\}\,\min\{\max\{t-y(a),0\},z(a)-y(a)\}}{z(a)-y(a)}&y(a)<z(a)\\0&y(a)=z(a)\\\end{cases})\Rightarrow \xi(x)=\tau(x))` -/
theorem companion14 : obligation14 := by
  intro_premises
  exact ⟨Bridge.meaningful14_of Assembly.claim11_ok, Assembly.claim14_ok⟩

/-- Claim 15, statement (example at line 1160; no premises):
`\mathcal{C}(C_I)` -/
theorem proof15 : obligation15 := by
  intro_premises
  exact ⟨Bridge.meaningful15_holds, Assembly.claim15_ok⟩

/-- Claim 16, statement (example at line 1203; no premises):
`\operatorname{LTD}(C_I)\land \operatorname{RTI}(C_I)` -/
theorem proof16 : obligation16 := by
  intro_premises
  exact ⟨Bridge.meaningful16_of Papers.Rockel2026XiTau.claim15_holds, Assembly.claim16_ok⟩

/-- Claim 17, statement (example at line 1205; no premises):
`\neg \operatorname{SI}(C_I)` -/
theorem proof17 : obligation17 := by
  intro_premises
  exact ⟨Bridge.meaningful17_of Papers.Rockel2026XiTau.claim15_holds, Assembly.claim17_ok⟩

/-- Claim 18, statement (example at line 1223; no premises):
`\xi(C_I)=\frac{23}{36}` -/
theorem proof18 : obligation18 := by
  intro_premises
  exact ⟨Bridge.meaningful18_of Papers.Rockel2026XiTau.claim15_holds, Assembly.claim18_ok⟩

/-- Claim 19, statement (example at line 1224; no premises):
`\tau(C_I)=\frac{7}{12}` -/
theorem proof19 : obligation19 := by
  intro_premises
  exact ⟨Bridge.meaningful19_of Papers.Rockel2026XiTau.claim15_holds, Assembly.claim19_ok⟩

/-- Claim 20, statement (example at line 1225; no premises):
`\rho(C_I)=\frac{13}{16}` -/
theorem proof20 : obligation20 := by
  intro_premises
  exact ⟨Bridge.meaningful20_of Papers.Rockel2026XiTau.claim15_holds, Assembly.claim20_ok⟩

/-- Claim 21, statement (example at line 1265; no premises):
`\mathcal{C}(C_II)` -/
theorem proof21 : obligation21 := by
  intro_premises
  exact ⟨Bridge.meaningful21_holds, Assembly.claim21_ok⟩

/-- Claim 22, statement (example at line 1285; no premises):
`\operatorname{SI}(C_II)` -/
theorem proof22 : obligation22 := by
  intro_premises
  exact ⟨Bridge.meaningful22_of Papers.Rockel2026XiTau.claim21_holds, Assembly.claim22_ok⟩

/-- Claim 23, statement (example at line 1287; no premises):
`\xi({C_II}^\top)=\frac{1}{2}` -/
theorem proof23 : obligation23 := by
  intro_premises
  exact ⟨Bridge.meaningful23_of Papers.Rockel2026XiTau.claim21_holds, Assembly.claim23_ok⟩

/-- Claim 24, statement (example at line 1287; no premises):
`\tau(C_II)=\frac{1}{4}` -/
theorem proof24 : obligation24 := by
  intro_premises
  exact ⟨Bridge.meaningful24_of Papers.Rockel2026XiTau.claim21_holds, Assembly.claim24_ok⟩

/-- Claim 25, statement (lemma at line 1317; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<1\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ (\exists t\in \mathbb{R},\ \forall a\in [0,1],\ \lvert y(a)\rvert\le t)\land \operatorname{Borel}(y)\land \int_0^1 y(t)\,dt=0\Rightarrow \lambda((z\in [0,1]\mapsto -x\le y(z)\land y(z)\le 1-x))=1\Rightarrow \lambda((z\in [0,1]\mapsto 0\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto z\,y(z)\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto -((1-z)\,y(z))\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow P(y)-Q(y)=\int_0^1 \max\{y(z),0\}\,(1-x-\max\{y(z),0\})\,dz+\int_0^1 \max\{-y(z),0\}\,(x-\max\{-y(z),0\})\,dz\land 2\,B(y)-P(y)=\int_0^1 \begin{cases}1&0<y(z)\\0&\text{otherwise}\end{cases}\,(\int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds-z\,y(z))\,dz+\int_0^1 \begin{cases}1&y(z)<0\\0&\text{otherwise}\end{cases}\,(\int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds+(1-z)\,y(z))\,dz+\int_0^1 \begin{cases}1&y(z)=0\\0&\text{otherwise}\end{cases}\,\int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds\,dz)` -/
theorem proof25 : obligation25 := by
  intro_premises
  exact ⟨Bridge.meaningful25_holds, Assembly.claim25_ok⟩

/-- The hypotheses of claim 25 can hold together:
`\exists x\in \mathbb{R},\ (0<x\land x<1)\land (\exists y\in [0,1]\to \mathbb{R},\ ((\exists t\in \mathbb{R},\ \forall a\in [0,1],\ \lvert y(a)\rvert\le t)\land \operatorname{Borel}(y)\land \int_0^1 y(t)\,dt=0)\land \lambda((z\in [0,1]\mapsto -x\le y(z)\land y(z)\le 1-x))=1\land \lambda((z\in [0,1]\mapsto 0\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\land \lambda((z\in [0,1]\mapsto z\,y(z)\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\land \lambda((z\in [0,1]\mapsto -((1-z)\,y(z))\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1)` -/
theorem satisfied25 : satisfiable25 := Satisfiable.satisfied25_holds

/-- Claim 26, statement (lemma at line 1334; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<1\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ (\exists t\in \mathbb{R},\ \forall a\in [0,1],\ \lvert y(a)\rvert\le t)\land \operatorname{Borel}(y)\land \int_0^1 y(t)\,dt=0\Rightarrow \lambda((z\in [0,1]\mapsto -x\le y(z)\land y(z)\le 1-x))=1\Rightarrow \lambda((z\in [0,1]\mapsto 0\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto z\,y(z)\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto -((1-z)\,y(z))\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow Q(y)\le P(y)\land P(y)\le 2\,B(y))` -/
theorem proof26 : obligation26 := by
  intro_premises
  exact ⟨Bridge.meaningful26_holds, Assembly.claim26_ok⟩

/-- Claim 27, statement (lemma at line 1397; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<1\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ (\exists t\in \mathbb{R},\ \forall a\in [0,1],\ \lvert y(a)\rvert\le t)\land \operatorname{Borel}(y)\land \int_0^1 y(t)\,dt=0\Rightarrow \lambda((z\in [0,1]\mapsto -x\le y(z)\land y(z)\le 1-x))=1\Rightarrow \lambda((z\in [0,1]\mapsto 0\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto z\,y(z)\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow \lambda((z\in [0,1]\mapsto -((1-z)\,y(z))\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\Rightarrow Q(y)=2\,B(y)\Rightarrow \lambda((z\in [0,1]\mapsto y(z)=0))=1\lor \lambda((z\in [0,1]\mapsto y(z)=\begin{cases}1&z\le x\\0&\text{otherwise}\end{cases}-x))=1)` -/
theorem proof27 : obligation27 := by
  intro_premises
  exact ⟨Bridge.meaningful27_holds, Assembly.claim27_ok⟩

/-- The hypotheses of claim 27 can hold together:
`\exists x\in \mathbb{R},\ (0<x\land x<1)\land (\exists y\in [0,1]\to \mathbb{R},\ ((\exists t\in \mathbb{R},\ \forall a\in [0,1],\ \lvert y(a)\rvert\le t)\land \operatorname{Borel}(y)\land \int_0^1 y(t)\,dt=0)\land \lambda((z\in [0,1]\mapsto -x\le y(z)\land y(z)\le 1-x))=1\land \lambda((z\in [0,1]\mapsto 0\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\land \lambda((z\in [0,1]\mapsto z\,y(z)\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\land \lambda((z\in [0,1]\mapsto -((1-z)\,y(z))\le \int_{0}^{z}y(\langle s\rangle_{[0,1]})\,ds))=1\land Q(y)=2\,B(y))` -/
theorem satisfied27 : satisfiable27 := Satisfiable.satisfied27_holds

/-- Claim 28, proof step (proof at line 1620; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land \operatorname{LTD}(x)\land \operatorname{RTI}(x)\Rightarrow \xi(x)\le \rho(x)` -/
theorem companion28 : obligation28 := by
  intro_premises
  exact ⟨Bridge.meaningful28_holds, Assembly.claim28_ok⟩

/-- Claim 29, statement (example at line 1824; no premises):
`\operatorname{LTD}(C_III)` -/
theorem proof29 : obligation29 := by
  intro_premises
  exact ⟨Bridge.meaningful29_of Papers.Rockel2026XiTau.copulas_CIII, Assembly.claim29_ok⟩

/-- Claim 30, statement (example at line 1825; no premises):
`\neg \operatorname{RTI}(C_III)` -/
theorem proof30 : obligation30 := by
  intro_premises
  exact ⟨Bridge.meaningful30_of Papers.Rockel2026XiTau.copulas_CIII, Assembly.claim30_ok⟩

/-- Claim 31, statement (example at line 1838; no premises):
`\xi(C_III)=\frac{1}{4}` -/
theorem proof31 : obligation31 := by
  intro_premises
  exact ⟨Bridge.meaningful31_of Papers.Rockel2026XiTau.copulas_CIII, Assembly.claim31_ok⟩

/-- Claim 32, statement (example at line 1838; no premises):
`\rho(C_III)=\frac{3}{16}` -/
theorem proof32 : obligation32 := by
  intro_premises
  exact ⟨Bridge.meaningful32_of Papers.Rockel2026XiTau.copulas_CIII, Assembly.claim32_ok⟩

/-- Claim 33, statement (example at line 1932; no premises):
`\operatorname{RTI}(C_IV)` -/
theorem proof33 : obligation33 := by
  intro_premises
  exact ⟨Bridge.meaningful33_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim33_ok⟩

/-- Claim 34, statement (example at line 1933; no premises):
`\neg \operatorname{LTD}(C_IV)` -/
theorem proof34 : obligation34 := by
  intro_premises
  exact ⟨Bridge.meaningful34_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim34_ok⟩

/-- Claim 35, statement (example at line 1951; no premises):
`\neg \operatorname{LTD}(C_IV)` -/
theorem proof35 : obligation35 := by
  intro_premises
  exact ⟨Bridge.meaningful35_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim35_ok⟩

/-- Claim 36, statement (example at line 1959; no premises):
`\xi(C_IV)=\frac{1}{4}` -/
theorem proof36 : obligation36 := by
  intro_premises
  exact ⟨Bridge.meaningful36_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim36_ok⟩

/-- Claim 37, statement (example at line 1959; no premises):
`\rho(C_IV)=\frac{3}{16}` -/
theorem proof37 : obligation37 := by
  intro_premises
  exact ⟨Bridge.meaningful37_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim37_ok⟩

/-- Claim 38, statement (example at line 1960; no premises):
`\xi(C_IV)-\rho(C_IV)=\frac{1}{16}\land 0<\frac{1}{16}` -/
theorem proof38 : obligation38 := by
  intro_premises
  exact ⟨Bridge.meaningful38_of Papers.Rockel2026XiTau.copulas_CIV, Assembly.claim38_ok⟩

/-- Claim 39, statement (example at line 1997; no premises):
`\operatorname{LTD}(C_II)\land \operatorname{RTI}(C_II)` -/
theorem proof39 : obligation39 := by
  intro_premises
  exact ⟨Bridge.meaningful39_of Papers.Rockel2026XiTau.copulas_CII25, Assembly.claim39_ok⟩

/-- Claim 40, statement (example at line 2003; no premises):
`\xi({C_II}^\top)=\frac{1}{2}` -/
theorem proof40 : obligation40 := by
  intro_premises
  exact ⟨Bridge.meaningful40_of Papers.Rockel2026XiTau.copulas_CII25, Assembly.claim40_ok⟩

/-- Claim 41, statement (example at line 2003; no premises):
`\rho(C_II)=\frac{3}{8}` -/
theorem proof41 : obligation41 := by
  intro_premises
  exact ⟨Bridge.meaningful41_of Papers.Rockel2026XiTau.copulas_CII25, Assembly.claim41_ok⟩

/-- Claim 42, statement (example at line 2004; no premises):
`\rho(C_II)<\xi({C_II}^\top)` -/
theorem proof42 : obligation42 := by
  intro_premises
  exact ⟨Bridge.meaningful42_of Papers.Rockel2026XiTau.copulas_CII25, Assembly.claim42_ok⟩

end Papers.Rockel2026XiTau.Source.Proofs
