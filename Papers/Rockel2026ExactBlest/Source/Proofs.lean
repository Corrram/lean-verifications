import Papers.Rockel2026ExactBlest.Source.Examples

/-! # Proofs of the definitions and claims of `article.tex`

* `definedI : wellDefinedI`: definition `I` makes sense (no division by zero, every
  argument in its domain). `definedness [h₁, …]` proves most of these; give it the
  facts it cannot find.
* `proofK : obligationK`: claim `K` holds. `intro_premises` introduces
  `cJ : claimJ` for each premise `J` (in a proof, the earlier steps and the cited
  results). A claim the text derives (a proof step, or a result with a compiled
  proof) may use only its premises, Mathlib and the article: `#leanify_certify`
  audits this.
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

set_option maxHeartbeats 2000000

namespace Papers.Rockel2026ExactBlest.Source.Proofs
open Papers.Rockel2026ExactBlest.Source

/-- Definition 0: `copulas` (`\mathcal{C}`) is well defined. -/
theorem defined0 : wellDefined0 := by
  unfold wellDefined0
  definedness []

/-- Definition 1: `M` is well defined. -/
theorem defined1 : wellDefined1 := by
  unfold wellDefined1
  definedness []

/-- Definition 2: `W` is well defined. -/
theorem defined2 : wellDefined2 := by
  unfold wellDefined2
  definedness []

/-- Definition 3: `Pi` (`\Pi`) is well defined. -/
theorem defined3 : wellDefined3 := by
  unfold wellDefined3
  definedness []

/-- Definition 4: `nu` (`\nu`) is well defined. -/
theorem defined4 : wellDefined4 := by
  unfold wellDefined4
  definedness []

/-- Definition 5: `rho` (`\rho`) is well defined. -/
theorem defined5 : wellDefined5 := by
  unfold wellDefined5
  definedness []

/-- Definition 6: `transpose` (`^\top`) is well defined. -/
theorem defined6 : wellDefined6 := by
  unfold wellDefined6
  definedness []

/-- Definition 7: `eta` (`\eta`) is well defined. -/
theorem defined7 : wellDefined7 := by
  unfold wellDefined7
  definedness []

/-- Definition 8: `Gamma` (`\Gamma`) is well defined. -/
theorem defined8 : wellDefined8 := by
  unfold wellDefined8
  definedness []

/-- Definition 9: `Leb` is well defined. -/
theorem defined9 : wellDefined9 := by
  unfold wellDefined9
  definedness []

/-- Definition 10: `survival` (`\widehat`) is well defined. -/
theorem defined10 : wellDefined10 := by
  unfold wellDefined10
  definedness []

/-- Definition 11: `reflections` (`^*_1`) is well defined. -/
theorem defined11 : wellDefined11 := by
  unfold wellDefined11
  definedness []

/-- Definition 12: `Star2` (`^*_2`) is well defined. -/
theorem defined12 : wellDefined12 := by
  unfold wellDefined12
  definedness []

/-- Definition 13: `gamma` (`\gamma_{\cdot}`) is well defined. -/
theorem defined13 : wellDefined13 := by
  unfold wellDefined13
  definedness []

/-- Definition 14: `gammaUpper` (`\gamma^_{\cdot}`) is well defined. -/
theorem defined14 : wellDefined14 := by
  unfold wellDefined14
  definedness []

/-- Definition 15: `qt` (`q_t`) is well defined. -/
theorem defined15 : wellDefined15 := by
  unfold wellDefined15
  definedness []

/-- Definition 16: `Phi` (`\Phi`) is well defined. -/
theorem defined16 : wellDefined16 := by
  unfold wellDefined16
  definedness []

/-- Definition 17: `zeta` (`\zeta_{\cdot}`) is well defined. -/
theorem defined17 : wellDefined17 := by
  unfold wellDefined17
  definedness []

/-- Definition 18: `D` (`D_{\cdot}`) is well defined. -/
theorem defined18 : wellDefined18 := Bridge.wellDefined18

/-- Definition 19: `e` (`e_{\cdot}`) is well defined. -/
theorem defined19 : wellDefined19 := by
  unfold wellDefined19
  definedness []

/-- Definition 20: `Upsilon` (`\Upsilon`) is well defined. -/
theorem defined20 : wellDefined20 := by
  unfold wellDefined20
  definedness []

/-- Definition 21: `d` (`d_{\cdot}`) is well defined. -/
theorem defined21 : wellDefined21 := by
  unfold wellDefined21
  definedness []

/-- Definition 22: `T` (`T_{\cdot}`) is well defined. -/
theorem defined22 : wellDefined22 := by
  unfold wellDefined22
  definedness []

/-- Definition 23: `A` (`A_{\cdot}`) is well defined. -/
theorem defined23 : wellDefined23 := Bridge.wellDefined23

/-- Definition 24: `z` (`z_{\cdot}`) is well defined. -/
theorem defined24 : wellDefined24 := by
  unfold wellDefined24
  definedness []

/-- Definition 25: `R` (`R_{\cdot}`) is well defined. -/
theorem defined25 : wellDefined25 := by
  unfold wellDefined25
  definedness []

/-- Definition 26: `B` (`B_{\cdot}`) is well defined. -/
theorem defined26 : wellDefined26 := Bridge.wellDefined26

/-- Definition 27: `zMinus` (`z_-`) is well defined. -/
theorem defined27 : wellDefined27 := by
  unfold wellDefined27
  definedness []

/-- Definition 28: `zPlus` (`z_+`) is well defined. -/
theorem defined28 : wellDefined28 := by
  unfold wellDefined28
  definedness []

/-- Definition 29: `B29` (`B_{\cdot}`) is well defined. -/
theorem defined29 : wellDefined29 := by
  unfold wellDefined29
  definedness []

/-- Definition 30: `Delta` (`\Delta`) is well defined. -/
theorem defined30 : wellDefined30 := by
  unfold wellDefined30
  definedness []

/-- Definition 31: `K` is well defined. -/
theorem defined31 : wellDefined31 := by
  unfold wellDefined31
  definedness []

/-- Definition 32: `kappa` (`\kappa_{\cdot}`) is well defined. -/
theorem defined32 : wellDefined32 := by
  unfold wellDefined32
  definedness []

/-- Definition 33: `varphi` (`\varphi_{\cdot}`) is well defined. -/
theorem defined33 : wellDefined33 := by
  unfold wellDefined33
  definedness []

/-- Definition 34: `psi` (`\psi_{\cdot}`) is well defined. -/
theorem defined34 : wellDefined34 := by
  unfold wellDefined34
  definedness []

/-- Definition 35: `S` (`S_{\cdot}`) is well defined. -/
theorem defined35 : wellDefined35 := by
  unfold wellDefined35
  definedness []

/-- Definition 36: `Delta36` (`\Delta`) is well defined. -/
theorem defined36 : wellDefined36 := by
  unfold wellDefined36
  definedness []

/-- Definition 37: `F` is well defined. -/
theorem defined37 : wellDefined37 := by
  unfold wellDefined37
  definedness []

/-- Definition 38: `kappa38` (`\kappa_{\cdot}`) is well defined. -/
theorem defined38 : wellDefined38 := by
  unfold wellDefined38
  definedness []

/-- Definition 39: `RMinus` (`R^-_{\cdot}`) is well defined. -/
theorem defined39 : wellDefined39 := by
  unfold wellDefined39
  definedness []

/-- Definition 40: `RPlus` (`R^+_{\cdot}`) is well defined. -/
theorem defined40 : wellDefined40 := by
  unfold wellDefined40
  definedness []

/-- Definition 41: `varphi41` (`\varphi_{\cdot}`) is well defined. -/
theorem defined41 : wellDefined41 := by
  unfold wellDefined41
  definedness []

/-- Definition 42: `psi42` (`\psi_{\cdot}`) is well defined. -/
theorem defined42 : wellDefined42 := by
  unfold wellDefined42
  definedness []

/-- Definition 43: `Delta43` (`\Delta`) is well defined. -/
theorem defined43 : wellDefined43 := by
  unfold wellDefined43
  definedness []

/-- Definition 44: `ellMinus` (`\ell_-`) is well defined. -/
theorem defined44 : wellDefined44 := by
  unfold wellDefined44
  definedness []

/-- Definition 45: `ellPlus` (`\ell_+`) is well defined. -/
theorem defined45 : wellDefined45 := by
  unfold wellDefined45
  definedness []

/-- Definition 46: `FMinus` (`F_-`) is well defined. -/
theorem defined46 : wellDefined46 := by
  unfold wellDefined46
  definedness []

/-- Definition 47: `FPlus` (`F_+`) is well defined. -/
theorem defined47 : wellDefined47 := by
  unfold wellDefined47
  definedness []

/-- Definition 48: `n` (`n_{\cdot}`) is well defined. -/
theorem defined48 : wellDefined48 := by
  unfold wellDefined48
  definedness []

/-- Definition 49: `Lambda` (`\Lambda`) is well defined. -/
theorem defined49 : wellDefined49 := by
  unfold wellDefined49
  definedness []

/-- Definition 50: `L` is well defined. -/
theorem defined50 : wellDefined50 := by
  unfold wellDefined50
  definedness []

/-- Claim 0, text (line 139; no premises):
`\operatorname{DistFn}_{[0,1]^2}(M)\land \operatorname{UnifMarg}(M)` -/
theorem proof0 : obligation0 := by
  intro_premises
  refine ⟨by unfold meaningful0; definedness [], ?_⟩
  exact Bridge.claim0

/-- Claim 1, text (line 139; no premises):
`\operatorname{DistFn}_{[0,1]^2}(W)\land \operatorname{UnifMarg}(W)` -/
theorem proof1 : obligation1 := by
  intro_premises
  refine ⟨by unfold meaningful1; definedness [], ?_⟩
  exact Bridge.claim1

/-- Claim 2, text (line 139; no premises):
`\operatorname{DistFn}_{[0,1]^2}(\Pi)\land \operatorname{UnifMarg}(\Pi)` -/
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], ?_⟩
  exact Bridge.claim2

/-- Claim 3, text (line 140; no premises):
`\nu(M)=1` -/
theorem proof3 : obligation3 := by
  intro_premises
  refine ⟨by unfold meaningful3; definedness [], ?_⟩
  exact Bridge.claim3

/-- Claim 4, text (line 140; no premises):
`\nu(W)=-1` -/
theorem proof4 : obligation4 := by
  intro_premises
  refine ⟨by unfold meaningful4; definedness [], ?_⟩
  exact Bridge.claim4

/-- Claim 5, text (line 140; no premises):
`\nu(\Pi)=0` -/
theorem proof5 : obligation5 := by
  intro_premises
  refine ⟨by unfold meaningful5; definedness [], ?_⟩
  exact Bridge.claim5

/-- Claim 6, text (line 157; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \frac{\nu(x)+\nu({x}^\top)}{2}=12\,\int_0^1 \int_0^1 (2-z-y)\,x(z,y)\,dz\,dy-2` -/
theorem proof6 : obligation6 := by
  intro_premises
  refine ⟨by unfold meaningful6; definedness [], ?_⟩
  exact Bridge.claim6

/-- The hypotheses of claim 6 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)` -/
theorem satisfied6 : satisfiable6 := by
  unfold satisfiable6
  exact ⟨Pi, Bridge.copulas_Pi⟩

/-- Claim 7, statement (lemma at line 244; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow (\forall y\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ (\forall s\in [0,1]\to [0,1]\to \mathrm{Prop},\ y(s)=\operatorname{coupling}(x)(s))\Rightarrow \rho(x)=12\,\mathbb{E}_{y}\bigl[(z\in [0,1]\mapsto (s\in [0,1]\mapsto z\,s))\bigr]-3\land \nu(x)=12\,\mathbb{E}_{y}\bigl[(z\in [0,1]\mapsto (s\in [0,1]\mapsto {z}^{2}\,s))\bigr]-2\land \nu({x}^\top)=12\,\mathbb{E}_{y}\bigl[(z\in [0,1]\mapsto (s\in [0,1]\mapsto z\,{s}^{2}))\bigr]-2\land \eta(x)=6\,\mathbb{E}_{y}\bigl[(z\in [0,1]\mapsto (s\in [0,1]\mapsto z\,(s\,(z+s))))\bigr]-2)` -/
theorem proof7 : obligation7 := by
  intro_premises
  refine ⟨by unfold meaningful7; definedness [], ?_⟩
  exact Bridge.claim7

/-- The hypotheses of claim 7 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\land (\exists y\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \forall s\in [0,1]\to [0,1]\to \mathrm{Prop},\ y(s)=\operatorname{coupling}(x)(s))` -/
theorem satisfied7 : satisfiable7 := by
  unfold satisfiable7
  exact ⟨Pi, Bridge.copulas_Pi, Leanify.UnitSquare.couplingOfCopula Pi, fun _ => rfl⟩

/-- Claim 8, statement (lemma at line 254; no premises):
`\operatorname{affine}(\rho)\text{ on }\mathcal{C}` -/
theorem proof8 : obligation8 := by
  intro_premises
  refine ⟨by unfold meaningful8; definedness [], ?_⟩
  exact Bridge.claim8

/-- Claim 9, statement (lemma at line 254; no premises):
`\operatorname{affine}(\nu)\text{ on }\mathcal{C}` -/
theorem proof9 : obligation9 := by
  intro_premises
  refine ⟨by unfold meaningful9; definedness [], ?_⟩
  exact Bridge.claim9

/-- Claim 10, statement (lemma at line 254; no premises):
`\operatorname{affine}(\eta)\text{ on }\mathcal{C}` -/
theorem proof10 : obligation10 := by
  intro_premises
  refine ⟨by unfold meaningful10; definedness [], ?_⟩
  exact Bridge.claim10

/-- Claim 11, statement (lemma at line 289; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \rho(\widehat{x})=\rho(x)\land \nu(\widehat{x})=2\,\rho(x)-\nu(x)\land \eta(\widehat{x})=2\,\rho(x)-\eta(x)` -/
theorem proof11 : obligation11 := by
  intro_premises
  refine ⟨by unfold meaningful11; definedness [], ?_⟩
  exact Bridge.claim11

/-- Claim 12, statement (lemma at line 289; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \rho({x}^*_1)=-\rho(x)\land \nu({x}^*_1)=\nu(x)-2\,\rho(x)` -/
theorem proof12 : obligation12 := by
  intro_premises
  refine ⟨by unfold meaningful12; definedness [], ?_⟩
  exact Bridge.claim12

/-- Claim 13, statement (lemma at line 289; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \rho({x}^*_2)=-\rho(x)\land \nu({x}^*_2)=-\nu(x)\land \eta({x}^*_2)=\eta(x)-\rho(x)-\nu(x)` -/
theorem proof13 : obligation13 := by
  intro_premises
  refine ⟨by unfold meaningful13; definedness [], ?_⟩
  exact Bridge.claim13

/-- Claim 14, proof step (proof at line 316; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(\widehat{x})=-(\nu(x)-2\,\rho(x))` -/
theorem companion14 : obligation14 := by
  intro_premises
  refine ⟨by unfold meaningful14; definedness [], ?_⟩
  exact Bridge.claim14

/-- Claim 15, statement (lemma at line 345; no premises):
`\forall x\in (\mathbb{R}\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \operatorname{Law}(x)\land \operatorname{UniformSecond}(x)\land \operatorname{Int}_{x}((z\in \mathbb{R}\mapsto (s\in [0,1]\mapsto z)))\land \operatorname{continuous}(F_{x})\text{ on }\{z:\top\}\Rightarrow \mathbb{E}_{x}\bigl[(y\in \mathbb{R}\mapsto (z\in [0,1]\mapsto y\,z))\bigr]\le \mathbb{E}_{x}\bigl[(y\in \mathbb{R}\mapsto (z\in [0,1]\mapsto y\,F_{x}(y)))\bigr]` -/
theorem proof15 : obligation15 := by
  intro_premises
  refine ⟨by unfold meaningful15; definedness [], ?_⟩
  exact Bridge.claim15

/-- The hypotheses of claim 15 can hold together:
`\exists x\in (\mathbb{R}\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \operatorname{Law}(x)\land \operatorname{UniformSecond}(x)\land \operatorname{Int}_{x}((z\in \mathbb{R}\mapsto (s\in [0,1]\mapsto z)))\land \operatorname{continuous}(F_{x})\text{ on }\{z:\top\}` -/
theorem satisfied15 : satisfiable15 := by
  unfold satisfiable15
  exact ⟨Bridge.exP, Bridge.exP_law, Bridge.exP_uniform, Bridge.exP_integrable, Bridge.exP_continuous⟩

/-- Claim 16, statement (lemma at line 345; no premises):
`\forall x\in (\mathbb{R}\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \operatorname{Law}(x)\land \operatorname{UniformSecond}(x)\land \operatorname{Int}_{x}((z\in \mathbb{R}\mapsto (s\in [0,1]\mapsto z)))\land \operatorname{continuous}(F_{x})\text{ on }\{z:\top\}\Rightarrow (\mathbb{E}_{x}\bigl[(y\in \mathbb{R}\mapsto (z\in [0,1]\mapsto y\,z))\bigr]=\mathbb{E}_{x}\bigl[(y\in \mathbb{R}\mapsto (z\in [0,1]\mapsto y\,F_{x}(y)))\bigr]\Leftrightarrow \operatorname{a.s.}_{x}((y\in \mathbb{R}\mapsto (z\in [0,1]\mapsto z=F_{x}(y)))))` -/
theorem proof16 : obligation16 := by
  intro_premises
  refine ⟨by unfold meaningful16; definedness [], ?_⟩
  exact Bridge.claim16

/-- Claim 17, text (line 381; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow -1\le \Phi(x)\land \Phi(x)\le 1` -/
theorem proof17 : obligation17 := by
  intro_premises
  refine ⟨by unfold meaningful17; definedness [], ?_⟩
  exact Bridge.claim17

/-- The hypotheses of claim 17 can hold together:
`\exists x\in \mathbb{R},\ -1\le x\land x\le 1` -/
theorem satisfied17 : satisfiable17 := by
  unfold satisfiable17
  exact ⟨0, by norm_num⟩

/-- Claim 18, text (line 381; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow 2\,x-\Phi(x)=-\Phi(-x)` -/
theorem proof18 : obligation18 := by
  intro_premises
  refine ⟨by unfold meaningful18; definedness [], ?_⟩
  exact Bridge.claim18

/-- Claim 19, statement (theorem at line 394; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ (\exists t\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(t)\land \rho(t)=x\land \nu(t)=y)\Leftrightarrow ((-1\le x\land x\le 1)\land -1\le y\land y\le 1)\land 2\,x-\Phi(x)\le y\land y\le \Phi(x)` -/
theorem proof19 : obligation19 := by
  intro_premises
  refine ⟨by unfold meaningful19; definedness [], ?_⟩
  exact Bridge.claim19

/-- Claim 20, statement (theorem at line 399; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow (\exists y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\land \rho(y)=x\land \nu(y)=\Phi(x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \rho(z)=x\Rightarrow \nu(z)=\Phi(x)\Rightarrow z=y)\land \mathcal{C}(\widehat{y})\land \rho(\widehat{y})=x\land \nu(\widehat{y})=2\,x-\Phi(x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \rho(z)=x\land \nu(z)=2\,x-\Phi(x)\Rightarrow z=\widehat{y}))` -/
theorem proof20 : obligation20 := by
  intro_premises
  refine ⟨by unfold meaningful20; definedness [], ?_⟩
  exact Bridge.claim20

/-- Claim 21, text (line 423; no premises):
`\forall x\in [0,1],\ \forall y\in \mathbb{R},\ 0\le y\land y\le 1\Rightarrow 0\le \zeta_{x}(y)\land \zeta_{x}(y)\le 1` -/
theorem proof21 : obligation21 := by
  intro_premises
  refine ⟨by unfold meaningful21; definedness [], ?_⟩
  exact Bridge.claim21

/-- The hypotheses of claim 21 can hold together:
`\exists x\in [0,1],\ \exists y\in \mathbb{R},\ 0\le y\land y\le 1` -/
theorem satisfied21 : satisfiable21 := by
  unfold satisfiable21
  exact ⟨0, 0, by norm_num⟩

/-- Claim 22, statement (lemma at line 466; no premises):
`\forall x\in [0,1],\ \rho(D_{x})=\begin{cases}8\,{x}^{3}-1&x\le \frac{1}{2}\\1-8\,{(1-x)}^{3}&\frac{1}{2}\le x\\\end{cases}\land \nu(D_{x})=\begin{cases}16\,{x}^{3}-12\,{x}^{4}-1&x\le \frac{1}{2}\\1-12\,{(1-x)}^{4}&\frac{1}{2}\le x\\\end{cases}` -/
theorem proof22 : obligation22 := by
  intro_premises
  refine ⟨by unfold meaningful22; definedness [], ?_⟩
  exact Bridge.claim22

/-- Claim 23, statement (lemma at line 482; no premises):
`(\forall x\in [0,1],\ -1\le \rho(D_{x})\land \rho(D_{x})\le 1)\land (\forall x\in [0,1],\ \forall y\in [0,1],\ x<y\Rightarrow \rho(D_{x})<\rho(D_{y}))\land (\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow (\exists y\in [0,1],\ \rho(D_{y})=x))` -/
theorem proof23 : obligation23 := by
  intro_premises
  refine ⟨by unfold meaningful23; definedness [], ?_⟩
  exact Bridge.claim23

/-- Claim 24, statement (lemma at line 482; no premises):
`\forall x\in [0,1],\ \nu(D_{x})=\Phi(\rho(D_{x}))` -/
theorem proof24 : obligation24 := by
  intro_premises
  refine ⟨by unfold meaningful24; definedness [], ?_⟩
  exact Bridge.claim24

/-- Claim 25, statement (corollary at line 513; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \lvert \nu(x)-\rho(x)\rvert\le \frac{1}{4}` -/
theorem proof25 : obligation25 := by
  intro_premises
  refine ⟨by unfold meaningful25; definedness [], ?_⟩
  exact Bridge.claim25

/-- Claim 26, statement (corollary at line 514; no premises):
`((\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\rho(x)\le \frac{1}{4})\land (\mathcal{C}(D_{\frac{1}{2}})\land \nu(D_{\frac{1}{2}})-\rho(D_{\frac{1}{2}})=\frac{1}{4})\land (\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\rho(x)=\frac{1}{4}\Rightarrow x=D_{\frac{1}{2}}))\land \rho(D_{\frac{1}{2}})=0` -/
theorem proof26 : obligation26 := by
  intro_premises
  refine ⟨by unfold meaningful26; definedness [], ?_⟩
  exact Bridge.claim26

/-- Claim 27, statement (corollary at line 515; no premises):
`(\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow -(\frac{1}{4})\le \nu(x)-\rho(x))\land (\mathcal{C}(\widehat{D_{\frac{1}{2}}})\land \nu(\widehat{D_{\frac{1}{2}}})-\rho(\widehat{D_{\frac{1}{2}}})=-(\frac{1}{4}))\land (\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\rho(x)=-(\frac{1}{4})\Rightarrow x=\widehat{D_{\frac{1}{2}}})` -/
theorem proof27 : obligation27 := by
  intro_premises
  refine ⟨by unfold meaningful27; definedness [], ?_⟩
  exact Bridge.claim27

/-- Claim 28, proof step (proof at line 521; premises: claim 17, claim 18):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 0\Rightarrow \Phi(x)-x=x+1-\frac{3}{4}\,{(1+x)}^{\frac{4}{3}}` -/
theorem proof28 : obligation28 := by
  intro_premises
  refine ⟨by unfold meaningful28; definedness [], ?_⟩
  intro x hx
  unfold Phi
  rw [ite_eq_left hx]
  ring

/-- The hypotheses of claim 28 can hold together:
`\exists x\in \mathbb{R},\ -1\le x\land x\le 0` -/
theorem satisfied28 : satisfiable28 := by
  unfold satisfiable28
  exact ⟨0, by norm_num⟩

/-- Claim 29, proof step (proof at line 521; premises: claim 17, claim 18, claim 28):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 0\Rightarrow ((y\in \mathbb{R}\,[-1\le y\land y\le 0]\mapsto y+1-\frac{3}{4}\,{(1+y)}^{\frac{4}{3}}))'(x)=1-{(1+x)}^{\frac{1}{3}}\text{ within }(y\in \mathbb{R}\mapsto -1\le y\land y\le 0)\land (x<0\Rightarrow 0<1-{(1+x)}^{\frac{1}{3}})` -/
theorem proof29 : obligation29 := by
  intro_premises
  refine ⟨by unfold meaningful29; definedness [], ?_⟩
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

/-- Claim 30, proof step (proof at line 522; premises: claim 17, claim 18, claim 28, claim 29):
`\forall x\in \mathbb{R},\ 0\le x\land x\le 1\Rightarrow \Phi(x)-x=1-x-\frac{3}{4}\,{(1-x)}^{\frac{4}{3}}` -/
theorem proof30 : obligation30 := by
  intro_premises
  refine ⟨by unfold meaningful30; definedness [], ?_⟩
  intro x hx
  unfold Phi
  by_cases h : -1 ≤ x ∧ x ≤ 0
  · have : x = 0 := le_antisymm h.2 hx.1
    subst this
    rw [ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_left hx]
    ring

/-- The hypotheses of claim 30 can hold together:
`\exists x\in \mathbb{R},\ 0\le x\land x\le 1` -/
theorem satisfied30 : satisfiable30 := by
  unfold satisfiable30
  exact ⟨0, by norm_num⟩

/-- Claim 31, proof step (proof at line 522; premises: claim 17, claim 18, claim 28, claim 29, claim 30):
`\forall x\in \mathbb{R},\ 0\le x\land x\le 1\Rightarrow ((y\in \mathbb{R}\,[0\le y\land y\le 1]\mapsto 1-y-\frac{3}{4}\,{(1-y)}^{\frac{4}{3}}))'(x)={(1-x)}^{\frac{1}{3}}-1\text{ within }(y\in \mathbb{R}\mapsto 0\le y\land y\le 1)\land (0<x\Rightarrow {(1-x)}^{\frac{1}{3}}-1<0)` -/
theorem proof31 : obligation31 := by
  intro_premises
  refine ⟨by unfold meaningful31; definedness [], ?_⟩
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

/-- Claim 32, text (line 586; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow 0\le \Upsilon(x)\land \Upsilon(x)\le \frac{27}{128}` -/
theorem proof32 : obligation32 := by
  intro_premises
  refine ⟨by unfold meaningful32; definedness [], ?_⟩
  exact Bridge.claim32

/-- Claim 33, statement (theorem at line 607; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ (\exists t\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(t)\land \eta(t)=x\land \nu(t)=y)\Leftrightarrow (-1\le x\land x\le 1)\land \lvert y-x\rvert\le \Upsilon(x)` -/
theorem proof33 : obligation33 := by
  intro_premises
  refine ⟨by unfold meaningful33; definedness [], ?_⟩
  exact Bridge.claim33

/-- Claim 34, statement (theorem at line 612; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow (\exists y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\land \eta(y)=x\land \nu(y)=x+\Upsilon(x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \eta(z)=x\Rightarrow \nu(z)=x+\Upsilon(x)\Rightarrow z=y)\land \mathcal{C}({y}^\top)\land \eta({y}^\top)=x\land \nu({y}^\top)=x-\Upsilon(x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \eta(z)=x\land \nu(z)=x-\Upsilon(x)\Rightarrow z={y}^\top))` -/
theorem proof34 : obligation34 := by
  intro_premises
  refine ⟨by unfold meaningful34; definedness [], ?_⟩
  exact Bridge.claim34

/-- Claim 35, text (line 669; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}\Rightarrow 0<z_{x}\land z_{x}<x` -/
theorem proof35 : obligation35 := by
  intro_premises
  refine ⟨by unfold meaningful35; definedness [], ?_⟩
  exact Bridge.claim35

/-- The hypotheses of claim 35 can hold together:
`\exists x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}` -/
theorem satisfied35 : satisfiable35 := by
  unfold satisfiable35
  exact ⟨1 / 4, by norm_num⟩

/-- Claim 36, statement (lemma at line 712; no premises):
`\forall x\in [0,1],\ \forall y\in \mathbb{R},\ 0<y\land y\le \frac{1}{2}\Rightarrow \eta(A_{x})=2\,{x}^{3}-1\land \nu(A_{x})=2\,(2-x)\,{x}^{3}-1\land (\eta(B_{y})=e_{y}\land e_{y}=-1+\frac{{y}^{3}\,(2\,{y}^{2}-9\,y+8)}{8\,{(1-y)}^{2}})\land \nu(B_{y})=-1+\frac{(2-y)\,{y}^{3}}{1-y}` -/
theorem proof36 : obligation36 := by
  intro_premises
  refine ⟨by unfold meaningful36; definedness [], ?_⟩
  exact Bridge.claim36

/-- The hypotheses of claim 36 can hold together:
`\exists x\in [0,1],\ \exists y\in \mathbb{R},\ 0<y\land y\le \frac{1}{2}` -/
theorem satisfied36 : satisfiable36 := by
  unfold satisfiable36
  exact ⟨0, 1 / 4, by norm_num⟩

/-- Claim 37, statement (lemma at line 721; no premises):
`\forall x\in [0,1],\ \nu(A_{x})-\eta(A_{x})=2\,(1-x)\,{x}^{3}` -/
theorem proof37 : obligation37 := by
  intro_premises
  refine ⟨by unfold meaningful37; definedness [], ?_⟩
  exact Bridge.claim37

/-- Claim 38, statement (lemma at line 721; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x\le \frac{1}{2}\Rightarrow \nu(B_{x})-\eta(B_{x})=\Upsilon(e_{x})` -/
theorem proof38 : obligation38 := by
  intro_premises
  refine ⟨by unfold meaningful38; definedness [], ?_⟩
  exact Bridge.claim38

/-- The hypotheses of claim 38 can hold together:
`\exists x\in \mathbb{R},\ 0<x\land x\le \frac{1}{2}` -/
theorem satisfied38 : satisfiable38 := by
  unfold satisfiable38
  exact ⟨1 / 4, by norm_num⟩

/-- Claim 39, statement (lemma at line 722; no premises):
`(\forall x\in [0,1],\ \forall y\in [0,1],\ x<y\Rightarrow \eta(A_{x})<\eta(A_{y}))\land (\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ 0<x\land x\le \frac{1}{2}\Rightarrow 0<y\land y\le \frac{1}{2}\Rightarrow x<y\Rightarrow \eta(B_{x})<\eta(B_{y}))` -/
theorem proof39 : obligation39 := by
  intro_premises
  refine ⟨by unfold meaningful39; definedness [], ?_⟩
  exact Bridge.claim39

/-- Claim 40, statement (lemma at line 723; no premises):
`(\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x\le 1\Rightarrow -(\frac{3}{4})\le \eta(A_{\langle x\rangle_{[0,1]}})\land \eta(A_{\langle x\rangle_{[0,1]}})\le 1)\land (\forall x\in \mathbb{R},\ -(\frac{3}{4})\le x\land x\le 1\Rightarrow (\exists y\in \mathbb{R},\ (\frac{1}{2}\le y\land y\le 1)\land \eta(A_{\langle y\rangle_{[0,1]}})=x))` -/
theorem proof40 : obligation40 := by
  intro_premises
  refine ⟨by unfold meaningful40; definedness [], ?_⟩
  exact Bridge.claim40

/-- Claim 41, statement (lemma at line 723; no premises):
`(\forall x\in \mathbb{R},\ 0<x\land x\le \frac{1}{2}\Rightarrow -1<\eta(B_{x})\land \eta(B_{x})\le -(\frac{3}{4}))\land (\forall x\in \mathbb{R},\ -1<x\land x\le -(\frac{3}{4})\Rightarrow (\exists y\in \mathbb{R},\ (0<y\land y\le \frac{1}{2})\land \eta(B_{y})=x))` -/
theorem proof41 : obligation41 := by
  intro_premises
  refine ⟨by unfold meaningful41; definedness [], ?_⟩
  exact Bridge.claim41

/-- Claim 42, proof step (proof at line 738; no premises):
`\eta(B_{\frac{1}{2}})=-(\frac{3}{4})` -/
theorem companion42 : obligation42 := by
  intro_premises
  refine ⟨by unfold meaningful42; definedness [], ?_⟩
  exact Bridge.claim42

/-- Claim 43, proof step (proof at line 738; premises: claim 42):
`\lim_{x\to 0}\eta(B_{x})=-1` -/
theorem companion43 : obligation43 := by
  intro_premises
  refine ⟨by unfold meaningful43; definedness [], ?_⟩
  exact Bridge.claim43

/-- Claim 44, statement (lemma at line 755; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(y)\Rightarrow (\forall z\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(z)\Rightarrow (\forall s\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(s)\Rightarrow (\forall t\in [0,1],\ \forall a\in [0,1],\ 0\le \Delta(x,y,z,t,a))\Rightarrow \mathbb{E}_{s}\bigl[(t\in [0,1]\mapsto (a\in [0,1]\mapsto x(t,a)))\bigr]\le \int_0^1 y(t)\,dt+\int_0^1 z(t)\,dt)))` -/
theorem proof44 : obligation44 := by
  intro_premises
  refine ⟨by unfold meaningful44; definedness [], ?_⟩
  exact Bridge.claim44

/-- The hypotheses of claim 44 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\land (\exists y\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(y)\land (\exists z\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(z)\land (\exists s\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(s)\land (\forall t\in [0,1],\ \forall a\in [0,1],\ 0\le \Delta(x,y,z,t,a)))))` -/
theorem satisfied44 : satisfiable44 := by
  unfold satisfiable44
  exact ⟨Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, Bridge.ex_Gamma, Bridge.ex_Delta⟩

/-- Claim 45, statement (lemma at line 755; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(y)\Rightarrow (\forall z\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(z)\Rightarrow (\forall s\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(s)\Rightarrow (\forall t\in [0,1],\ \forall a\in [0,1],\ 0\le \Delta(x,y,z,t,a))\Rightarrow (\mathbb{E}_{s}\bigl[(t\in [0,1]\mapsto (a\in [0,1]\mapsto x(t,a)))\bigr]=\int_0^1 y(t)\,dt+\int_0^1 z(t)\,dt\Leftrightarrow s(K(x,y,z))=1))))` -/
theorem proof45 : obligation45 := by
  intro_premises
  refine ⟨by unfold meaningful45; definedness [], ?_⟩
  exact Bridge.claim45

/-- Claim 46, statement (lemma at line 760; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\Rightarrow (\forall y\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(y)\Rightarrow (\forall z\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(z)\Rightarrow (\forall s\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(s)\Rightarrow (\forall t\in [0,1],\ \forall a\in [0,1],\ 0\le \Delta(x,y,z,t,a))\Rightarrow (\exists t\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(t)\land t(K(x,y,z))=1)\Rightarrow (\mathbb{E}_{s}\bigl[(t\in [0,1]\mapsto (a\in [0,1]\mapsto x(t,a)))\bigr]=(\sup\{t\in \mathbb{R} : \exists p\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(p)\land \mathbb{E}_{p}\bigl[(q\in [0,1]\mapsto (w\in [0,1]\mapsto x(q,w)))\bigr]=t\})\Leftrightarrow s(K(x,y,z))=1))))` -/
theorem proof46 : obligation46 := by
  intro_premises
  refine ⟨by unfold meaningful46; definedness [], ?_⟩
  exact Bridge.claim46

/-- The hypotheses of claim 46 can hold together:
`\exists x\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(x)\land (\exists y\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(y)\land (\exists z\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(z)\land (\exists s\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(s)\land (\forall t\in [0,1],\ \forall a\in [0,1],\ 0\le \Delta(x,y,z,t,a))\land (\exists t\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(t)\land t(K(x,y,z))=1))))` -/
theorem satisfied46 : satisfiable46 := by
  unfold satisfiable46
  exact ⟨Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, Bridge.ex_Gamma, Bridge.ex_Delta, gamma id, Bridge.ex_Gamma, Bridge.ex_gamma_K⟩

/-- Claim 47, statement (lemma at line 763; no premises):
`\forall x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\Rightarrow (\forall y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\Rightarrow (\forall z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\Rightarrow (\forall s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\Rightarrow (\forall t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\Rightarrow (\forall a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\Rightarrow (\forall b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(b)\land b(K(s,t,a))=1\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (q=x(p)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\Rightarrow (\forall p\in [0,1]\to [0,1]\to \mathrm{Prop},\ \operatorname{Meas}(p)\Rightarrow b(p)=\gamma_{x}(p))))))))` -/
theorem proof47 : obligation47 := by
  intro_premises
  refine ⟨by unfold meaningful47; definedness [], ?_⟩
  exact Bridge.claim47

/-- The hypotheses of claim 47 can hold together:
`\exists x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\land (\exists y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\land (\exists z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\land (\exists s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\land (\exists t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\land (\exists a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\land (\exists b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ (\Gamma(b)\land b(K(s,t,a))=1)\land (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\land (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (q=x(p)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\land (\exists p\in [0,1]\to [0,1]\to \mathrm{Prop},\ \operatorname{Meas}(p))))))))` -/
theorem satisfied47 : satisfiable47 := by
  unfold satisfiable47
  exact ⟨id, measurable_id, fun _ => False, Bridge.ex_finite, fun _ => False, Bridge.ex_finite, Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, ⟨Bridge.ex_Gamma, Bridge.ex_gamma_K⟩, Bridge.ex_Delta, Bridge.ex_graph, fun _ _ => True, Bridge.ex_measurable⟩

/-- Claim 48, statement (lemma at line 763; no premises):
`\forall x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\Rightarrow (\forall y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\Rightarrow (\forall z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\Rightarrow (\forall s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\Rightarrow (\forall t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\Rightarrow (\forall a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\Rightarrow (\forall b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(b)\land b(K(s,t,a))=1\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (q=x(p)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\Rightarrow \operatorname{LebPreserving}(x)))))))` -/
theorem proof48 : obligation48 := by
  intro_premises
  refine ⟨by unfold meaningful48; definedness [], ?_⟩
  exact Bridge.claim48

/-- The hypotheses of claim 48 can hold together:
`\exists x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\land (\exists y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\land (\exists z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\land (\exists s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\land (\exists t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\land (\exists a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\land (\exists b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ (\Gamma(b)\land b(K(s,t,a))=1)\land (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\land (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (q=x(p)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))))))))` -/
theorem satisfied48 : satisfiable48 := by
  unfold satisfiable48
  exact ⟨id, measurable_id, fun _ => False, Bridge.ex_finite, fun _ => False, Bridge.ex_finite, Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, ⟨Bridge.ex_Gamma, Bridge.ex_gamma_K⟩, Bridge.ex_Delta, Bridge.ex_graph⟩

/-- Claim 49, statement (lemma at line 764; no premises):
`\forall x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\Rightarrow (\forall y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\Rightarrow (\forall z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\Rightarrow (\forall s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\Rightarrow (\forall t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\Rightarrow (\forall a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\Rightarrow (\forall b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(b)\land b(K(s,t,a))=1\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (p=x(q)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\Rightarrow (\forall p\in [0,1]\to [0,1]\to \mathrm{Prop},\ \operatorname{Meas}(p)\Rightarrow b(p)=\gamma^_{x}(p))))))))` -/
theorem proof49 : obligation49 := by
  intro_premises
  refine ⟨Bridge.meaningful49, ?_⟩
  exact Bridge.claim49

/-- The hypotheses of claim 49 can hold together:
`\exists x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\land (\exists y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\land (\exists z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\land (\exists s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\land (\exists t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\land (\exists a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\land (\exists b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ (\Gamma(b)\land b(K(s,t,a))=1)\land (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\land (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (p=x(q)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\land (\exists p\in [0,1]\to [0,1]\to \mathrm{Prop},\ \operatorname{Meas}(p))))))))` -/
theorem satisfied49 : satisfiable49 := by
  unfold satisfiable49
  exact ⟨id, measurable_id, fun _ => False, Bridge.ex_finite, fun _ => False, Bridge.ex_finite, Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, ⟨Bridge.ex_Gamma, Bridge.ex_gamma_K⟩, Bridge.ex_Delta, Bridge.ex_graph', fun _ _ => True, Bridge.ex_measurable⟩

/-- Claim 50, statement (lemma at line 764; no premises):
`\forall x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\Rightarrow (\forall y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\Rightarrow (\forall z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\Rightarrow (\forall s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\Rightarrow (\forall t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\Rightarrow (\forall a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\Rightarrow (\forall b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ \Gamma(b)\land b(K(s,t,a))=1\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\Rightarrow (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (p=x(q)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))\Rightarrow \operatorname{LebPreserving}(x)))))))` -/
theorem proof50 : obligation50 := by
  intro_premises
  refine ⟨by unfold meaningful50; definedness [], ?_⟩
  exact Bridge.claim50

/-- The hypotheses of claim 50 can hold together:
`\exists x\in [0,1]\to [0,1],\ \operatorname{Borel}(x)\land (\exists y\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(y)\land (\exists z\in [0,1]\to \mathrm{Prop},\ \operatorname{Finite}(z)\land (\exists s\in [0,1]\to [0,1]\to \mathbb{R},\ \operatorname{Continuous}(s)\land (\exists t\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(t)\land (\exists a\in [0,1]\to \mathbb{R},\ \operatorname{Continuous}(a)\land (\exists b\in ([0,1]\to [0,1]\to \mathrm{Prop})\to \mathbb{R},\ (\Gamma(b)\land b(K(s,t,a))=1)\land (\forall p\in [0,1],\ \forall q\in [0,1],\ 0\le \Delta(s,t,a,p,q))\land (\forall p\in [0,1],\ \forall q\in [0,1],\ K(s,t,a,p,q)\Rightarrow (p=x(q)\lor y(p)\land 0\le q\land q\le 1)\lor (0\le p\land p\le 1)\land z(q))))))))` -/
theorem satisfied50 : satisfiable50 := by
  unfold satisfiable50
  exact ⟨id, measurable_id, fun _ => False, Bridge.ex_finite, fun _ => False, Bridge.ex_finite, Bridge.exC, Bridge.exC_cont, Bridge.exZ, Bridge.exZ_cont, Bridge.exZ, Bridge.exZ_cont, gamma id, ⟨Bridge.ex_Gamma, Bridge.ex_gamma_K⟩, Bridge.ex_Delta, Bridge.ex_graph'⟩

/-- Claim 51, statement (proposition at line 800; no premises):
`\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x<1\Rightarrow (\forall y\in [0,1],\ \forall z\in [0,1],\ d_{\kappa_{x}}(y,z)\le \varphi_{x}(y)+\psi_{x}(z))` -/
theorem proof51 : obligation51 := by
  intro_premises
  refine ⟨by unfold meaningful51; definedness [], ?_⟩
  exact Bridge.claim51

/-- The hypotheses of claim 51 can hold together:
`\exists x\in \mathbb{R},\ \frac{1}{2}\le x\land x<1` -/
theorem satisfied51 : satisfiable51 := by
  unfold satisfiable51
  exact ⟨3 / 4, by norm_num⟩

/-- Claim 52, statement (proposition at line 805; no premises):
`\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x<1\Rightarrow \frac{1}{2}<x\Rightarrow (\forall y\in [0,1],\ \forall z\in [0,1],\ \varphi_{x}(y)+\psi_{x}(z)=d_{\kappa_{x}}(y,z)\Leftrightarrow S_{x}(y,z))` -/
theorem proof52 : obligation52 := by
  intro_premises
  refine ⟨by unfold meaningful52; definedness [], ?_⟩
  exact Bridge.claim52

/-- The hypotheses of claim 52 can hold together:
`\exists x\in \mathbb{R},\ (\frac{1}{2}\le x\land x<1)\land \frac{1}{2}<x` -/
theorem satisfied52 : satisfiable52 := by
  unfold satisfiable52
  exact ⟨3 / 4, by norm_num⟩

/-- Claim 53, statement (proposition at line 805; no premises):
`\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x<1\Rightarrow x=\frac{1}{2}\Rightarrow (\forall y\in [0,1],\ \forall z\in [0,1],\ \varphi_{x}(y)+\psi_{x}(z)=d_{\kappa_{x}}(y,z)\Leftrightarrow S_{\frac{1}{2}}(y,z)\lor (\frac{1}{2}\le y\land y\le 1)\land z=\frac{1}{2})` -/
theorem proof53 : obligation53 := by
  intro_premises
  refine ⟨by unfold meaningful53; definedness [], ?_⟩
  exact Bridge.claim53

/-- The hypotheses of claim 53 can hold together:
`\exists x\in \mathbb{R},\ (\frac{1}{2}\le x\land x<1)\land x=\frac{1}{2}` -/
theorem satisfied53 : satisfiable53 := by
  unfold satisfiable53
  exact ⟨1 / 2, by norm_num⟩

/-- Claim 54, statement (proposition at line 898; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}\Rightarrow (\forall y\in [0,1],\ \forall z\in [0,1],\ d_{\kappa_{x}}(y,z)\le \varphi_{x}(y)+\psi_{x}(z))` -/
theorem proof54 : obligation54 := by
  intro_premises
  refine ⟨by unfold meaningful54; definedness [], ?_⟩
  exact Bridge.claim54

/-- Claim 55, statement (proposition at line 898; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}\Rightarrow (\forall y\in [0,1],\ \forall z\in [0,1],\ \varphi_{x}(y)+\psi_{x}(z)=d_{\kappa_{x}}(y,z)\Leftrightarrow y=R_{x}(z))` -/
theorem proof55 : obligation55 := by
  intro_premises
  refine ⟨by unfold meaningful55; definedness [], ?_⟩
  exact Bridge.claim55

/-- Claim 56, statement (corollary at line 1023; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \lvert \nu(x)-\eta(x)\rvert\le \frac{27}{128}\land (\lvert \nu(x)-\eta(x)\rvert\le \frac{27}{128}\Leftrightarrow \lvert \nu(x)-\nu({x}^\top)\rvert\le \frac{27}{64})` -/
theorem proof56 : obligation56 := by
  intro_premises
  refine ⟨by unfold meaningful56; definedness [], ?_⟩
  exact Bridge.claim56

/-- Claim 57, statement (corollary at line 1029; no premises):
`(\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\eta(x)\le \frac{27}{128})\land (\mathcal{C}(A_{\frac{3}{4}})\land \nu(A_{\frac{3}{4}})-\eta(A_{\frac{3}{4}})=\frac{27}{128})\land (\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\eta(x)=\frac{27}{128}\Rightarrow x=A_{\frac{3}{4}})` -/
theorem proof57 : obligation57 := by
  intro_premises
  refine ⟨by unfold meaningful57; definedness [], ?_⟩
  exact Bridge.claim57

/-- Claim 58, statement (corollary at line 1029; no premises):
`\eta(A_{\frac{3}{4}})=-(\frac{5}{32})` -/
theorem proof58 : obligation58 := by
  intro_premises
  refine ⟨by unfold meaningful58; definedness [], ?_⟩
  exact Bridge.claim58

/-- Claim 59, statement (corollary at line 1029; no premises):
`\nu(A_{\frac{3}{4}})=\frac{7}{128}` -/
theorem proof59 : obligation59 := by
  intro_premises
  refine ⟨by unfold meaningful59; definedness [], ?_⟩
  exact Bridge.claim59

/-- Claim 60, statement (corollary at line 1029; no premises):
`(\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow -(\frac{27}{128})\le \nu(x)-\eta(x))\land (\mathcal{C}({A_{\frac{3}{4}}}^\top)\land \nu({A_{\frac{3}{4}}}^\top)-\eta({A_{\frac{3}{4}}}^\top)=-(\frac{27}{128}))\land (\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu(x)-\eta(x)=-(\frac{27}{128})\Rightarrow x={A_{\frac{3}{4}}}^\top)` -/
theorem proof60 : obligation60 := by
  intro_premises
  refine ⟨by unfold meaningful60; definedness [], ?_⟩
  exact Bridge.claim60

/-- Claim 61, text (line 1062; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow -1\le \Lambda(x)\land \Lambda(x)\le 1` -/
theorem proof61 : obligation61 := by
  intro_premises
  refine ⟨by unfold meaningful61; definedness [], ?_⟩
  exact Bridge.claim61

/-- Claim 62, statement (corollary at line 1083; no premises):
`(\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ (\exists t\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(t)\land \nu(t)=x\land \nu({t}^\top)=y)\Leftrightarrow ((-1\le x\land x\le 1)\land -1\le y\land y\le 1)\land \lvert x-y\rvert\le 2\,\Upsilon(\frac{x+y}{2}))\land (\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ ((-1\le x\land x\le 1)\land -1\le y\land y\le 1)\land \lvert x-y\rvert\le 2\,\Upsilon(\frac{x+y}{2})\Leftrightarrow ((-1\le x\land x\le 1)\land -1\le y\land y\le 1)\land (\iota t\in \mathbb{R}.\ (-1\le t\land t\le 1)\land \Lambda(t)=x)\le y\land y\le \Lambda(x))` -/
theorem proof62 : obligation62 := by
  intro_premises
  refine ⟨by unfold meaningful62; definedness [], ?_⟩
  exact Bridge.claim62

/-- Claim 63, statement (corollary at line 1089; no premises):
`\forall x\in \mathbb{R},\ -1\le x\land x\le 1\Rightarrow ((\forall y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\Rightarrow \nu(y)=x\Rightarrow \nu({y}^\top)\le \Lambda(x))\land (\exists y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\land \nu(y)=x\land \nu({y}^\top)=\Lambda(x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \nu(z)=x\Rightarrow \nu({z}^\top)=\Lambda(x)\Rightarrow z=y)))\land (\forall y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\Rightarrow \nu(y)=x\Rightarrow (\iota z\in \mathbb{R}.\ (-1\le z\land z\le 1)\land \Lambda(z)=x)\le \nu({y}^\top))\land (\exists y\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(y)\land \nu(y)=x\land \nu({y}^\top)=(\iota z\in \mathbb{R}.\ (-1\le z\land z\le 1)\land \Lambda(z)=x)\land (\forall z\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(z)\Rightarrow \nu(z)=x\Rightarrow \nu({z}^\top)=(\iota s\in \mathbb{R}.\ (-1\le s\land s\le 1)\land \Lambda(s)=x)\Rightarrow z=y))` -/
theorem proof63 : obligation63 := by
  intro_premises
  refine ⟨by unfold meaningful63; definedness [], ?_⟩
  exact Bridge.claim63

/-- Claim 64, statement (corollary at line 1090; no premises):
`\nu(W)=-1` -/
theorem proof64 : obligation64 := by
  intro_premises
  refine ⟨by unfold meaningful64; definedness [], ?_⟩
  exact Bridge.claim64

/-- Claim 65, statement (corollary at line 1090; no premises):
`\nu({W}^\top)=\Lambda(-1)` -/
theorem proof65 : obligation65 := by
  intro_premises
  refine ⟨by unfold meaningful65; definedness [], ?_⟩
  exact Bridge.claim65

/-- Claim 66, statement (corollary at line 1091; no premises):
`\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x\le 1\Rightarrow \nu({A_{\langle x\rangle_{[0,1]}}}^\top)=2\,{x}^{4}-1` -/
theorem proof66 : obligation66 := by
  intro_premises
  refine ⟨by unfold meaningful66; definedness [], ?_⟩
  exact Bridge.claim66

/-- The hypotheses of claim 66 can hold together:
`\exists x\in \mathbb{R},\ \frac{1}{2}\le x\land x\le 1` -/
theorem satisfied66 : satisfiable66 := by
  unfold satisfiable66
  exact ⟨3 / 4, by norm_num⟩

/-- Claim 67, statement (corollary at line 1091; no premises):
`\forall x\in \mathbb{R},\ \frac{1}{2}\le x\land x\le 1\Rightarrow \nu(A_{\langle x\rangle_{[0,1]}})=\Lambda(2\,{x}^{4}-1)` -/
theorem proof67 : obligation67 := by
  intro_premises
  refine ⟨by unfold meaningful67; definedness [], ?_⟩
  exact Bridge.claim67

/-- Claim 68, statement (corollary at line 1092; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}\Rightarrow \nu({B_{x}}^\top)=n_{x}` -/
theorem proof68 : obligation68 := by
  intro_premises
  refine ⟨by unfold meaningful68; definedness [], ?_⟩
  exact Bridge.claim68

/-- Claim 69, statement (corollary at line 1092; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<\frac{1}{2}\Rightarrow \nu(B_{x})=\Lambda(n_{x})` -/
theorem proof69 : obligation69 := by
  intro_premises
  refine ⟨by unfold meaningful69; definedness [], ?_⟩
  exact Bridge.claim69

/-- Claim 70, statement (remark at line 1174; no premises):
`\forall x\in [0,1]\to [0,1]\to \mathbb{R},\ \mathcal{C}(x)\Rightarrow \nu({x}^*_2)-\eta({x}^*_2)=-\nu(x)-(\eta(x)-\rho(x)-\nu(x))\land -\nu(x)-(\eta(x)-\rho(x)-\nu(x))=\rho(x)-\eta(x)` -/
theorem proof70 : obligation70 := by
  intro_premises
  refine ⟨by unfold meaningful70; definedness [], ?_⟩
  exact Bridge.claim70

end Papers.Rockel2026ExactBlest.Source.Proofs
