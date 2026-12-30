import NT.DynamicalSystems.BasinCrisis.NewtonActualRetainedPairInputs

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 1000000 in
/-- A common power of the inverse-gap budget controls the entire
moving frame read. This bound preserves the state and angle factor. -/
theorem newtonFramePairWidthCost_power {K D α β a t u : ℝ}
    (hK : 2 ≤ K) (hD : 0 ≤ D) (ht : t < a) (hu : u < t)
    (hAt : 1/((a-t)/2) ≤ K) (hTu : 1/((t-u)/2) ≤ K) :
    newtonFramePairWidthCost K D α β a t u ≤ K^12*(D+|α-β|) := by
  let q := D+|α-β|
  let R := newtonRawPairWidthCost K D α β a t
  let S := (1+2*K)^2*R+(1/4)/((t-u)/2)*|α-β|
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  have hq₁ : |α-β| ≤ q := le_add_of_nonneg_left hD
  have hEq : D ≤ q := le_add_of_nonneg_right (abs_nonneg _)
  have ht₁ := half_pos (sub_pos.mpr ht)
  have hu₁ := half_pos (sub_pos.mpr hu)
  have hta : 1/((a-u)/2) ≤ K := (one_div_le_one_div_of_le ht₁ (by linarith)).trans hAt
  have hK4 : K ≤ K^4 := by simpa only [pow_one] using pow_le_pow_right₀ hK₁ (by decide : (1:ℕ) ≤ 4)
  have hL4 : K^2 ≤ K^4 := pow_le_pow_right₀ hK₁ (by decide)
  have h14 : 1 ≤ K^4 := one_le_pow₀ hK₁
  have hR : R ≤ 2*K^2*q := by
    unfold R newtonRawPairWidthCost
    change (1+K+K/((a-t)/2))*q ≤ _
    have hG : K/((a-t)/2) ≤ K^2 := by
      rw [show K/((a-t)/2)=K*(1/((a-t)/2)) by ring,pow_two]
      exact mul_le_mul_of_nonneg_left hAt hK₀
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK₀ (show 0 ≤ K-2 by linarith)]) hq
  have hN : (1+2*K)^2*R ≤ 18*K^4*q := by
    have hPoly : (1+2*K)^2 ≤ (3*K)^2 := by gcongr; linarith
    exact (mul_le_mul hPoly hR (by unfold R newtonRawPairWidthCost; positivity) (by positivity)).trans_eq (by ring)
  have hAux (c b : ℝ) (hc : 0 ≤ c) (hb : 1/b ≤ K) :
      c/b*|α-β| ≤ c*K^4*q := by
    rw [show c/b*|α-β|=(c*(1/b))*|α-β| by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb.trans hK4) hc) hq₁ (abs_nonneg _) (by positivity)
  have hS : S ≤ 19*K^4*q := by
    unfold S
    have hr := hAux (1/4) ((t-u)/2) (by norm_num) hTu
    linarith [mul_nonneg (pow_nonneg hK₀ 4) hq]
  have hR4 : R ≤ 2*K^4*q := hR.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL4 (by norm_num)) hq)
  have hD4 : D ≤ K^4*q := hEq.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h14 hq)
  have hb : newtonFramePairWidthCost K D α β a t u ≤ 256*K^4*q := by
    unfold newtonFramePairWidthCost
    change 4*(5*R+2*S+D+(1/16)/((a-u)/2)*|α-β|) ≤ _
    linarith [hAux (1/16) ((a-u)/2) (by norm_num) hta,mul_nonneg (pow_nonneg hK₀ 4) hq]
  have h256 : (256:ℝ) ≤ K^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 8
    norm_num at h
    exact h
  exact hb.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h256 (pow_nonneg hK₀ 4)) hq).trans_eq (by ring))

set_option maxHeartbeats 800000 in
/-- Polynomial budgets for the actual top read. The frame term is
multiplied by the older defect size, preserving the Newton weight. -/
theorem retained_pair_loss_powers {K C E e q : ℝ} (hK : 2 ≤ K) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (he : 0 ≤ e) (hq : 0 ≤ q) (hC' : C ≤ K^12*q) :
    newtonTopColumnDiffCost K C ≤ K^21*q ∧
      newtonShiftedReadDiffCost K C E (e/2) ≤ K^16*(E+e*q) := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hK2 : K^2 ≤ K^3 := pow_le_pow_right₀ hK₁ (by decide)
  have hK4 : K^2 ≤ K^4 := pow_le_pow_right₀ hK₁ (by decide)
  have h1 : 1+K ≤ 2*K := by linarith
  have h2 : 1+K^2 ≤ 2*K^2 := by nlinarith
  have h3 : 1+3*K^2 ≤ 4*K^2 := by nlinarith
  have h4 : 1+2*K ≤ 3*K := by linarith
  have h5 : (1+K)^2 ≤ (2*K)^2 := by gcongr
  have hc₁ : (1+K)^2*(1+3*K^2) ≤ (2*K)^2*(4*K^2) :=
    mul_le_mul h5 h3 (by positivity) (by positivity)
  have hc₂ : (1+2*K)*(1+K^2)*K ≤ (3*K)*(2*K^2)*K :=
    mul_le_mul_of_nonneg_right (mul_le_mul h4 h2 (by positivity) (by positivity)) hK₀
  have hTop : newtonTopColumnDiffCost K C ≤ 22*K^4*C := by
    unfold newtonTopColumnDiffCost newtonReadDiffCost
    linarith [mul_le_mul_of_nonneg_right hc₁ hC,mul_le_mul_of_nonneg_right hc₂ hC,
      show (1+K)^2*((1+K^2)*C+2*K*C*K)+(1+2*K)*C*((1+K^2)*K) =
        ((1+K)^2*(1+3*K^2))*C+((1+2*K)*(1+K^2)*K)*C by ring,
      show (2*K)^2*(4*K^2)*C+(3*K)*(2*K^2)*K*C=22*K^4*C by ring]
  have hS : newtonShiftedReadDiffCost K C E (e/2) ≤ 4*K^3*E+3*K^2*C*e := by
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hE
    have hb : (1+K)*(2*K)+(1+K^2) ≤ 6*K^2 := by
      have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*K by positivity)
      linarith [show 2*K*(2*K)=4*K^2 by ring]
    have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*(e/2) by positivity)
    unfold newtonShiftedReadDiffCost newtonReadDiffCost
    linarith [show (1+K)*((1+K^2)*E+2*K*C*(e/2))+C*((1+K^2)*(e/2)) =
      (1+K)*(1+K^2)*E+((1+K)*(2*K)+(1+K^2))*(C*(e/2)) by ring,
      show 2*K*(2*K^2)*E=4*K^3*E by ring,show 6*K^2*(C*(e/2))=3*K^2*C*e by ring]
  have h22 : (22:ℝ) ≤ K^5 := (by norm_num : (22:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) hK _)
  have h4K : (4:ℝ) ≤ K^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hK _)
  have hpow : K^5 ≤ K^16 := pow_le_pow_right₀ hK₁ (by decide)
  constructor
  · calc
      _ ≤ 22*K^4*C := hTop
      _ ≤ 22*K^4*(K^12*q) := mul_le_mul_of_nonneg_left hC' (by positivity)
      _ = (22*K^16)*q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h22 (pow_nonneg hK₀ 16)).trans_eq (by ring)) hq
  · have hA : 4*K^3*E ≤ K^16*E :=
      mul_le_mul_of_nonneg_right
        (((mul_le_mul_of_nonneg_right h4K (pow_nonneg hK₀ 3)).trans_eq (by ring)).trans hpow) hE
    have hB : 3*K^2*C*e ≤ K^16*(e*q) := by
      calc
        _ ≤ 3*K^2*(K^12*q)*e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by positivity)) he
        _ = (3*K^14)*(e*q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 4).trans h4K)
            (pow_nonneg hK₀ 14)).trans_eq (by ring)) (mul_nonneg he hq)
    exact (hS.trans (add_le_add hA hB)).trans_eq (by ring)

set_option maxHeartbeats 1350000 in
/-- The actual narrowed top coefficients and residues fit common
powers of the geometric loss. In particular the inhomogeneous
part depends on the mixed residual plus the older residual
times the phase and state separation. -/
theorem literal_stage_retained_pair_powers
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D E t u r K : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t < newtonFiveWork s w i 0) (hu : u < t)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hResidual : NewtonLiteralPairResidual X Y E) (hE : 0 ≤ E) (h₂ : 0 ≤ e₂)
    (hK : 2 ≤ K)
    (hTX : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) X.path.k) ≤ K)
    (hTY : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) Y.path.k) ≤ K)
    (hLX : ‖X.old.scaleLog.val‖ ≤ 1/16) (hLY : ‖Y.old.scaleLog.val‖ ≤ 1/16)
    (c : fourierStrip t → NewtonParameterizedState)
    (hBall : ∀ z, closedBall (c z) r ⊆ A.tube)
    (hSecond : ∀ z x, x ∈ closedBall (c z) r → ‖A.second x‖ ≤ K)
    (hFirst : ∀ z : fourierStrip t, ‖A.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K)
    (hAt : 1/((newtonFiveWork s w i 0-t)/2) ≤ K) (hTu : 1/((t-u)/2) ≤ K)
    (hX : ∀ z, newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r) :
    let r := newtonRestrict (hu.trans ht).le
    let B := X.old.coefficients.map r
    let B' := Y.old.coefficients.map r
    let d := D+|α-β|
    NewtonColumnsBound (retainedTopDifference B B') (K^21*d) ∧
      ‖(r X.old.input.fastDiagonal-r Y.old.input.fastDiagonal).val‖ ≤ K^21*d ∧
      NewtonResidualsBound (retainedTopDifference B B') (K^16*(E+e₂*d)) ∧
      ‖(B.heightRhs-B'.heightRhs).val‖ ≤ E := by
  let C := newtonFramePairWidthCost K D α β (newtonFiveWork s w i 0) t u
  have hD := dist_nonneg.trans hPair
  have hd : 0 ≤ D+|α-β| := by positivity
  have hc : 0 ≤ C := by
    have hk : 0 ≤ K := by linarith
    have hAt' := half_pos (sub_pos.mpr ht)
    have hTu' := half_pos (sub_pos.mpr hu)
    have hAu : 0 < (newtonFiveWork s w i 0-u)/2 := half_pos (sub_pos.mpr (hu.trans ht))
    unfold C newtonFramePairWidthCost newtonRawPairWidthCost
    positivity
  have hp := newtonFramePairWidthCost_power (α:=α) (β:=β) hK hD ht hu hAt hTu
  have ⟨hCol,hRhs⟩ := retained_pair_loss_powers hK hc hE h₂ hd hp
  have ⟨hB,hΛ,hf,hg⟩ := literal_stage_retained_pair_inputs X Y ht hu hPair hResidual hE h₂ hK
    hTX hTY hLX hLY c hBall hSecond hFirst hX hY
  exact ⟨⟨hB.U.trans hCol,hB.T.trans hCol,hB.D.trans hCol,hB.fm.trans hCol,hB.fv.trans hCol,
      hB.sm.trans hCol,hB.sv.trans hCol,hB.tm.trans hCol,hB.tv.trans hCol⟩,hΛ.trans hCol,
    ⟨hf.fast.trans hRhs,hf.slow.trans hRhs,hf.tangent.trans hRhs⟩,hg⟩

#print axioms newtonFramePairWidthCost_power
#print axioms retained_pair_loss_powers
#print axioms literal_stage_retained_pair_powers

end
end CoupledNewtonData
end BasinCrisis
