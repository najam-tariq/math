import NT.DynamicalSystems.BasinCrisis.NewtonScaleNormalPowers
import NT.DynamicalSystems.BasinCrisis.NewtonMultiplierPredictionMixedBound

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3200 in
private theorem scale_predicted_normal_mixed {s α β K e d g : ℝ} (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    (hK : 2 ≤ K) (he : 0 ≤ e) (hd : 0 ≤ d) (hg : 0 ≤ g) (hed : e*d ≤ g)
    (hX : MovingFrameBound W.X K) (hY : MovingFrameBound Z.X K)
    (hF : MovingFrameBound (W.X.delta Z.X) (K^12*d))
    (hP : MovingFrameBound Z.H (K^50*e)) (hΔ : MovingFrameBound (W.H.delta Z.H) (K^136*g)) :
    NormalBlockBound (W.predictedNormal.delta Z.predictedNormal) (K^144*g) := by
  let k := framedStripReciprocal W.X W.hx
  let l := framedStripReciprocal Z.X Z.hx
  let R := K^12*d
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hR : 0 ≤ R := mul_nonneg (pow_nonneg hK₀ _) hd
  have hW₀ : 0 ≤ K^50*e := mul_nonneg (pow_nonneg hK₀ _) he
  have hG₀ : 0 ≤ K^136*g := mul_nonneg (pow_nonneg hK₀ _) hg
  have hL : ‖k-l‖ ≤ 4*R :=
    (stripReciprocal_diff_le_four W.X.tangent.1 Z.X.tangent.1 W.hx Z.hx).trans
      (mul_le_mul_of_nonneg_left hF.tangent.1 (by norm_num))
  have h := framed_normal_variation_difference ((framedStripReciprocal_bound W.X W.hx).trans hK)
    ((framedStripReciprocal_bound Z.X Z.hx).trans hK) hL hX hY
    (movingFrameBound_mono hF (show R ≤ 4*R by linarith)) hP hΔ
  have hQ : 1+K^2 ≤ 2*K^2 := by nlinarith
  have hQ2 : (1+K^2)^2 ≤ 4*K^4 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+K^2) hQ 2).trans_eq (by ring)
  have h4 : (4:ℝ) ≤ K^2 := by nlinarith
  have h32 : (32:ℝ) ≤ K^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 5
    norm_num at h
    exact h
  have a₁ : (1+K^2)^2*(K^136*g) ≤ K^143*g := by
    calc
      _ ≤ (4*K^4)*(K^136*g) := mul_le_mul_of_nonneg_right hQ2 hG₀
      _ = (4*K^140)*g := by ring
      _ ≤ (K^2*K^140)*g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (pow_nonneg hK₀ _)) hg
      _ = K^142*g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hg
  have a₂ : 4*K*(1+K^2)*(4*R)*(K^50*e) ≤ K^143*g := by
    calc
      _ ≤ 4*K*(2*K^2)*(4*R)*(K^50*e) := by gcongr
      _ = (32*K^65)*(e*d) := by unfold R; ring
      _ ≤ (K^5*K^65)*g := mul_le_mul (mul_le_mul_of_nonneg_right h32 (pow_nonneg hK₀ _)) hed
        (mul_nonneg he hd) (by positivity)
      _ = K^70*g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hg
  apply normalBlockBound_mono h
  calc
    _ ≤ 2*(K^143*g) := by linarith only [a₁,a₂]
    _ ≤ K*(K^143*g) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 143) hg)
    _ = _ := by ring

/-- Bounds needed by the slow multiplier comparison on the original
residual strip. Exact block increments and errors are preserved in
the saved samples. -/
structure NewtonScaleNormalPair {U α β K e d g : ℝ}
    (F G : NewtonSlowOperatorFrame U α) (F' G' : NewtonSlowOperatorFrame U β)
    (H H' : NewtonBlockIncrement U) : Prop where
  oldNorm : NewtonNormalDifferenceBound F.N F'.N (K^20*d)
  newNorm : NewtonNormalDifferenceBound G.N G'.N (K^145*(d+g))
  inc₁ : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) (K^56*e)
  inc₂ : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) (K^56*e)
  incDiff : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) (K^253*g)
  oldErr : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G'-H')) (K^110*e^2)
  errDiff : NormalBlockBound (newtonIncrementBlock ((slowExactIncrement F G-H)-(slowExactIncrement F' G'-H')))
    (K^252*(e*g))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
/-- Recover the exact normal increments and prediction error from the
raw ambient and predicted columns, with one shared inverse-gap budget. -/
theorem scale_normal_pair_from_columns
    {s α β K e d g : ℝ} (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    {F G : NewtonSlowOperatorFrame s α} {F' G' : NewtonSlowOperatorFrame s β}
    {H H' : NewtonBlockIncrement s}
    (hr : NewtonScaleFrameReads W F G H) (hr' : NewtonScaleFrameReads Z F' G' H')
    (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1) (hd : 0 ≤ d) (hg : 0 ≤ g) (hed : e*d ≤ g)
    (hs : K^51*e ≤ 1)
    (hX : MovingFrameBound W.X K) (hX' : MovingFrameBound Z.X K)
    (hT : ‖W.X.tangent.2.1‖ ≤ 1 ∧ ‖W.X.tangent.2.2‖ ≤ 1)
    (hT' : ‖Z.X.tangent.2.1‖ ≤ 1 ∧ ‖Z.X.tangent.2.2‖ ≤ 1)
    (hB : MovingFrameBound (W.X.delta Z.X) (K^12*d))
    (hP : MovingFrameBound W.H (K^50*e)) (hP' : MovingFrameBound Z.H (K^50*e))
    (hΔ : MovingFrameBound (W.H.delta Z.H) (K^136*g))
    (hA : MovingFrameBound W.ambientColumnError (K*(K^49*e)^2))
    (hA' : MovingFrameBound Z.ambientColumnError (K*(K^49*e)^2))
    (hΔA : MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError)
      (K*(K^49*e)*(K^134*g)+K*(K^49*e)^2*d)) :
    NewtonScaleNormalPair (K:=K) (e:=e) (d:=d) (g:=g) F G F' G' H H' := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  obtain ⟨hI,hI',hNew,hNF,hY,hY',hErrA⟩ :=
    scale_actual_column_budgets W Z hK he he₁ hd hg hed hs hX hX' hB hP hP' hΔ hA hA' hΔA
  obtain ⟨hd₁,_⟩ := scale_normal_absolute W hK he hY hX hT hI hA
  obtain ⟨hd₂,he₂⟩ := scale_normal_absolute Z hK he hY' hX' hT' hI' hA'
  have hPred := scale_predicted_normal_mixed W Z hK he hd hg hed hX hX' hB hP' hΔ
  have hE := scale_normal_error_mixed_power W Z hK he he₁ hed hd hg hX hX' hB hNF hI hI' hNew hA' hErrA
  have hPower : (1+2*(2*K))^2 ≤ K^8 := by
    have h₅ : (25:ℝ) ≤ K^6 := by
      have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 6
      norm_num at q
      linarith only [q]
    calc
      _ ≤ (5*K)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 25*K^2 := by ring
      _ ≤ K^6*K^2 := mul_le_mul_of_nonneg_right h₅ (sq_nonneg K)
      _ = _ := by ring
  have hPower' : (1+2*K)^2 ≤ K^8 := (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hPower
  have hOld := normalBlockBound_mono (framed_normal_pair_bound W.hx Z.hx hX hX' hB)
    ((mul_le_mul_of_nonneg_right hPower' (mul_nonneg (pow_nonneg hK₀ 12) hd)).trans_eq
      (show K^8*(K^12*d)=K^20*d by ring))
  have hNewPair := normalBlockBound_mono (framed_normal_pair_bound W.hy Z.hy hY hY' hNF)
    ((mul_le_mul_of_nonneg_right hPower (mul_nonneg (pow_nonneg hK₀ 137) (add_nonneg hd hg))).trans_eq
      (show K^8*(K^137*(d+g))=K^145*(d+g) by ring))
  have hPred' : NormalBlockBound (newtonIncrementBlock (H-H')) (K^144*g) := by
    rw [newtonIncrementBlock_sub,← hr.predicted,← hr'.predicted]
    exact hPred
  have hInc := actual_normal_increment_mixed_of_prediction hr hr' hPred' hE
  have hIcap : K^144*g+K^252*(e*g) ≤ K^253*g := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (show 144 ≤ 252 by decide)) hg
    have h₂ := mul_le_mul_of_nonneg_left
      (show e*g ≤ g by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁ hg) (pow_nonneg hK₀ 252)
    calc
      _ ≤ 2*(K^252*g) := by linarith only [h₁,h₂]
      _ ≤ K*(K^252*g) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 252) hg)
      _ = _ := by ring
  change NormalBlockBound (W.oldNormal.delta Z.oldNormal) _ at hOld
  change NormalBlockBound (W.newNormal.delta Z.newNormal) _ at hNewPair
  rw [hr.oldBlock,hr'.oldBlock] at hOld
  rw [hr.newBlock,hr'.newBlock] at hNewPair
  rw [hr.newBlock,hr.oldBlock] at hd₁
  rw [hr'.newBlock,hr'.oldBlock] at hd₂
  rw [hr'.normalPredictionError_eq] at he₂
  rw [hr.normalPredictionError_eq,hr'.normalPredictionError_eq,← newtonIncrementBlock_sub] at hE
  exact ⟨⟨hOld.lam,hOld.b,hOld.c,hOld.a⟩,⟨hNewPair.lam,hNewPair.b,hNewPair.c,hNewPair.a⟩,
    hd₁,hd₂,normalBlockBound_mono hInc hIcap,he₂,hE⟩

#print axioms scale_normal_pair_from_columns

end
end CoupledNewtonData
end BasinCrisis
