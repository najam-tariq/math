import NT.DynamicalSystems.BasinCrisis.NewtonRefinedCorrectionTransport
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogPairBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- Norms and variation of the three unshifted frame factors that
turn solved coordinates into a physical correction. -/
structure NewtonPhysicalFramePair {t α β K d : ℝ}
    (I : NewtonAmbientLogInputs t t α) (J : NewtonAmbientLogInputs t t β) : Prop where
  newTangent : newtonVectorSup I.tangentWide ≤ K
  oldTangent : newtonVectorSup J.tangentWide ≤ K
  newTilt : ‖I.PWide.val‖ ≤ K
  oldTilt : ‖J.PWide.val‖ ≤ K
  newScale : ‖I.scaleWide.val‖ ≤ K
  oldScale : ‖J.scaleWide.val‖ ≤ K
  tangentDiff : newtonVectorSup (I.tangentWide-J.tangentWide) ≤ K^12*d
  tiltDiff : ‖(I.PWide-J.PWide).val‖ ≤ K^12*d
  scaleDiff : ‖(I.scaleWide-J.scaleWide).val‖ ≤ K^12*d

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3600 in
/-- The actual unshifted phase tangent, slow slope and exponential
scale obey mixed frame bounds on any inner comparison strip. -/
theorem literal_stage_physical_frames_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e f D r ρ a C K m t : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e hw i) (Y : NewtonLiteralStage A s w β L f hw i)
    (hm : m < newtonFiveWork s w i 0) (ht : t < m) (ha : m ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCk : C ≤ K) (hK : 2 ≤ K)
    (hsm : 1/((newtonFiveWork s w i 0-m)/2) ≤ K) (hmt : 1/((m-t)/2) ≤ K) :
    let hT := (ht.trans hm).le
    NewtonPhysicalFramePair (K:=K) (d:=D+|α-β|) (X.old.logInputs hT hT) (Y.old.logInputs hT hT) := by
  intro hT
  let I := X.old.logInputs hT hT
  let J := Y.old.logInputs hT hT
  let q := newtonMeasuredActive_lt s hw i
  let d := D+|α-β|
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := add_nonneg hD (abs_nonneg _)
  have hK₁ : 1 ≤ K := by linarith
  have hTX := (stage_tangent_size_of_seed_radius X hXseed).trans (show 1+ρ ≤ K by linarith)
  have hTY := (stage_tangent_size_of_seed_radius Y hYseed).trans (show 1+ρ ≤ K by linarith)
  have hLX := (newtonActiveSample_seed_bounds q X.path.k X.old.scaleLog X.path.μ X.path.ν α hXseed).2.2.1.trans hρ
  have hLY := (newtonActiveSample_seed_bounds q Y.path.k Y.old.scaleLog Y.path.μ Y.path.ν β hYseed).2.2.1.trans hρ
  obtain ⟨hBall,h₁,h₂,_,hX,hY,_⟩ := literal_stage_pair_seed_ball_data X Y hm.le ha hPair hYseed hRoom jets
  have hSecond (z : fourierStrip m) (x : NewtonParameterizedState)
      (hx : x ∈ closedBall (newtonSeedInput β z) r) := (h₂ z x hx).trans hCk
  have hFirst (z : fourierStrip m) := (h₁ z _ (hY z)).trans hCk
  obtain ⟨read,_,_⟩ := literal_stage_frame_comparison X Y hm ht hPair hK hTX hTY hLX hLY
    (fun z => newtonSeedInput β z) hBall hSecond hFirst hX hY
  have hCost := newtonFramePairWidthCost_power (α:=α) (β:=β) hK hD hm ht hsm hmt
  have hScaleX : ‖I.scaleWide.val‖ ≤ K :=
    (newtonRestrict_val_norm_le hT (newtonAnalyticExp X.old.scaleLog)).trans
      ((newton_exp_small_log_norm X.old.scaleLog hLX).trans hK)
  have hScaleY : ‖J.scaleWide.val‖ ≤ K :=
    (newtonRestrict_val_norm_le hT (newtonAnalyticExp Y.old.scaleLog)).trans
      ((newton_exp_small_log_norm Y.old.scaleLog hLY).trans hK)
  have hTanX : newtonVectorSup I.tangentWide ≤ K :=
    (newtonVectorSup_restrict_le hT (newtonLiftTangent q X.path.k)).trans hTX
  have hTanY : newtonVectorSup J.tangentWide ≤ K :=
    (newtonVectorSup_restrict_le hT (newtonLiftTangent q Y.path.k)).trans hTY
  change NewtonPhysicalFramePair (K:=K) (d:=d) I J
  refine ⟨hTanX,hTanY,read.tiltNew,read.tiltOld,hScaleX,hScaleY,?_,read.tiltDiff.trans hCost,?_⟩
  · change newtonVectorSup (newtonAnalyticVectorRestrict hT (newtonLiftTangent q X.path.k)-
      newtonAnalyticVectorRestrict hT (newtonLiftTangent q Y.path.k)) ≤ _
    rw [← newtonAnalyticVectorRestrict_sub]
    apply (newtonVectorSup_restrict_le _ _).trans ((literal_centered_pair_tangent X Y hPair).trans _)
    exact (le_add_of_nonneg_right (abs_nonneg (α-β)) : D ≤ d).trans
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (show 0 ≤ (12:ℕ) by decide)) hd)
  · change ‖(newtonRestrict hT (newtonAnalyticExp X.old.scaleLog)-
      newtonRestrict hT (newtonAnalyticExp Y.old.scaleLog)).val‖ ≤ _
    rw [← newtonAnalyticExp_restrict,← newtonAnalyticExp_restrict]
    exact read.scaleDiff.trans hCost

set_option maxHeartbeats 680000 in
set_option maxRecDepth 2400 in
/-- Apply the frame comparison to two different solved directions.
The mixed term uses the size of the older direction. -/
theorem NewtonPhysicalFramePair.physical_comparison {t α β K d E f : ℝ}
    {I : NewtonAmbientLogInputs t t α} {J : NewtonAmbientLogInputs t t β}
    (B : NewtonPhysicalFramePair (K:=K) (d:=d) I J)
    (p q : NewtonDirections (NewtonAnalytic t)) (hK : 2 ≤ K)
    (hd : 0 ≤ d) (hE : 0 ≤ E) (hf : 0 ≤ f)
    (hOld : newtonDirectionSize q ≤ K^46*f)
    (hDir : newtonDirectionSize (p-q) ≤ K^130*(E+f*d)) :
    newtonPhysicalVariationSize (I.phys p-J.phys q) ≤ K^134*(E+f*d) := by
  let W := E+f*d
  have hW : 0 ≤ W := add_nonneg hE (mul_nonneg hf hd)
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have h₁ : 1+K+K^2 ≤ 2*K^2 := by nlinarith [sq_nonneg (K-2)]
  have h₂ : 1+2*K ≤ 3*K := by linarith
  have h₃ : (3:ℝ) ≤ K^2 := by nlinarith
  have hp₁ : (1+K+K^2)*(K^130*W) ≤ K^133*W := by
    calc
      _ ≤ (2*K^2)*(K^130*W) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ (K*K^2)*(K^130*W) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
      _ = _ := by ring
  have hp₂ : (1+2*K)*(K^12*d)*(K^46*f) ≤ K^133*W := by
    calc
      _ ≤ (3*K)*(K^12*d)*(K^46*f) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)
      _ = (3*K^59)*(f*d) := by ring
      _ ≤ (K^2*K^59)*W := mul_le_mul
        (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hK₀ _))
        (le_add_of_nonneg_left hE) (mul_nonneg hf hd) (by positivity)
      _ = K^61*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hW
  have hp₃ : K^133*W+K^133*W ≤ K^134*W := by
    calc
      _ = 2*(K^133*W) := by ring
      _ ≤ K*(K^133*W) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 133) hW)
      _ = _ := by ring
  have hRaw := newton_physical_direction_variation I.tangentWide J.tangentWide I.PWide J.PWide
    I.scaleWide J.scaleWide p q hK₁ B.newTangent B.newTilt B.newScale B.oldScale
    B.tangentDiff B.tiltDiff B.scaleDiff hOld hDir
  exact hRaw.trans ((add_le_add hp₁ hp₂).trans hp₃)

#print axioms literal_stage_physical_frames_from_seed_tube
#print axioms NewtonPhysicalFramePair.physical_comparison

end
end CoupledNewtonData
end BasinCrisis
