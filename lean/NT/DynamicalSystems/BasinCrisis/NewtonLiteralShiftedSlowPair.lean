import NT.DynamicalSystems.BasinCrisis.NewtonShiftedSlowPair

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

private theorem shifted_slow_at_read {t α β K d : ℝ}
    {B : NewtonCoefficientInput t α} {D : NewtonCoefficientInput t β}
    (hRead : NewtonReadFrameComparison B D K (K^12*d)) (hK : 2 ≤ K) (hd : 0 ≤ d)
    (hTilt : ‖B.tilt.val‖ ≤ 1/4) (hU : ‖B.logScale.val‖ ≤ 1/16) (hV : ‖D.logScale.val‖ ≤ 1/16)
    (z : fourierStrip t) :
    let F : NewtonFrameVec := (0,B.tiltShift.val z*Complex.exp (B.logShift.val z),Complex.exp (B.logShift.val z))
    let G : NewtonFrameVec := (0,D.tiltShift.val z*Complex.exp (D.logShift.val z),Complex.exp (D.logShift.val z))
    ‖F‖ ≤ K^2 ∧ ‖F-G‖ ≤ K^15*d := by
  have ht : ‖B.tiltShift.val z‖ ≤ 1/4 :=
    (B.tiltShift.val.norm_coe_le_norm z).trans ((stripShift_norm_le α _).trans hTilt)
  have hux : ‖B.logShift.val‖ ≤ 1/16 := (stripShift_norm_le α _).trans hU
  have hvx : ‖D.logShift.val‖ ≤ 1/16 := (stripShift_norm_le β _).trans hV
  have hu : ‖Complex.exp (B.logShift.val z)‖ ≤ 2 := by
    rw [← newtonAnalyticExp_eval]
    exact ((newtonAnalyticExp B.logShift).val.norm_coe_le_norm z).trans (newton_exp_small_log_norm _ hux)
  have hv : ‖Complex.exp (D.logShift.val z)‖ ≤ 2 := by
    rw [← newtonAnalyticExp_eval]
    exact ((newtonAnalyticExp D.logShift).val.norm_coe_le_norm z).trans (newton_exp_small_log_norm _ hvx)
  have hp : ‖B.tiltShift.val z-D.tiltShift.val z‖ ≤ K^12*d :=
    ((B.tiltShift-D.tiltShift).val.norm_coe_le_norm z).trans hRead.shiftedTiltDiff
  have hi := ((newtonAnalyticExp (-B.logShift)-newtonAnalyticExp (-D.logShift)).val.norm_coe_le_norm z).trans
    hRead.invScaleDiff
  change ‖(newtonAnalyticExp (-B.logShift)).val z-(newtonAnalyticExp (-D.logShift)).val z‖ ≤ _ at hi
  rw [newtonAnalyticExp_eval,newtonAnalyticExp_eval] at hi
  exact newton_shifted_slow_pair hK hd ht hu hv hp hi

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 3200 in
/-- Read the shifted slow columns of the actual installed old stages.
The forward exponentials are compared using the inverse quantities
already bounded by the exact retained reads. -/
theorem literal_stage_shifted_slow_pair_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e f D r ρ a C K m U : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e hw i) (Y : NewtonLiteralStage A s w β L f hw i)
    (hm : m < newtonFiveWork s w i 0) (ht : U < m) (ha : m ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCk : C ≤ K) (hK : 2 ≤ K)
    (hsm : 1/((newtonFiveWork s w i 0-m)/2) ≤ K) (hmt : 1/((m-U)/2) ≤ K)
    (z : fourierStrip U) :
    let hU := (ht.trans hm).le
    let B := X.old.input.restrict hU
    let B' := Y.old.input.restrict hU
    let F : NewtonFrameVec := (0,B.tiltShift.val z*Complex.exp (B.logShift.val z),Complex.exp (B.logShift.val z))
    let G : NewtonFrameVec := (0,B'.tiltShift.val z*Complex.exp (B'.logShift.val z),Complex.exp (B'.logShift.val z))
    ‖F‖ ≤ K^2 ∧ ‖F-G‖ ≤ K^15*(D+|α-β|) := by
  intro hU B B' F G
  let q := newtonMeasuredActive_lt s hw i
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ D+|α-β| := add_nonneg hD (abs_nonneg _)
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
  have hRead : NewtonReadFrameComparison B B' K (K^12*(D+|α-β|)) :=
    ⟨read.large,read.invNew,read.invOld,read.invDiff.trans hCost,
      read.tangentNew,read.tangentOld,read.tangentDiff.trans hCost,read.tiltNew,read.tiltOld,read.tiltDiff.trans hCost,
      read.shiftedTilt,read.shiftedTiltDiff.trans hCost,read.scale,read.scaleDiff.trans hCost,
      read.invScale,read.invScaleDiff.trans hCost⟩
  have hTilt : ‖B.tilt.val‖ ≤ 1/4 := (newtonRestrict_val_norm_le hU X.old.slowFrame.P).trans X.old.slowFrame.small
  have hLx : ‖B.logScale.val‖ ≤ 1/16 := (newtonRestrict_val_norm_le hU X.old.scaleLog).trans hLX
  have hLy : ‖B'.logScale.val‖ ≤ 1/16 := (newtonRestrict_val_norm_le hU Y.old.scaleLog).trans hLY
  exact shifted_slow_at_read hRead hK hd hTilt hLx hLy z

#print axioms literal_stage_shifted_slow_pair_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
