import NT.DynamicalSystems.BasinCrisis.NewtonSameWidthHeightBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4500 in
/-- The literal witnessed old direction and scale satisfy the exact
fourth-row forcing estimate on the refined inner height strip. -/
theorem literal_witnessed_height_forcing_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C K m t v u : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hm : m < newtonFiveWork s w i 0) (hTm : newtonFiveWork s w i 2 < m)
    (ht : t < newtonFiveWork s w i 2) (hHt : newtonFiveWork s w i 4 < t)
    (hv : v < newtonFiveWork s w i 4) (hu : u < v) (ha : m ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hC : 0 ≤ C) (hCK : 25*C ≤ K)
    (hK : 2 ≤ K) (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K) (hf : 0 ≤ f) (hE : 0 ≤ E)
    (hsm : 1/((newtonFiveWork s w i 0-m)/2) ≤ K) (hmT : 1/((m-newtonFiveWork s w i 2)/2) ≤ K)
    (hTt : 1/((newtonFiveWork s w i 2-t)/2) ≤ K) (htH : 1/((t-newtonFiveWork s w i 4)/2) ≤ K)
    (hHv : 1/((newtonFiveWork s w i 4-v)/2) ≤ K) (hvu : 1/((v-u)/2) ≤ K) :
    ‖(newtonRestrict (hu.trans hv).le
      (newtonHeightDifferenceAt α β (P.residualLog.response P.residualWidth)
        (Q.residualLog.response Q.residualWidth) P.residualHeightDatum Q.residualHeightDatum Q.p Q.η
        (le_refl _))).val‖ ≤ K^84*(E+f*(D+|α-β|)) := by
  let H := newtonFiveWork s w i 4
  let d := D+|α-β|
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := by unfold d; positivity
  have hKpos : 0 ≤ K := by linarith
  have hSep : |α-β| ≤ d := le_add_of_nonneg_left hD
  have hDir : newtonDirectionSize Q.p ≤ K^46*f :=
    Q.directionSize.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hOld 46) hf)
  have hScale : ‖Q.η.val‖ ≤ K^48*f :=
    Q.scaleSize.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₀ hOld 48) hf)
  have hP0 : 0 ≤ K^46*f := mul_nonneg (pow_nonneg hKpos 46) hf
  let hT := (hTm.trans hm).le
  let hHT := hHt.trans ht
  let hH := hHT.le.trans hT
  let J := P.residualLog.response P.residualWidth
  let L' := Q.residualLog.response Q.residualWidth
  have hRawX : X.old.logInputs hT hH = P.residualLog := by
    unfold NewtonLiteralStepWitness.residualLog
    exact congrArg₂ (fun h₁ h₂ => X.old.logInputs h₁ h₂)
      (Subsingleton.elim hT P.directionWidth) (Subsingleton.elim hH (P.residualWidth.le.trans P.directionWidth))
  have hRawY : Y.old.logInputs hT hH = Q.residualLog := by
    unfold NewtonLiteralStepWitness.residualLog
    exact congrArg₂ (fun h₁ h₂ => Y.old.logInputs h₁ h₂)
      (Subsingleton.elim hT Q.directionWidth) (Subsingleton.elim hH (Q.residualWidth.le.trans Q.directionWidth))
  have hJ : (X.old.logInputs hT hH).response hHT = J := by
    exact (congrArg (fun I => I.response hHT) hRawX).trans
      (congrArg (fun h => P.residualLog.response h) (Subsingleton.elim hHT P.residualWidth))
  have hL : (Y.old.logInputs hT hH).response hHT = L' := by
    exact (congrArg (fun I => I.response hHT) hRawY).trans
      (congrArg (fun h => Q.residualLog.response h) (Subsingleton.elim hHT Q.residualWidth))
  have hLog₀ : ‖(newtonRestrict (hu.trans hv).le (J Q.p-L' Q.p)).val‖ ≤
      K^36*d*(K^46*f) := by
    let test (j l : NewtonDirections (NewtonAnalytic (newtonFiveWork s w i 2)) →ₗ[ℂ] NewtonAnalytic H) : Prop :=
      ‖(newtonRestrict (hu.trans hv).le (j Q.p-l Q.p)).val‖ ≤ K^36*d*(K^46*f)
    have h0 := literal_stage_same_direction_log_powers (P:=K^46*f) X Y hm hTm ht hHt hv hu ha
      hPair hXseed hYseed hρ hRoom jets hC hCK hK hP0
      hsm hmT hTt htH hHv hvu Q.p hDir
    have hb : test ((X.old.logInputs hT hH).response hHT) ((Y.old.logInputs hT hH).response hHT) := by
      dsimp only at h0
      dsimp only [test,hT,hHT,hH,d,H]
      with_reducible exact h0
    exact Eq.mp (congrArg₂ test hJ hL) hb
  have hPow : K^36*d*(K^46*f) = K^82*(f*d) := by ring
  have hLog' := hLog₀.trans_eq hPow
  have hData := literal_witnessed_height_data_difference P Q hResidual
  have hGap : 1/((H-u)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr hv)) (by linarith [hu])).trans hHv
  have hResult := @newton_same_width_height_forcing_powers (newtonFiveWork s w i 2) H u α β K d E f
    J L' P.residualHeightDatum Q.residualHeightDatum Q.p Q.η (hu.trans hv) 82
    hK hf hE hd hSep hGap hData hLog' hScale
  have hN : max 49 82+2 = (84:ℕ) := by decide
  rw [hN] at hResult
  dsimp only [J,L',d,H] at hResult
  with_reducible exact hResult

#print axioms literal_witnessed_height_forcing_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
