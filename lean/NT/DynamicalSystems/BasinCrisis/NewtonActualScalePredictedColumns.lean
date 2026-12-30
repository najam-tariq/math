import NT.DynamicalSystems.BasinCrisis.NewtonScalePredictionRefined

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

set_option maxHeartbeats 1850000 in
set_option maxRecDepth 4200 in
/-- The two saved projected Hessian columns have an absolute bound
and a mixed difference bound on the actual residual strip. The
physical corrections enter on the refined direction strip. -/
theorem literal_witnessed_scale_hessian_pair
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K t : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hU : newtonFiveWork s w i 4 < t)
    (ha : newtonFiveWork s w i 0 ≤ a) (hPair : literalCenteredPairSize X Y ≤ D)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β| ≤ r) (jets : NewtonUniformSeedJets A a β r C)
    (hCK : 25*C ≤ K) (hK : 2 ≤ K) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hX : newtonPhysicalVariationSize (P.refinedPhysical ht) ≤ K^49*e)
    (hY : newtonPhysicalVariationSize (Q.refinedPhysical ht) ≤ K^49*e)
    (hDiff : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ K^134*(E+e*(D+|α-β|))) :
    let g := E+e*(D+|α-β|)
    let a := P.residualLog.deltaFast P.residualWidth P.p
    let b := P.residualLog.deltaSlow P.residualWidth P.p
    let c := Q.residualLog.deltaFast Q.residualWidth Q.p
    let d := Q.residualLog.deltaSlow Q.residualWidth Q.p
    (newtonVectorSup a ≤ K^50*e ∧ newtonVectorSup b ≤ K^50*e) ∧
      (newtonVectorSup c ≤ K^50*e ∧ newtonVectorSup d ≤ K^50*e) ∧
      newtonVectorSup (a-c) ≤ K^136*g ∧ newtonVectorSup (b-d) ≤ K^136*g := by
  intro g a' b' c' d'
  let U := newtonFiveWork s w i 4
  let d := D+|α-β|
  let hT := ht.trans P.directionWidth
  let hS := hU.le.trans hT
  let r₀ (z : fourierStrip U) := newtonSeedInput β z
  let p := newtonDirectionRestrict ht P.p
  let q := newtonDirectionRestrict ht Q.p
  have hC := jets.bound_nonneg
  have hCk : C ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hd : 0 ≤ d := add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)
  have hg : 0 ≤ g := add_nonneg hE (mul_nonneg he hd)
  have heM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg hK₀ 49) he
  obtain ⟨hBall,_,hSecond,hEntries,hBaseX,hBaseY,hDist⟩ :=
    literal_stage_pair_seed_ball_data X Y hS (hS.trans ha) hPair hYseed hRoom jets
  have hYvar := Y.old.predicted_normal_columns_size hT hU q hC heM
    (fun z => by rw [Y.map_eq]; exact hSecond z _ (hBaseY z)) hY
  have hXvar := X.old.predicted_normal_columns_size hT hU p hC heM
    (fun z => by rw [X.map_eq]; exact hSecond z _ (hBaseX z)) hX
  have hDelta := X.old.predicted_normal_columns_variation Y.old hT hU (Y.map_eq.trans X.map_eq.symm)
    p q r₀ (by simpa only [X.map_eq] using hBall) hC hC hd
    (by simpa only [X.map_eq] using hSecond) (by simpa only [X.map_eq] using hEntries)
    hBaseX hBaseY hDist hY hDiff
  have hF : C*(K^49*e) ≤ K^50*e :=
    (mul_le_mul_of_nonneg_right hCk heM).trans_eq (by ring)
  have hDiffcap : C*(K^134*g)+25*C*d*(K^49*e) ≤ K^136*g := by
    have h₁ : C*(K^134*g) ≤ K^135*g :=
      (mul_le_mul_of_nonneg_right hCk (mul_nonneg (pow_nonneg hK₀ 134) hg)).trans_eq (by ring)
    have h₂ : 25*C*d*(K^49*e) ≤ K^135*g := by
      calc
        _ ≤ K*d*(K^49*e) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hd) heM
        _ = K^50*(e*d) := by ring
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK₁ (by decide)) (le_add_of_nonneg_left hE)
          (mul_nonneg he hd) (pow_nonneg hK₀ _)
    calc
      _ ≤ K^135*g+K^135*g := add_le_add h₁ h₂
      _ = 2*(K^135*g) := by ring
      _ ≤ K*(K^135*g) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 135) hg)
      _ = _ := by ring
  have hPR := P.scale_prediction_refined ht hU
  have hQR := Q.scale_prediction_refined ht hU
  dsimp only at hPR hQR hDelta hXvar hYvar
  have hPfast := (congrArg newtonVectorSup hPR.2.1) ▸ (hXvar.1.trans hF)
  have hPslow := (congrArg newtonVectorSup hPR.2.2.1) ▸ (hXvar.2.trans hF)
  have hQfast := (congrArg newtonVectorSup hQR.2.1) ▸ (hYvar.1.trans hF)
  have hQslow := (congrArg newtonVectorSup hQR.2.2.1) ▸ (hYvar.2.trans hF)
  have hab := congrArg₂ (fun x y : NewtonAnalyticVector U => newtonVectorSup (x-y)) hPR.2.1 hQR.2.1
  have hcd := congrArg₂ (fun x y : NewtonAnalyticVector U => newtonVectorSup (x-y)) hPR.2.2.1 hQR.2.2.1
  have hFD := le_trans hab.ge (hDelta.1.trans hDiffcap)
  have hSD := le_trans hcd.ge (hDelta.2.trans hDiffcap)
  with_reducible exact ⟨⟨hPfast,hPslow⟩,⟨hQfast,hQslow⟩,hFD,hSD⟩

#print axioms literal_witnessed_scale_hessian_pair

end
end CoupledNewtonData
end BasinCrisis
