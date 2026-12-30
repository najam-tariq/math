import NT.DynamicalSystems.BasinCrisis.NewtonActualScalePredictedTangent

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3200 in
/-- The absolute and mixed budgets for the three columns of the
original saved scale prediction, in the exact frame notation of
the nonlinear multiplier estimates. -/
theorem literal_witnessed_scale_predicted_frame_pair
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K t m : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hm : m < t) (hUm : newtonFiveWork s w i 4 < m)
    (ha : newtonFiveWork s w i 0 ≤ a) (hPair : literalCenteredPairSize X Y ≤ D)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β| ≤ r) (jets : NewtonUniformSeedJets A a β r C)
    (hCK : 25*C ≤ K) (hK : 2 ≤ K) (he : 0 ≤ e) (hE : 0 ≤ E)
    (htm : 1/((t-m)/2) ≤ K) (hmU : 1/((m-newtonFiveWork s w i 4)/2) ≤ K)
    (hX : newtonPhysicalVariationSize (P.refinedPhysical ht) ≤ K^49*e)
    (hY : newtonPhysicalVariationSize (Q.refinedPhysical ht) ≤ K^49*e)
    (hDiff : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ K^134*(E+e*(D+|α-β|))) :
    MovingFrameBound P.scaleTaylorData.H (K^50*e) ∧
      MovingFrameBound Q.scaleTaylorData.H (K^50*e) ∧
      MovingFrameBound (P.scaleTaylorData.H.delta Q.scaleTaylorData.H) (K^136*(E+e*(D+|α-β|))) := by
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hSep : |α-β| ≤ D+|α-β| := le_add_of_nonneg_left hD
  have hd : 0 ≤ D+|α-β| := add_nonneg hD (abs_nonneg _)
  have hTan := literal_witnessed_scale_tangent_pair P Q ht hm hUm hK he hE hd hSep htm hmU hX hY hDiff
  have hH := literal_witnessed_scale_hessian_pair P Q ht (hUm.trans hm) ha hPair hYseed hRoom jets hCK hK he hE
    hX hY hDiff
  dsimp only at hTan hH
  have hP : MovingFrameBound P.scaleTaylorData.H (K^50*e) :=
    newtonFrameStripValues_bound hTan.1 hH.1.1 hH.1.2
  have hQ : MovingFrameBound Q.scaleTaylorData.H (K^50*e) :=
    newtonFrameStripValues_bound hTan.2.1 hH.2.1.1 hH.2.1.2
  have hPQ : MovingFrameBound (P.scaleTaylorData.H.delta Q.scaleTaylorData.H) (K^136*(E+e*(D+|α-β|))) := by
    change MovingFrameBound ((newtonFrameStripValues (P.residualLog.deltaTangent P.residualWidth P.p)
        (P.residualLog.deltaFast P.residualWidth P.p) (P.residualLog.deltaSlow P.residualWidth P.p)).delta
      (newtonFrameStripValues (Q.residualLog.deltaTangent Q.residualWidth Q.p)
        (Q.residualLog.deltaFast Q.residualWidth Q.p) (Q.residualLog.deltaSlow Q.residualWidth Q.p))) _
    rw [newtonFrameStripValues_delta]
    exact newtonFrameStripValues_bound hTan.2.2 hH.2.2.1 hH.2.2.2
  exact ⟨hP,hQ,hPQ⟩

#print axioms literal_witnessed_scale_predicted_frame_pair

end
end CoupledNewtonData
end BasinCrisis
