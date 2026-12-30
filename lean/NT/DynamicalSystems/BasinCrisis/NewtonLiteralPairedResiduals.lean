import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalScaleCosts
import NT.DynamicalSystems.BasinCrisis.NewtonActualNextConjugacy

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Metric
noncomputable section

variable {R s α T U δ ε ρ K E r : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
/-- Both next-strip residuals for the same physical correction.
The logarithmic residual uses the newly sampled slow graph of the
corrected path and the corrected scale, not a predicted multiplier. -/
theorem literal_pair_next_residuals (X : NewtonOldState I h α) (hI : I.Real)
    (hT : T ≤ s) (hUT : U < T)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (I' : NewtonAdmissiblePath T) (hA : I'.ambient = I.ambient)
    (hk : I'.k = X.correctedDisplacement hT p)
    (hμ' : I'.μ = I.μ+p.2.2.2.1) (hν' : I'.ν = I.ν+p.2.2.2.2)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I' hUT α).tangent.1.val z‖)
    (hn : NearStripNormal U ((newtonSampledColumns I' hUT α).normal hy).stripValues X.L)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hp : newtonDirectionSize p ≤ K^46*E)
    (hGap : 1/((T-U)/2) ≤ K) (hOldGap : 1/((R-U)/2) ≤ K)
    (hRoom : K^49*E ≤ r) (hρ : K^49*E ≤ 1)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E)
    (hOldScale : ∀ z : fourierStrip s, ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E)
    (hRows : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p)
    (hrow : let J := X.logInputs hT (hUT.le.trans hT)
      newtonCohomology U α η + J.response hUT p =
        -newtonSampleScaleDefect J.F (newtonRestrict (hUT.le.trans hT) X.scaleLog))
    (hBall : ∀ z : fourierStrip U, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube)
    (hD : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r → ‖I.ambient.first v‖ ≤ K)
    (hJ : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r → ‖I.ambient.second v‖ ≤ K)
    (hLip : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r →
      ‖I.ambient.second v-I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        K*‖v-newtonLiftPath I.k I.μ I.ν z‖) :
    (∀ z : fourierStrip U, ‖newtonLiteralConjugacyDefect I'.ambient I'.k I'.μ I'.ν α z‖ ≤ K^114*E^2) ∧
    ‖(newtonSampleScaleDefect ((newtonSampledColumns I' hUT α).solveSlowFrame α hy X.large hn)
        (X.correctedScaleLog (hUT.le.trans hT) η)).val‖ ≤ K^114*E^2 := by
  have hK₀ : 0 ≤ K := by linarith
  have hr : 0 ≤ r := (mul_nonneg (pow_nonneg hK₀ 49) hE).trans hRoom
  have hDlip (z : fourierStrip U) v (hv : v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r) :
      ‖I.ambient.first v-I.ambient.first (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        K*‖v-newtonLiftPath I.k I.μ I.ν z‖ :=
    I.ambient.first_variation_on_ball (hBall z) (hJ z) (mem_closedBall_self hr) hv
  have hc := X.literal_conjugacy_next_bound hI A hlog hT hUT.le hOldGap hK hE hE₁ hK₀ le_rfl
    hRoom hDef hOldScale hBall hDlip p hp hRows
  constructor
  · intro z
    rw [hA,hk,hμ',hν']
    exact (hc.1 z).trans (budget_weight_mono hK (sq_nonneg E) (by decide))
  · obtain ⟨μ,hμ⟩ := Complex.conj_eq_iff_real.mp hI.height
    obtain ⟨ν,hν⟩ := Complex.conj_eq_iff_real.mp hI.angle
    let hU := hUT.le.trans hT
    let C := X.conjugacyDataAt hT hUT.le μ ν p
    let Y := newtonSampledColumns I' hUT α
    let J := X.logInputs hT hU
    let W := X.canonicalScaleData hT hU hUT p η Y hy hn
    let G := Y.solveSlowFrame α hy X.large hn
    let u := newtonRestrict hU X.scaleLog
    let reads := X.canonicalPhysicalScaleReads hT hUT hμ hν p η I' hA hk hμ' hν' hy hn
    have hC := X.conjugacyDataAt_reads hT hUT.le hμ hν p
    have hData := X.canonicalScaleData_frameReads hT hU hUT p η Y hy hn
    have hCost := X.canonicalPhysicalScaleCosts hT hUT hμ hν p η I' hA hk hμ' hν' hy hn
      A hlog hK hE hp hGap hRoom hBall hD (fun z => hJ z _ (mem_closedBall_self hr)) hLip
    have hRow' : newtonCohomology U α η + J.F.logBlockResponse (J.prediction hUT p) =
      -newtonSampleScaleDefect J.F u := hrow
    change ‖(newtonSampleScaleDefect G (u+η)).val‖ ≤ _
    exact actual_scale_defect_bound_of_reads (I:=C) (W:=W) (F:=J.F) (G:=G) (b:=J.prediction hUT p)
      hC hData (newtonFrameStripValues_holomorphic _ _ _) (newtonFrameStripValues_holomorphic _ _ _)
      u η rfl rfl hRow' reads hK hE hρ hCost

#print axioms literal_pair_next_residuals

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
