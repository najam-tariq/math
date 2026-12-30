import NT.DynamicalSystems.BasinCrisis.NewtonConstructedResidualRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalActiveStep
import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Metric
noncomputable section

variable {R s α δ ε ρ T t K E r M : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

set_option maxHeartbeats 1600000 in
/-- Construct the conjugacy Taylor inputs on the narrower residual
strip. The corrected path uses the literal wider correction, and the
old analytic defect and ambient derivative are those of the original
map. -/
theorem literal_conjugacy_next_bound (X : NewtonOldState I h α) (hI : I.Real)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hT : T ≤ s) (ht : t ≤ T) (hGap : 1/((R-t)/2) ≤ K)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hM : 0 ≤ M) (hMK : M ≤ K)
    (hRoom : K^49*E ≤ r)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E)
    (hScale : ∀ z : fourierStrip s, ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E)
    (hBall : ∀ z : fourierStrip t, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube)
    (hLip : ∀ (z : fourierStrip t) u, u ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r →
      ‖I.ambient.first u-I.ambient.first (newtonLiftPath I.k I.μ I.ν z)‖ ≤
        M*‖u-newtonLiftPath I.k I.μ I.ν z‖)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E)
    (hRows : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p) :
    (∀ z : fourierStrip t, ‖newtonLiteralConjugacyDefect I.ambient (X.correctedDisplacement hT p)
      (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2) α z‖ ≤ K^101*E^2) ∧
    ∀ z : fourierStrip t, ‖newtonLiftEmbedding (X.correctedDisplacement hT p) z-newtonLiftEmbedding I.k z‖ ≤ K^49*E := by
  obtain ⟨μ,hμ⟩ := Complex.conj_eq_iff_real.mp hI.height
  obtain ⟨ν,hν⟩ := Complex.conj_eq_iff_real.mp hI.angle
  let J := X.conjugacyDataAt hT ht μ ν p
  let ψ := stripInclusion (ht.trans hT)
  have hRead := X.conjugacyDataAt_reads hT ht hμ hν p
  have hFrameNear := X.literal_frame_near A hlog
  have hold (z : ℂ) : J.bareOld z = newtonLiftPath I.k I.μ I.ν z := by
    change (newtonLiftEmbedding I.k z,(μ:ℂ),(ν:ℂ)) = _
    rw [hμ,hν]
    rfl
  have hOldDef (z : ℂ) : J.oldDefect z = newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z := by
    unfold NewtonConjugacyData.oldDefect
    rw [hold]
    rfl
  have hNewDef (z : ℂ) : J.newDefect z =
      newtonLiteralConjugacyDefect I.ambient (X.correctedDisplacement hT p)
        (I.μ+p.2.2.2.1) (I.ν+p.2.2.2.2) α z := by
    change I.ambient.G (newtonLiftPath (X.correctedDisplacement hT p)
      ((μ:ℂ)+p.2.2.2.1) ((ν:ℂ)+p.2.2.2.2) z) - newtonLiftEmbedding (X.correctedDisplacement hT p) (z+(α:ℂ)) = _
    rw [← hμ,← hν]
    rfl
  have hScaleJ (z : fourierStrip t) : ‖J.oldScaleDefect z‖ ≤ E := by
    have he : J.oldMultiplier z = X.slowFrame.nSlow.val (ψ z) := (X.oldMultiplier_eval (ψ z)).symm
    unfold NewtonConjugacyData.oldScaleDefect
    rw [he]
    exact hScale (ψ z)
  have hFrame (z : fourierStrip t) (v : NewtonFrameVec) : ‖J.currentFrame z v‖ ≤ K*‖v‖ := by
    let w := stripTranslation s (-α) (ψ z)
    have hT₁ := (hFrameNear.tangent w).trans A.radius_small
    have hP₁ := (hFrameNear.tilt (ψ z)).trans A.radius_small
    have hh₁ := (hFrameNear.scaleLog (ψ z)).trans A.radius_small
    have hb := newtonCoupledFrame_forward_small (X.samples.tangent_ne w) hT₁ hP₁ hh₁ v
    exact hb.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hCost : NewtonConjugacyCosts J R K E r M := by
    refine ⟨lt_of_le_of_lt (ht.trans hT) h,hGap,?_,?_,hScaleJ,hFrame,hRoom,?_,?_,hMK⟩
    · change DifferentiableOn ℂ J.oldDefect (fourierStrip R)
      rw [funext hOldDef]
      exact (newtonLiteralConjugacyDefect_data I.ambient I.k I.μ I.ν α I.inTube hDef).analytic
    · intro z hz
      rw [hOldDef]
      exact hDef z hz
    · intro z u hu
      have hb := hBall z
      rw [← hold z] at hb
      exact (I.ambient.analytic u (hb hu)).differentiableAt.hasFDerivAt
    · intro z u hu
      change ‖I.ambient.first u-I.ambient.first (J.bareOld z)‖ ≤ _
      rw [hold z] at hu ⊢
      exact hLip z u hu
  have hsize : newtonDirectionSize J.p ≤ K^46*E := (newtonDirectionRestrict_size ht p).trans hp
  obtain ⟨hConj,hChange⟩ := newton_uniform_actual_conjugacy J hRead hCost hK hE hE₁ hM hsize
    (X.conjugacyDataAt_top hT ht μ ν hRows)
  exact ⟨fun z => hNewDef z ▸ hConj z,hChange⟩

#print axioms literal_conjugacy_next_bound

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
