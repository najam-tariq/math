import NT.DynamicalSystems.BasinCrisis.NewtonRawAngleVariation
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalPredictedColumns

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

def newtonPhysicalVariationSize {T : ℝ} (p : NewtonPhysicalVariation T) : ℝ :=
  max (newtonVectorSup p.1) (max ‖p.2.1‖ ‖p.2.2‖)

def newtonPhysicalVariationEval {T : ℝ} (p : NewtonPhysicalVariation T) (z : fourierStrip T) :
    NewtonParameterizedState := (newtonVectorEval p.1 z,p.2.1,p.2.2)

theorem newtonPhysicalVariationSize_nonneg {T : ℝ} (p : NewtonPhysicalVariation T) :
    0 ≤ newtonPhysicalVariationSize p :=
  (newtonVectorSup_nonneg p.1).trans (le_max_left _ _)

theorem newtonPhysicalVariationEval_norm_le {T : ℝ} (p : NewtonPhysicalVariation T) (z : fourierStrip T) :
    ‖newtonPhysicalVariationEval p z‖ ≤ newtonPhysicalVariationSize p :=
  max_le_max (newtonVectorEval_norm_le p.1 z) le_rfl

private theorem hessian_eval_norm_le
    (D : NewtonParameterizedState →L[ℂ] NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (u w : NewtonParameterizedState) (hw : ‖w‖ = 1) :
    ‖D u w‖ ≤ ‖D‖*‖u‖ := by
  exact ((D u).le_opNorm w).trans (by rw [hw,mul_one]; exact D.le_opNorm u)

/-- Changing the path and physical direction in the actual Hessian
response. Its mixed term uses the size of the old direction. -/
theorem hessian_direction_variation
    (D F : NewtonParameterizedState →L[ℂ] NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (u v w : NewtonParameterizedState) (hw : ‖w‖ = 1) :
    ‖D u w-F v w‖ ≤ ‖D‖*‖u-v‖+‖D-F‖*‖v‖ := by
  rw [show D u w-F v w = D (u-v) w+(D-F) v w by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel]
  exact (norm_add_le _ _).trans
    (add_le_add (hessian_eval_norm_le D _ w hw) (hessian_eval_norm_le (D-F) v w hw))

set_option maxHeartbeats 550000 in
/-- Both literal projected normal-column predictions satisfy the mixed
estimate, using the actual old paths, physical corrections and sampled
Hessians. The common balls give the Hessian comparison without a strip
loss. -/
theorem NewtonOldState.predicted_normal_columns_variation
    {R S W T s α β r C N A Q E : ℝ}
    {I : NewtonAdmissiblePath R} {J : NewtonAdmissiblePath S} {hI : W < R} {hJ : W < S}
    (X : NewtonOldState I hI α) (Y : NewtonOldState J hJ β)
    (hT : T ≤ W) (hs : s < T) (hA : J.ambient = I.ambient)
    (p q : NewtonDirections (NewtonAnalytic T))
    (c : fourierStrip s → NewtonParameterizedState)
    (hBall : ∀ z, closedBall (c z) r ⊆ I.ambient.tube)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hA₀ : 0 ≤ A)
    (hSecond : ∀ z x, x ∈ closedBall (c z) r → ‖I.ambient.second x‖ ≤ C)
    (hEntries : ∀ z x, x ∈ closedBall (c z) r → ∀ i j,
      ‖fderiv ℂ (I.ambient.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) x‖ ≤ N)
    (hX : ∀ z, newtonLiftPath I.k I.μ I.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath J.k J.μ J.ν z ∈ closedBall (c z) r)
    (hPath : ∀ z : fourierStrip s,
      ‖newtonLiftPath I.k I.μ I.ν z-newtonLiftPath J.k J.μ J.ν z‖ ≤ A)
    (hQ : newtonPhysicalVariationSize ((Y.logInputs hT (hs.le.trans hT)).phys q) ≤ Q)
    (hE : newtonPhysicalVariationSize ((X.logInputs hT (hs.le.trans hT)).phys p-
      (Y.logInputs hT (hs.le.trans hT)).phys q) ≤ E) :
    let F := X.logInputs hT (hs.le.trans hT)
    let G := Y.logInputs hT (hs.le.trans hT)
    newtonVectorSup (F.deltaFast hs p-G.deltaFast hs q) ≤ C*E+25*N*A*Q ∧
    newtonVectorSup (F.deltaSlow hs p-G.deltaSlow hs q) ≤ C*E+25*N*A*Q := by
  let F := X.logInputs hT (hs.le.trans hT)
  let G := Y.logInputs hT (hs.le.trans hT)
  have hQ₀ := (newtonPhysicalVariationSize_nonneg _).trans hQ
  have hE₀ := (newtonPhysicalVariationSize_nonneg _).trans hE
  have hB : 0 ≤ C*E+25*N*A*Q := by positivity
  have hb (z : fourierStrip s) (w : NewtonParameterizedState) (hw : ‖w‖ = 1) :
      let x := newtonLiftPath I.k I.μ I.ν z
      let y := newtonLiftPath J.k J.μ J.ν z
      let u := newtonPhysicalVariationEval (F.phys p) (stripInclusion hs.le z)
      let v := newtonPhysicalVariationEval (G.phys q) (stripInclusion hs.le z)
      ‖I.ambient.second x u w-I.ambient.second y v w‖ ≤ C*E+25*N*A*Q := by
    dsimp only
    let x := newtonLiftPath I.k I.μ I.ν z
    let y := newtonLiftPath J.k J.μ J.ν z
    let u := newtonPhysicalVariationEval (F.phys p) (stripInclusion hs.le z)
    let v := newtonPhysicalVariationEval (G.phys q) (stripInclusion hs.le z)
    change ‖I.ambient.second x u w-I.ambient.second y v w‖ ≤ _
    have hd : ‖u-v‖ ≤ E :=
      (newtonPhysicalVariationEval_norm_le (F.phys p-G.phys q) (stripInclusion hs.le z)).trans hE
    have hv : ‖v‖ ≤ Q := (newtonPhysicalVariationEval_norm_le _ _).trans hQ
    have hh := I.ambient.hessian_variation_on_ball (hBall z) hN (hEntries z) (hY z) (hX z)
    have hh' : ‖I.ambient.second x-I.ambient.second y‖ ≤ 25*N*A :=
      hh.trans (mul_le_mul_of_nonneg_left (hPath z) (by positivity))
    exact (hessian_direction_variation _ _ _ _ w hw).trans (add_le_add
      (mul_le_mul (hSecond z x (hX z)) hd (norm_nonneg _) hC)
      (mul_le_mul hh' hv (norm_nonneg _) (by positivity)))
  constructor
  · apply newtonVectorSup_le_of_eval hB
    intro z
    change ‖newtonVectorEval (F.deltaFast hs p) z-newtonVectorEval (G.deltaFast hs q) z‖ ≤ _
    rw [(X.literal_predicted_normal_columns_actual hT hs p z).1,
      (Y.literal_predicted_normal_columns_actual hT hs q z).1,hA]
    exact hb z ambientFastDirection (newtonAmbientBasis_norm (1:Fin 5))
  · apply newtonVectorSup_le_of_eval hB
    intro z
    change ‖newtonVectorEval (F.deltaSlow hs p) z-newtonVectorEval (G.deltaSlow hs q) z‖ ≤ _
    rw [(X.literal_predicted_normal_columns_actual hT hs p z).2,
      (Y.literal_predicted_normal_columns_actual hT hs q z).2,hA]
    exact hb z ambientSlowDirection (newtonAmbientBasis_norm (2:Fin 5))

#print axioms hessian_direction_variation
#print axioms NewtonOldState.predicted_normal_columns_variation

end
end CoupledNewtonData
end BasinCrisis
