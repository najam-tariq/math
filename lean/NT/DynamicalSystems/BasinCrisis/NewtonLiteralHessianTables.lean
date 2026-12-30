import NT.DynamicalSystems.BasinCrisis.NewtonSeedHessianNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonActiveNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonActiveThirdPivot

namespace BasinCrisis

open Set Metric
noncomputable section

private theorem hessianDir_norm :
    ‖((newtonTangentUnit,0,0):NewtonParameterizedState)‖ = 1 ∧
    ‖ambientFastDirection‖ = 1 ∧ ‖ambientSlowDirection‖ = 1 ∧
    ‖((0,1,0):NewtonParameterizedState)‖ = 1 ∧ ‖((0,0,1):NewtonParameterizedState)‖ = 1 := by
  norm_num [ambientFastDirection,ambientSlowDirection,newtonTangentUnit,newtonFastUnit,newtonSlowUnit,Prod.norm_def]

namespace NewtonAdmissiblePath

variable {R s : ℝ}

theorem sampleHessian_eval (I : NewtonAdmissiblePath R) (h : s ≤ R) (w : NewtonParameterizedState)
    (z : fourierStrip s) :
    let T := I.sampleHessian h w
    let D := I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
    newtonVectorEval T.statePhase z = D (newtonTangentUnit,0,0) w ∧
    newtonVectorEval T.stateFast z = D (newtonFastUnit,0,0) w ∧
    newtonVectorEval T.stateSlow z = D (newtonSlowUnit,0,0) w ∧
    newtonVectorEval T.height z = D (0,1,0) w ∧ newtonVectorEval T.angle z = D (0,0,1) w :=
  newtonSampleHessianTable_eval I.ambient I.k I.μ I.ν I.inTube w I.secondLe (stripInclusion h z)

theorem sampleHessian_bound (I : NewtonAdmissiblePath R) (h : s ≤ R)
    (w : NewtonParameterizedState) (hw : ‖w‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ z : fourierStrip s, ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤ C) :
    NewtonAmbientColumnTableBound (I.sampleHessian h w) C := by
  have hcol (z : fourierStrip s) (v : NewtonParameterizedState) (hv : ‖v‖ = 1) :
      ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z) v w‖ ≤ C := by
    let D := I.ambient.second (newtonLiftPath I.k I.μ I.ν z)
    have h₁ := (D v).le_opNorm w
    have h₂ := D.le_opNorm v
    rw [hw,mul_one] at h₁
    rw [hv,mul_one] at h₂
    exact h₁.trans (h₂.trans (hD z))
  constructor
  · apply newtonVectorSup_le_of_eval hC
    intro z
    rw [(I.sampleHessian_eval h w z).1]
    exact hcol z _ hessianDir_norm.1
  · apply newtonVectorSup_le_of_eval hC
    intro z
    rw [(I.sampleHessian_eval h w z).2.1]
    exact hcol z _ hessianDir_norm.2.1
  · apply newtonVectorSup_le_of_eval hC
    intro z
    rw [(I.sampleHessian_eval h w z).2.2.1]
    exact hcol z _ hessianDir_norm.2.2.1
  · apply newtonVectorSup_le_of_eval hC
    intro z
    rw [(I.sampleHessian_eval h w z).2.2.2.1]
    exact hcol z _ hessianDir_norm.2.2.2.1
  · apply newtonVectorSup_le_of_eval hC
    intro z
    rw [(I.sampleHessian_eval h w z).2.2.2.2]
    exact hcol z _ hessianDir_norm.2.2.2.2

end NewtonAdmissiblePath

namespace CoupledNewtonData.NewtonOldState

variable {R s α L δ ε W r M σ N σ₂ d T H : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

set_option maxHeartbeats 1400000 in
/-- The ten entries of the actual moving Hessian tables obey the
ambient bound. The two columns seen by a pure slow normal correction
retain the fixed literal vertical comparison. -/
theorem literal_logHessian_bounds (X : NewtonOldState I h α)
    (B : NewtonSeedHessianBounds I.ambient W α L δ ε r M σ N σ₂)
    (hsW : s ≤ W) (hd : d ≤ r) (hd₀ : 0 ≤ d) (hM : 0 ≤ M)
    (hstate : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (hT : T ≤ s) (hH : H ≤ s) :
    let J := X.logInputs hT hH
    NewtonAmbientColumnTableBound J.fastTable M ∧ NewtonAmbientColumnTableBound J.slowTable M ∧
      newtonVectorSup J.fastTable.stateSlow ≤ σ₂+N*d ∧
      newtonVectorSup (J.slowTable.stateSlow -
        ((0,0,(-(2*(ε:ℂ))) • 1):NewtonAnalyticVector H)) ≤ σ₂+N*d := by
  let J := X.logInputs hT hH
  let hHR := hH.trans h.le
  obtain ⟨hDisp,_,_,hμ,hν⟩ := newtonActiveSample_seed_bounds h I.k X.scaleLog I.μ I.ν α hstate
  have hz (z : fourierStrip H) : (z:ℂ) ∈ fourierStrip W :=
    lt_of_lt_of_le z.property (hH.trans hsW)
  have hDist (z : fourierStrip H) :
      dist (newtonLiftPath I.k I.μ I.ν z) (newtonSeedInput α z) ≤ d :=
    (newtonSeed_path_dist I.k I.μ I.ν α (stripInclusion hHR z)).trans_le
      (max_le (hDisp (stripInclusion hH z)) (max_le hμ hν))
  have hD (z : fourierStrip H) : ‖I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤ M :=
    B.base.second (z:ℂ) (hz z) _ ((hDist z).trans hd)
  have hBound : 0 ≤ σ₂+N*d := add_nonneg B.seed_error_nonneg (mul_nonneg B.third_nonneg hd₀)
  refine ⟨I.sampleHessian_bound hHR ambientFastDirection hessianDir_norm.2.1 hM hD,
    I.sampleHessian_bound hHR ambientSlowDirection hessianDir_norm.2.2.1 hM hD,?_,?_⟩
  · apply newtonVectorSup_le_of_eval hBound
    intro z
    change ‖newtonVectorEval (I.sampleHessian hHR ambientFastDirection).stateSlow z‖ ≤ _
    rw [(I.sampleHessian_eval hHR ambientFastDirection z).2.2.1]
    exact (B.vertical_near (hz z) (hDist z) hd).1
  · apply newtonVectorSup_le_of_eval hBound
    intro z
    have hval : newtonVectorEval (J.slowTable.stateSlow -
        ((0,0,(-(2*(ε:ℂ))) • 1):NewtonAnalyticVector H)) z =
        newtonVectorEval J.slowTable.stateSlow z - (0,0,-(2*(ε:ℂ))) := by
      simp only [newtonVectorEval,Prod.fst_sub,Prod.snd_sub,Subalgebra.coe_sub,BoundedContinuousFunction.sub_apply,
        Prod.mk_sub_mk,Subalgebra.coe_smul,BoundedContinuousFunction.smul_apply,smul_eq_mul,
        Subalgebra.coe_zero,Subalgebra.coe_one,BoundedContinuousFunction.coe_zero,Pi.zero_apply,
        BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one]
    rw [hval]
    change ‖newtonVectorEval (I.sampleHessian hHR ambientSlowDirection).stateSlow z-(0,0,-(2*(ε:ℂ)))‖ ≤ _
    rw [(I.sampleHessian_eval hHR ambientSlowDirection z).2.2.1]
    exact (B.vertical_near (hz z) (hDist z) hd).2

#print axioms literal_logHessian_bounds

end CoupledNewtonData.NewtonOldState

#print axioms NewtonAdmissiblePath.sampleHessian_eval
#print axioms NewtonAdmissiblePath.sampleHessian_bound

end
end BasinCrisis
