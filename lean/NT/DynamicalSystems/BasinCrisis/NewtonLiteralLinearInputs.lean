import NT.DynamicalSystems.BasinCrisis.NewtonUniformOldState
import NT.DynamicalSystems.BasinCrisis.NewtonPivotOverlap

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set
noncomputable section

variable {R s α δ ε ρ K E : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- The ambient conjugacy residual is read through the actual shifted
frame. The factor two is included explicitly in the scalar row budget. -/
theorem literal_residuals_bound (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hE : 0 ≤ E)
    (hdef : ∀ z ∈ fourierStrip R,
      ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E/2) :
    NewtonResidualsBound X.coefficients E := by
  have hf := X.literal_frame_near A hlog
  have hpoint (z : fourierStrip s) :
      ‖(X.coefficients.tangentRhs.val z,X.coefficients.fastRhs.val z,
        X.coefficients.slowRhs.val z)‖ ≤ E := by
    rw [X.reads.defect z,norm_neg]
    have hW := (newtonCoupledFrame_inverse_near (X.samples.tangent_ne z) A.radius_nonneg
      (A.radius_small.trans (by norm_num)) (hf.tangent z) (hf.tiltShift z) (hf.scaleLogShift z)
      (newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z)).2
    exact hW.trans ((mul_le_mul_of_nonneg_left (hdef z (lt_trans z.property h))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  exact ⟨(BoundedContinuousFunction.norm_le hE).2 (fun z =>
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hpoint z)),
    (BoundedContinuousFunction.norm_le hE).2 (fun z =>
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hpoint z)),
    (BoundedContinuousFunction.norm_le hE).2 (fun z => (le_max_left _ _).trans (hpoint z))⟩

theorem literal_columns_bound (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ)
    (hε : 0 ≤ ε) (hK : 2+ε ≤ K) (hsmall : (6+4*ε)*ρ ≤ 1) :
    NewtonColumnsBound X.coefficients K := by
  let B := X.coefficients
  have hb := X.literal_firstTwo_pivotInputs A hε hlog
  have hδ : (6+4*ε)*ρ ≤ K := hsmall.trans (by linarith)
  have hm : ‖((ε:ℂ) • (1:NewtonAnalytic s)).val‖ ≤ ε := by
    change ‖(ε:ℂ) • (1:NewtonAnalytic s).val‖ ≤ _
    have he : ‖(ε:ℂ)‖ = ε := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε]
    have hs1 := mul_le_mul_of_nonneg_left (newtonBudget_one (s:=s)) hε
    rw [mul_one] at hs1
    exact (norm_smul_le _ _).trans (he.symm ▸ hs1)
  have hsm : ‖B.sm.val‖ ≤ K := by
    have htri := norm_add_le
      (B.sm + (ε:ℂ) • (1:NewtonAnalytic s)).val (-((ε:ℂ) • (1:NewtonAnalytic s)).val)
    change ‖B.sm.val+((ε:ℂ) • (1:NewtonAnalytic s)).val+
      -((ε:ℂ) • (1:NewtonAnalytic s)).val‖ ≤ _ at htri
    rw [add_neg_cancel_right,norm_neg] at htri
    linarith [hb.sm]
  have htv : ‖B.tv.val‖ ≤ K := by
    have h := norm_sub_norm_le B.tv.val (1:NewtonAnalytic s).val
    change ‖B.tv.val‖ - ‖(1:NewtonAnalytic s).val‖ ≤ ‖(B.tv - 1).val‖ at h
    linarith [hb.tv,newtonBudget_one (s:=s)]
  exact ⟨hb.U.trans hδ,hb.T.trans hδ,hb.D.trans hδ,hb.fm.trans hδ,hb.fv.trans hδ,
    hsm,hb.sv.trans hδ,hb.tm.trans hδ,htv⟩

/-- The norm budget for the log-scale datum is a bound on the actual
near-one logarithmic defect of the old slow graph. -/
theorem literal_height_rhs_bound (X : NewtonOldState I h α) {H : ℝ} (hH : H ≤ s)
    (hE : 0 ≤ E)
    (hscale : ∀ z : fourierStrip s, ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E) :
    ‖(newtonRestrict hH X.coefficients.heightRhs).val‖ ≤ E := by
  apply (newtonRestrict_val_norm_le hH _).trans
  apply (BoundedContinuousFunction.norm_le hE).2
  intro z
  change ‖-((newtonSampleScaleDefect X.slowFrame X.scaleLog).val z)‖ ≤ E
  rw [norm_neg]
  exact hscale z

#print axioms literal_residuals_bound
#print axioms literal_columns_bound
#print axioms literal_height_rhs_bound

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
