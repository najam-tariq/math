import NT.DynamicalSystems.BasinCrisis.NewtonRetainedReadVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Difference in the retained top equations. The independent scale
residual is a separate fourth row. -/
def retainedTopDifference {s : ℝ} (X Y : CoupledNewtonData (NewtonAnalytic s)) :
    CoupledNewtonData (NewtonAnalytic s) :=
  ⟨X.U-Y.U,X.T-Y.T,X.D-Y.D,X.fm-Y.fm,X.fv-Y.fv,X.sm-Y.sm,X.sv-Y.sv,X.tm-Y.tm,X.tv-Y.tv,
    X.fastRhs-Y.fastRhs,X.slowRhs-Y.slowRhs,X.tangentRhs-Y.tangentRhs,0⟩

def newtonTopColumnDiffCost (K D : ℝ) : ℝ :=
  (1+K)^2*newtonReadDiffCost K D D K+(1+2*K)*D*((1+K^2)*K)

private theorem strip_mul_bound {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

set_option maxHeartbeats 750000 in
/-- All nine literal coefficients and the true expanding diagonal
are compared from the same old and new frame inputs. -/
theorem NewtonReadFrameComparison.top_columns_difference {s α β K D : ℝ}
    {X : NewtonCoefficientInput s α} {Y : NewtonCoefficientInput s β}
    (h : NewtonReadFrameComparison X Y K D)
    (hf : newtonVectorSup Y.raw.fast ≤ K) (hg : newtonVectorSup Y.raw.slow ≤ K)
    (hm : newtonVectorSup Y.raw.height ≤ K) (hv : newtonVectorSup Y.raw.angle ≤ K)
    (hdf : newtonVectorSup (X.raw.fast-Y.raw.fast) ≤ D)
    (hdg : newtonVectorSup (X.raw.slow-Y.raw.slow) ≤ D)
    (hdm : newtonVectorSup (X.raw.height-Y.raw.height) ≤ D)
    (hdv : newtonVectorSup (X.raw.angle-Y.raw.angle) ≤ D) :
    NewtonColumnsBound (retainedTopDifference X.coefficients Y.coefficients) (newtonTopColumnDiffCost K D) ∧
    ‖(X.fastDiagonal-Y.fastDiagonal).val‖ ≤ newtonTopColumnDiffCost K D := by
  let C := newtonReadDiffCost K D D K
  let L := (1+K^2)*K
  let B := newtonTopColumnDiffCost K D
  have hF : newtonVectorSup (X.fastRead-Y.fastRead) ≤ C :=
    newton_base_read_variation X.k Y.k X.raw.tangent Y.raw.tangent X.raw.fast Y.raw.fast
      h.large h.invNew h.invOld h.invDiff h.tangentNew h.tangentDiff hf hdf
  have hG : newtonVectorSup (X.slowRead-Y.slowRead) ≤ C :=
    newton_base_read_variation X.k Y.k X.raw.tangent Y.raw.tangent X.raw.slow Y.raw.slow
      h.large h.invNew h.invOld h.invDiff h.tangentNew h.tangentDiff hg hdg
  have hOldF : newtonVectorSup Y.fastRead ≤ L :=
    newton_base_read_size Y.k Y.raw.tangent _ h.large h.invOld h.tangentOld hf
  have hOldG : newtonVectorSup Y.slowRead ≤ L :=
    newton_base_read_size Y.k Y.raw.tangent _ h.large h.invOld h.tangentOld hg
  obtain ⟨hF0,hF1,hF2⟩ := newtonVectorSup_coordinates hF
  obtain ⟨hG0,_,_⟩ := newtonVectorSup_coordinates hG
  obtain ⟨hOldF0,_,hOldF2⟩ := newtonVectorSup_coordinates hOldF
  obtain ⟨hOldG0,_,_⟩ := newtonVectorSup_coordinates hOldG
  have hK := h.large
  have hK₀ : 0 ≤ K := by linarith
  have hD := (norm_nonneg _).trans h.invDiff
  have hC := (newtonVectorSup_nonneg _).trans hF
  have hL := (newtonVectorSup_nonneg _).trans hOldF
  have hKC := mul_nonneg hK₀ hC
  have hK₂C := mul_nonneg (sq_nonneg K) hC
  have hDL := mul_nonneg hD hL
  have hKDL := mul_nonneg hK₀ hDL
  have hB₁ : (1+K)*C+D*L ≤ B := by
    change (1+K)*C+D*L ≤ (1+K)^2*C+(1+2*K)*D*L
    linarith only [show (1+K)^2*C = C+2*(K*C)+K^2*C by ring,
      show (1+K)*C=C+K*C by ring, show (1+2*K)*D*L=D*L+2*(K*(D*L)) by ring,
      hKC,hK₂C,hKDL]
  have hBC : C ≤ B := le_trans (by nlinarith) hB₁
  have hM := (h.shifted_read_difference _ _ hm hdm).trans hB₁
  have hV := (h.shifted_read_difference _ _ hv hdv).trans hB₁
  obtain ⟨hM0,hM1,hM2⟩ := newtonVectorSup_coordinates hM
  obtain ⟨hV0,hV1,hV2⟩ := newtonVectorSup_coordinates hV
  have hdiag : ‖(X.fastDiagonal-Y.fastDiagonal).val‖ ≤ B := by
    have hp := strip_product_difference h.shiftedTilt hOldF2 h.shiftedTiltDiff hF2
    change ‖X.fastRead.2.1.val-X.tiltShift.val*X.fastRead.2.2.val-
      (Y.fastRead.2.1.val-Y.tiltShift.val*Y.fastRead.2.2.val)‖ ≤ _
    rw [show X.fastRead.2.1.val-X.tiltShift.val*X.fastRead.2.2.val-
        (Y.fastRead.2.1.val-Y.tiltShift.val*Y.fastRead.2.2.val) =
      (X.fastRead.2.1.val-Y.fastRead.2.1.val)-
        (X.tiltShift.val*X.fastRead.2.2.val-Y.tiltShift.val*Y.fastRead.2.2.val) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add hF1 hp)).trans (by linarith)
  have hscale := (strip_product_difference h.invScale hOldF2 h.invScaleDiff hF2).trans
    (show K*C+D*L ≤ B from le_trans (by linarith) hB₁)
  have hbY : ‖Y.tilt.val*Y.fastRead.1.val+Y.slowRead.1.val‖ ≤ (1+K)*L := by
    have hp := strip_mul_bound h.tiltOld hOldF0
    exact ((norm_add_le _ _).trans (add_le_add hp hOldG0)).trans_eq (by ring)
  have hbDiff : ‖X.tilt.val*X.fastRead.1.val+X.slowRead.1.val-
      (Y.tilt.val*Y.fastRead.1.val+Y.slowRead.1.val)‖ ≤ (1+K)*C+D*L := by
    rw [show X.tilt.val*X.fastRead.1.val+X.slowRead.1.val-
        (Y.tilt.val*Y.fastRead.1.val+Y.slowRead.1.val) =
      (X.tilt.val*X.fastRead.1.val-Y.tilt.val*Y.fastRead.1.val)+
        (X.slowRead.1.val-Y.slowRead.1.val) by ring]
    exact ((norm_add_le _ _).trans (add_le_add
      (strip_product_difference h.tiltNew hOldF0 h.tiltDiff hF0) hG0)).trans_eq (by ring)
  have hphase := (strip_product_difference h.scale hbY h.scaleDiff hbDiff).trans
    (show K*((1+K)*C+D*L)+D*((1+K)*L) ≤ B from by
      change _ ≤ (1+K)^2*C+(1+2*K)*D*L
      nlinarith)
  exact ⟨⟨hF0.trans hBC,hphase,hscale,hM1,hV1,hM2,hV2,hM0,hV0⟩,hdiag⟩

/-- The retained residual changes with the true physical defect and
with the shifted frame acting on the old defect. -/
theorem NewtonReadFrameComparison.top_residuals_difference {s α β K D A E : ℝ}
    {X : NewtonCoefficientInput s α} {Y : NewtonCoefficientInput s β}
    (h : NewtonReadFrameComparison X Y K D)
    (hE : newtonVectorSup Y.defect ≤ E) (hA : newtonVectorSup (X.defect-Y.defect) ≤ A) :
    NewtonResidualsBound (retainedTopDifference X.coefficients Y.coefficients)
      (newtonShiftedReadDiffCost K D A E) := by
  obtain ⟨hh, hf, hs⟩ := newtonVectorSup_coordinates (h.shifted_read_difference _ _ hE hA)
  have hneg (u v : StripFunction s) {L : ℝ} (h : ‖u-v‖ ≤ L) : ‖-u- -v‖ ≤ L := by
    rw [show -u- -v = -(u-v) by ring,norm_neg]
    exact h
  exact ⟨hneg _ _ hf,hneg _ _ hs,hneg _ _ hh⟩

#print axioms NewtonReadFrameComparison.top_columns_difference
#print axioms NewtonReadFrameComparison.top_residuals_difference

end
end CoupledNewtonData
end BasinCrisis
