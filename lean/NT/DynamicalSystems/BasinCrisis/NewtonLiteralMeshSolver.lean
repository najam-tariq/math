import NT.DynamicalSystems.BasinCrisis.NewtonRealMeshRowSolve
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralTubeData

namespace BasinCrisis
namespace CoupledNewtonData

namespace NewtonOldState

noncomputable section

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4000 in
/-- Instantiate the real four-row solve with the actual sampled
coefficients and the three log inputs of one literal old path. -/
theorem literal_mesh_rows_from_tube
    {R s a α δ ε r C σ σ₂ ρ D d V F J M T H U γ τ K E : ℝ} {n : ℕ}
    {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α) (hI : I.Real) (hlogReal : NewtonStripReal X.scaleLog)
    (B₀ : NewtonLiteralTubeData I.ambient a α X.L δ ε r C σ σ₂ ρ D)
    (hs : s ≤ a) (hd₀ : 0 ≤ d) (hdD : d ≤ D)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (Fixed : NewtonFixedPivotWidths s V F J)
    (Top : NewtonTopSolveWidths s M T) (Log : NewtonLogSolveWidths T H U)
    (hFT : F ≤ T) (hJH : J ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hK : 2+ε ≤ K) (hE : 0 ≤ E) (hKs : K⁻¹ ≤ ε/2)
    (hGap₁ : newtonGapCost s M n γ ≤ K) (hGap₂ : newtonGapCost M T n γ ≤ K)
    (hGap₃ : newtonGapCost H U n γ ≤ K)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E/2)
    (hOldScale : ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val‖ ≤ E)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (hSmall : ambientPurePivotError F J ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost F J ρ C*literalFreeDirectionBudget s V F ε ρ γ n ≤ ε)
    (hActive : literalLogResponseCost T H ρ C ≤ K) :
    let ht := Top.to_source.le
    let hh := (Log.direction.trans Top.to_source).le
    let JA := X.logInputs ht hh
    NewtonRealHeightRows (α:=α) (X.coefficients.map (newtonRestrict ht))
      (newtonRestrict ht X.input.fastDiagonal) (JA.response Log.direction)
      (-newtonSampleScaleDefect JA.F (newtonRestrict hh X.scaleLog)) Log.response.le Log.pos K E := by
  let ht := Top.to_source.le
  let hh := (Log.direction.trans Top.to_source).le
  let Z := X.logInputs (le_refl s) (le_refl s)
  let JF := X.logInputs Fixed.direction_le Fixed.log_le
  let JA := X.logInputs ht hh
  let uH := newtonRestrict hh X.scaleLog
  have hTube := B₀.jets.seedTube B₀.first
  have hd := hdD.trans B₀.room
  obtain ⟨A,hlog,_,_⟩ := NewtonLiteralFrameNeighborhood.of_active_distance hTube hs hd (hdD.trans B₀.frameRoom)
    B₀.radius_nonneg B₀.radius_small
    ((add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hdD B₀.jets.bound_nonneg)).trans B₀.jetRoom)
    X.scaleLog hState B₀.shear
  obtain ⟨hfD,hfJ⟩ := literal_logPivot_inputs_from_seed X B₀.Hessian hs hd hd₀ B₀.jets.bound_nonneg hState
    A hlog Fixed.direction_le Fixed.log_le Fixed.log
  obtain ⟨_,haJ⟩ := literal_logPivot_inputs_from_seed X B₀.Hessian hs hd hd₀ B₀.jets.bound_nonneg hState
    A hlog ht hh Log.direction
  have hF0 : Z.restrict Fixed.direction_le Fixed.log_le = JF :=
    X.logInputs_restrict (le_refl s) (le_refl s) Fixed.direction_le Fixed.log_le
  have hA0 : Z.restrict ht hh = JA := X.logInputs_restrict (le_refl s) (le_refl s) ht hh
  obtain ⟨hBreal,hΛreal,hgreal⟩ := X.rows_real hI hlogReal
  have hHr : newtonRestrict hh X.coefficients.heightRhs = -newtonSampleScaleDefect JA.F uH :=
    X.literal_height_rhs_restrict hh
  have huReal : NewtonStripReal (-newtonSampleScaleDefect JA.F uH) :=
    hHr ▸ newtonStripReal_restrict hh hgreal
  have hg : ‖(-newtonSampleScaleDefect JA.F uH).val‖ ≤ E := by
    have hS (z : fourierStrip s) : ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E :=
      ((newtonSampleScaleDefect X.slowFrame X.scaleLog).val.norm_coe_le_norm z).trans hOldScale
    exact (congrArg (fun f : NewtonAnalytic H => ‖f.val‖) hHr) ▸ X.literal_height_rhs_bound hh hE hS
  have hK₂ : 2 ≤ K := by linarith
  have hΛ : ∀ z, (5/2:ℝ) ≤ ‖X.input.fastDiagonal.val z‖ := X.literal_fastDiagonal_lower A
  have hNear : NearFirstTwoPivots X.coefficients ε ((6+4*ε)*ρ) :=
    X.literal_firstTwo_pivotInputs A hε.le hlog
  have hCoef : NewtonColumnsBound X.coefficients K := X.literal_columns_bound A hlog hε.le hK tests.coeff
  have hRhs : NewtonResidualsBound X.coefficients E := X.literal_residuals_bound A hlog hE hDef
  have hJA : JA.Real := X.logInputs_real hI hlogReal ht hh
  have hJ (p : NewtonDirections (NewtonAnalytic T)) :
      ‖(JA.response Log.direction p).val‖ ≤ K*newtonDirectionSize p := by
    calc
      _ ≤ literalLogResponseCost T H ρ C*newtonDirectionSize p := haJ p
      _ ≤ _ := mul_le_mul_of_nonneg_right hActive (newtonDirectionSize_nonneg p)
  let cost := σ₂+C*d
  change NewtonRealHeightRows (α:=α) (X.coefficients.map (newtonRestrict ht))
    (newtonRestrict ht X.input.fastDiagonal) (JA.response Log.direction)
    (-newtonSampleScaleDefect JA.F uH) Log.response.le Log.pos K E
  exact @real_mesh_rows_from_fixed s V F J M T H U α ε ρ γ τ C cost K E n
    Fixed Top Log hFT hJH hγ hα hn hε B₀.radius_nonneg
    hK₂ hE hKs hGap₁ hGap₂ hGap₃ X.coefficients X.input.fastDiagonal
    hΛ hNear hCoef hRhs tests Z JF JA hF0 hA0 hfD hfJ hSmall hJ uH hg hBreal hΛreal hJA huReal

#print axioms literal_mesh_rows_from_tube

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
