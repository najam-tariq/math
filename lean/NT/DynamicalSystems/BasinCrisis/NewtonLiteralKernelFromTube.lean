import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshSolver
import NT.DynamicalSystems.BasinCrisis.NewtonKernelFromPivotTests

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

set_option maxHeartbeats 950000 in
set_option maxRecDepth 4200 in
/-- The actual sampled top operator and log operator have a
quantitative normalized kernel from the same seed-tube tests as the
real Newton step. The construction is independent of which inhomogeneous
correction was chosen. -/
theorem literal_kernel_from_tube
    {R s a α δ ε r C σ σ₂ ρ D d V F J M T H U γ τ K E : ℝ} {n : ℕ}
    {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α)
    (B₀ : NewtonLiteralTubeData I.ambient a α X.L δ ε r C σ σ₂ ρ D)
    (hs : s ≤ a) (hd₀ : 0 ≤ d) (hdD : d ≤ D)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (Fixed : NewtonFixedPivotWidths s V F J)
    (Top : NewtonTopSolveWidths s M T) (Log : NewtonLogSolveWidths T H U)
    (hFT : F ≤ T) (hJH : J ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hK : 2+ε ≤ K) (hE : 0 ≤ E) (hKs : K⁻¹ ≤ ε/2)
    (hGap₁ : newtonGapCost s M n γ ≤ K) (hGap₂ : newtonGapCost M T n γ ≤ K)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E/2)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (hSmall : ambientPurePivotError F J ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost F J ρ C*literalFreeDirectionBudget s V F ε ρ γ n ≤ ε) :
    let ht := Top.to_source.le
    let hh := (Log.direction.trans Top.to_source).le
    let B := X.coefficients.map (newtonRestrict ht)
    let Λ := newtonRestrict ht X.input.fastDiagonal
    let JA := (X.logInputs ht hh).response Log.direction
    NewtonColumnsBound B K ∧ Nonempty
      (NewtonQuantitativeKernel (α:=α) (K:=K) Top.pos B Λ JA (Log.pos.trans Log.response)) := by
  intro ht hh B Λ JA
  let Z := X.logInputs (le_refl s) (le_refl s)
  let JF := X.logInputs Fixed.direction_le Fixed.log_le
  let IA := X.logInputs ht hh
  let hTube := B₀.jets.seedTube B₀.first
  have hd := hdD.trans B₀.room
  obtain ⟨A,hlog,_,_⟩ := NewtonLiteralFrameNeighborhood.of_active_distance hTube hs hd (hdD.trans B₀.frameRoom)
    B₀.radius_nonneg B₀.radius_small
    ((add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hdD B₀.jets.bound_nonneg)).trans B₀.jetRoom)
    X.scaleLog hState B₀.shear
  obtain ⟨hfD,hfJ⟩ := literal_logPivot_inputs_from_seed X B₀.Hessian hs hd hd₀ B₀.jets.bound_nonneg hState
    A hlog Fixed.direction_le Fixed.log_le Fixed.log
  have hfD' : AmbientPurePivotBounds JF ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) := by
    dsimp only [JF]
    with_reducible exact hfD
  have hfJ' (p : NewtonDirections (NewtonAnalytic F)) :
      ‖(JF.response Fixed.log p).val‖ ≤ literalLogResponseCost F J ρ C*newtonDirectionSize p := by
    dsimp only [JF]
    with_reducible exact hfJ p
  have hF0 : Z.restrict Fixed.direction_le Fixed.log_le = JF :=
    X.logInputs_restrict (le_refl s) (le_refl s) Fixed.direction_le Fixed.log_le
  have hA0 : Z.restrict ht hh = IA := X.logInputs_restrict (le_refl s) (le_refl s) ht hh
  have hK₂ : 2 ≤ K := by linarith
  have hΛ : ∀ z, (5/2:ℝ) ≤ ‖X.input.fastDiagonal.val z‖ := X.literal_fastDiagonal_lower A
  have hNear : NearFirstTwoPivots X.coefficients ε ((6+4*ε)*ρ) :=
    X.literal_firstTwo_pivotInputs A hε.le hlog
  have hCoef : NewtonColumnsBound X.coefficients K := X.literal_columns_bound A hlog hε.le hK tests.coeff
  have hRhs : NewtonResidualsBound X.coefficients E := X.literal_residuals_bound A hlog hE hDef
  have hThird (x0 xm xv : NewtonAnalytic s) (_ : newtonFast α X.input.fastDiagonal x0 = X.coefficients.fastRhs)
      (hxμ : newtonFast α X.input.fastDiagonal xm = -X.coefficients.fm)
      (hxν : newtonFast α X.input.fastDiagonal xv = -X.coefficients.fv)
      (free : NewtonFreeOverlapSolution (α:=α) X.coefficients
        (X.coefficients.reduceSlow (newtonMean (Top.pos.trans Top.to_source)) x0 xm xv)
        Top.source.le Top.active.le Top.pos) :
      K⁻¹ ≤ ‖newtonMean (Log.pos.trans Log.response) (JA free.direction)‖ := by
    have hεtwo : ε/2 ≤ ε := by linarith
    have hPivot := @third_pivot_for_active_free s V F J M T H U α γ τ ε ρ C (σ₂+C*d) n
      Fixed Top Log hFT hJH hγ hα hn hε B₀.radius_nonneg tests X.coefficients hNear
      X.input.fastDiagonal x0 xm xv hΛ hxμ hxν Z JF IA hF0 hA0 hfD' hfJ' hSmall free
    have hLower := le_trans (le_trans hKs hεtwo) hPivot
    dsimp only [IA,JA] at hLower ⊢
    with_reducible exact hLower
  refine ⟨newtonColumnsBound_map hCoef ht,?_⟩
  have hPos := (Fixed.pos.trans Fixed.log).trans Fixed.tangent
  have hResult := quantitative_kernel_of_pivot_tests Top (Log.pos.trans Log.response)
    hPos Fixed.slow Fixed.gap₁ hγ hα hn hε B₀.radius_nonneg hK₂ hE hKs hGap₁ hGap₂
    X.coefficients X.input.fastDiagonal hΛ hNear hCoef hRhs tests JA hThird
  dsimp only [B,Λ,ht] at hResult ⊢
  with_reducible exact hResult

#print axioms literal_kernel_from_tube

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
