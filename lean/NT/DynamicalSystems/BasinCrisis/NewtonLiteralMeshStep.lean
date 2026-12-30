import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshSolver
import NT.DynamicalSystems.BasinCrisis.NewtonRestartBudget
import NT.DynamicalSystems.BasinCrisis.NewtonMeshHeightRead

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

open Set Metric
noncomputable section

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
/-- One physical mesh step from the common tube. Its output is the
actual admitted and sampled new path, with the squared residuals and
the distance budget to feed the next restart. -/
theorem literal_mesh_step
    {R s a α δ ε r C σ σ₂ ρ D d V F J M T H U γ τ K E : ℝ} {n : ℕ}
    {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α) (hI : I.Real) (hlogReal : NewtonStripReal X.scaleLog)
    (B₀ : NewtonLiteralTubeData I.ambient a α X.L δ ε r C σ σ₂ ρ D)
    (hs : s ≤ a)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (Fixed : NewtonFixedPivotWidths s V F J)
    (Top : NewtonTopSolveWidths s M T) (Log : NewtonLogSolveWidths T H U)
    (hFT : F ≤ T) (hJH : J ≤ H)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hK : 2+ε ≤ K) (hC : 25*C ≤ K) (hE : 0 ≤ E) (hKs : K⁻¹ ≤ ε/2)
    (hGap₁ : newtonGapCost s M n γ ≤ K) (hGap₂ : newtonGapCost M T n γ ≤ K)
    (hGap₃ : newtonGapCost H U n γ ≤ K)
    (hGap : 1/((T-U)/2) ≤ K) (hOldGap : 1/((R-U)/2) ≤ K)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E/2)
    (hOldScale : ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val‖ ≤ E)
    (tests : NewtonFirstTwoPivotTests s V ε ρ γ n)
    (hSmall : ambientPurePivotError F J ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost F J ρ C*literalFreeDirectionBudget s V F ε ρ γ n ≤ ε)
    (hActive : literalLogResponseCost T H ρ C ≤ K)
    (hStep : d+K^50*E ≤ D) :
    ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U),
      newtonDirectionSize p ≤ K^46*E ∧ ‖η.val‖ ≤ K^48*E ∧
      Nonempty (NewtonAdmittedNext (δ:=δ) (ε:=ε) X Top.to_source.le (Log.response.trans Log.direction)
        p η ρ (d+K^50*E) (K^114*E^2)) := by
  let hT := Top.to_source.le
  let hUT := lt_of_le_of_lt Log.response.le Log.direction
  have hd₀ : 0 ≤ d := dist_nonneg.trans hState
  have hK₂ : 2 ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hStep₀ : 0 ≤ K^50*E := by positivity
  have hdD : d ≤ D := (le_add_of_nonneg_right hStep₀).trans hStep
  have hRoom : K^49*E ≤ r-d := by
    have hp : K^49*E ≤ K^50*E := budget_weight_mono hK₂ hE (by decide)
    linarith [B₀.room]
  have hCap : K^50*E ≤ 1 := by linarith [B₀.frameRoom,B₀.radius_small]
  have hSmall₁ := (budget_weight_mono hK₂ hE (show 49 ≤ 50 by decide)).trans hCap
  have hE₁ : E ≤ 1 := by
    simpa only [pow_zero,one_mul] using
      (budget_weight_mono hK₂ hE (show 0 ≤ 50 by decide)).trans hCap
  have hB := B₀.jets.seedTube B₀.first
  have hInfo := NewtonLiteralFrameNeighborhood.of_active_distance hB hs (hdD.trans B₀.room)
    (hdD.trans B₀.frameRoom) B₀.radius_nonneg B₀.radius_small
    ((add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hdD B₀.jets.bound_nonneg)).trans B₀.jetRoom)
    X.scaleLog hState B₀.shear
  let JA := X.logInputs hT (Log.direction.trans Top.to_source).le
  let JU := X.logInputs hT (hUT.le.trans hT)
  let uH := newtonRestrict (Log.direction.trans Top.to_source).le X.scaleLog
  let uU := newtonRestrict (hUT.le.trans hT) X.scaleLog
  have hJU : (JA.restrict (le_refl T) Log.response.le) = JU :=
    X.logInputs_restrict hT (Log.direction.trans Top.to_source).le (le_refl T) Log.response.le
  have hu : newtonRestrict Log.response.le uH = uU :=
    newtonRestrict_comp_apply (Log.direction.trans Top.to_source).le Log.response.le X.scaleLog
  have hSolved := literal_mesh_rows_from_tube X hI hlogReal B₀ hs hd₀ hdD
    hState Fixed Top Log hFT hJH hγ hα hn hε hK hE hKs hGap₁ hGap₂ hGap₃ hDef hOldScale tests hSmall hActive
  obtain ⟨p,η,hp,hη,hpr,hηr,hRows,hrow,hpT,hηU⟩ := @mesh_height_rows_at_residual T H U α K E
    (X.coefficients.map (newtonRestrict hT)) (newtonRestrict hT X.input.fastDiagonal)
    JA JU Log.direction Log.response.le Log.pos hJU uH uU hu hSolved
  have hDef' (z : ℂ) (hz : z ∈ fourierStrip R) :
      ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E :=
    (hDef z hz).trans (by linarith)
  have hScale (z : fourierStrip s) :
      ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E :=
    ((newtonSampleScaleDefect X.slowFrame X.scaleLog).val.norm_coe_le_norm z).trans hOldScale
  have hJetRoom : σ+C*(d+K^50*E) ≤ ρ :=
    (add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hStep B₀.jets.bound_nonneg)).trans B₀.jetRoom
  refine ⟨p,η,hp,hη,?_⟩
  exact admitted_step_from_uniform_seed (D:=d+K^50*E) X hI B₀.jets hs B₀.first B₀.shear
    B₀.radius_nonneg B₀.radius_small (hStep.trans B₀.frameRoom) (hStep.trans B₀.room) hJetRoom
    hState hInfo.1 hInfo.2.1 hlogReal hT hUT hK₂ hC hE hE₁ hGap hOldGap hRoom le_rfl hSmall₁ hDef' hScale
    p hp hpr η hη hηr hRows hrow hpT (fun _ => hηU)

#print axioms literal_mesh_step

end
end NewtonOldState
end CoupledNewtonData
end BasinCrisis
