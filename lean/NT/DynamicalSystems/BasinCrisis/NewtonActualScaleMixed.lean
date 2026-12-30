import NT.DynamicalSystems.BasinCrisis.NewtonLogMixedTaylor
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalScaleResidual

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The error in the predicted slow multiplier, read from the actual
change of the sampled multiplier and the actual logarithmic response. -/
def newtonMultiplierPredictionError {s α : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (z : fourierStrip s) : ℂ :=
  G.nSlow.val z-F.nSlow.val z-F.nSlow.val z*(F.logBlockResponse H).val z

/-- Cancellation in the actual fourth row leaves the principal-log
Taylor remainder and the normalized multiplier prediction error. -/
theorem newton_actual_scale_defect_split {s α : ℝ}
    (F G : NewtonSlowOperatorFrame s α) (u η : NewtonAnalytic s) (H : NewtonBlockIncrement s)
    (hrow : newtonCohomology s α η+F.logBlockResponse H = -newtonSampleScaleDefect F u)
    (z : fourierStrip s) :
    let x := F.nSlow.val z
    let w := G.nSlow.val z-x
    (newtonSampleScaleDefect G (u+η)).val z =
      (Complex.log (x+w)-Complex.log x-w/x)+newtonMultiplierPredictionError F G H z/x := by
  let x := F.nSlow.val z
  let y := G.nSlow.val z
  let w := y-x
  let p := (F.logBlockResponse H).val z
  let z' := stripTranslation s α z
  have h := congrArg (fun f : NewtonAnalytic s => f.val z) hrow
  change η.val z-η.val z'+p = -(newtonSampleScaleDefect F u).val z at h
  rw [newtonSampleScaleDefect_eval] at h
  change η.val z-η.val z'+p = -(Complex.log x+u.val z-u.val z') at h
  rw [newtonSampleScaleDefect_eval]
  change Complex.log y+(u.val z+η.val z)-(u.val z'+η.val z') =
    (Complex.log (x+w)-Complex.log x-w/x)+(y-x-x*p)/x
  have hx : x ≠ 0 := slow_multiplier_nonzero (F.slowNear z)
  have hp : (y-x-x*p)/x = (y-x)/x-p := by
    rw [sub_div,mul_div_cancel_left₀ _ hx]
  rw [show x+w=y by unfold w; ring,hp,show w=y-x from rfl]
  linear_combination h

/-- The actual solved scale defects satisfy a mixed estimate whenever
the errors in the predicted multipliers have been compared. The
coefficient of the old error stays proportional to the change of
the old multiplier, as required for the paired Newton estimate. -/
theorem newton_actual_scale_mixed_bound {s α β M : ℝ}
    (F₀ F₁ : NewtonSlowOperatorFrame s α) (G₀ G₁ : NewtonSlowOperatorFrame s β)
    (u v η ζ : NewtonAnalytic s) (H K : NewtonBlockIncrement s)
    (hF : newtonCohomology s α η+F₀.logBlockResponse H = -newtonSampleScaleDefect F₀ u)
    (hG : newtonCohomology s β ζ+G₀.logBlockResponse K = -newtonSampleScaleDefect G₀ v)
    (z : fourierStrip s) (hM : M ≤ 11/32)
    (hw : ‖F₁.nSlow.val z-F₀.nSlow.val z‖ ≤ M) (hv : ‖G₁.nSlow.val z-G₀.nSlow.val z‖ ≤ M) :
    let x := F₀.nSlow.val z
    let y := G₀.nSlow.val z
    let w := F₁.nSlow.val z-x
    let t := G₁.nSlow.val z-y
    let e := newtonMultiplierPredictionError F₀ F₁ H z
    let f := newtonMultiplierPredictionError G₀ G₁ K z
    ‖(newtonSampleScaleDefect F₁ (u+η)).val z-(newtonSampleScaleDefect G₁ (v+ζ)).val z‖ ≤
      (4*M*‖w-t‖+16*‖t‖^2*‖x-y‖)+(2*‖e-f‖+4*‖f‖*‖x-y‖) := by
  let x := F₀.nSlow.val z
  let y := G₀.nSlow.val z
  let w := F₁.nSlow.val z-x
  let t := G₁.nSlow.val z-y
  let e := newtonMultiplierPredictionError F₀ F₁ H z
  let f := newtonMultiplierPredictionError G₀ G₁ K z
  have hx : ‖x-1‖ ≤ 1/2-M := (F₀.slowNear z).trans (by linarith)
  have hy : ‖y-1‖ ≤ 1/2-M := (G₀.slowNear z).trans (by linarith)
  have h := mixed_near_one_log_taylor hx hy hw hv
  have he := norm_quotient_variation (x:=e) (y:=f) (by norm_num : (0:ℝ)<1/2)
    ((by norm_num : (1/2:ℝ)≤27/32).trans (slow_multiplier_lower (F₀.slowNear z)))
    ((by norm_num : (1/2:ℝ)≤27/32).trans (slow_multiplier_lower (G₀.slowNear z)))
  have h' : ‖e/x-f/y‖ ≤ 2*‖e-f‖+4*‖f‖*‖x-y‖ := by
    rw [norm_sub_rev y x] at he
    exact he.trans_eq (by norm_num; ring)
  rw [newton_actual_scale_defect_split F₀ F₁ u η H hF z,
    newton_actual_scale_defect_split G₀ G₁ v ζ K hG z]
  let a := Complex.log (x+w)-Complex.log x-w/x
  let b := Complex.log (y+t)-Complex.log y-t/y
  change ‖a+e/x-(b+f/y)‖ ≤ _
  rw [show a+e/x-(b+f/y)=(a-b)+(e/x-f/y) by ring]
  exact (norm_add_le _ _).trans (add_le_add h h')

#print axioms newton_actual_scale_defect_split
#print axioms newton_actual_scale_mixed_bound

end
end CoupledNewtonData
end BasinCrisis
