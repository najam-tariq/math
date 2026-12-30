import NT.DynamicalSystems.BasinCrisis.ExpandingSheetTransform
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem real_linear_isInvertible {f : ℝ →L[ℝ] ℝ} (hf : f 1 ≠ 0) : f.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℝ) (Units.mk0 (f 1) hf)
  refine ⟨e,?_⟩
  apply ContinuousLinearMap.ext
  intro y
  change f 1*y = f y
  have hh := f.map_smul y (1:ℝ)
  simpa only [smul_eq_mul,mul_one,mul_comm] using hh.symm

/-- A known continuous horizontal root equals the smooth implicit
branch. The proof does not replace the selected root by a second
solution. Parameters are part of the center variable. -/
theorem smooth_chosen_horizontal_root {R : E × ℝ → ℝ} {q : E → ℝ} {z : E} {n : WithTop ℕ∞}
    (hc : ContDiffAt ℝ n R (z,q z)) (hn : n ≠ 0)
    (hqx : ContinuousAt q z) (hEq : ∀ y, R (y,q y)=0)
    (hSlope : fderiv ℝ R (z,q z) (0,1) ≠ 0) :
    ContDiffAt ℝ n q z := by
  have hi : ((fderiv ℝ R (z,q z)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible :=
    real_linear_isInvertible hSlope
  have hcont : ContinuousAt (fun y : E => (y,q y)) z := continuousAt_id.prodMk hqx
  have he := (hc.eventually_apply_eq_iff_implicitFunction hn hi).filter_mono
    hcont.tendsto
  have he' : q =ᶠ[𝓝 z] hc.implicitFunction hn hi := by
    filter_upwards [he] with y hy
    exact (hy.mp ((hEq y).trans (hEq z).symm)).symm
  exact (hc.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq he'

theorem expanding_residual_deriv_lower
    {R : E × ℝ → ℝ} {z : E} {x p : ℝ}
    (hR : DifferentiableAt ℝ R (z,x))
    (hMono : ∀ a b : ℝ, a ≤ b → p*(b-a) ≤ R (z,b)-R (z,a)) :
    p ≤ fderiv ℝ R (z,x) (0,1) := by
  have hB : HasDerivAt (fun t : ℝ => R (z,t)) (fderiv ℝ R (z,x) (0,1)) x :=
    hR.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x z).prodMk (hasDerivAt_id x))
  have hD : HasDerivAt (fun t : ℝ => R (z,t)-p*t) (fderiv ℝ R (z,x) (0,1)-p) x := by
    simpa only [id_eq,mul_one] using hB.sub ((hasDerivAt_id x).const_mul p)
  have hM : Monotone (fun t : ℝ => R (z,t)-p*t) := by
    intro a b hab
    have hh := hMono a b hab
    dsimp only
    linarith
  exact sub_nonneg.mp (hD.nonneg_of_monotone hM)

set_option maxHeartbeats 1400000 in
/-- One inverse graph-transform step preserves the smoothness of
the old graph. The existing inverse-sheet bound controls the
actual derivative of the root as well as its Lipschitz constant. -/
theorem ExpandingSheetBounds.smooth_inverse_sheet
    {X : ℝ→E→ℝ} {Y : ℝ→E→E} {Λ A B a b w τ k e : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g : E→ℝ} (hg : SmallSheet g a w τ) (hτ : 0 ≤ τ)
    (hW : 0<w) (hP : 0<Λ-τ*B) (hMargin : e+w < (Λ-τ*B)*w)
    (hAt : ∀ z, |X b z-k-a| ≤ e)
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hX : ContDiff ℝ n (fun p : E × ℝ => X p.2 p.1))
    (hY : ContDiff ℝ n (fun p : E × ℝ => Y p.2 p.1))
    (hgSmooth : ContDiff ℝ n g) :
    ∃ q : E→ℝ, ContDiff ℝ n q ∧
      (∀ z, |q z-b| ≤ (e+w)/(Λ-τ*B)) ∧ (∀ z, sheetResidual X Y k g z (q z)=0) ∧
      (∀ z z', |q z-q z'| ≤ ((A+τ*B)/(Λ-τ*B))*dist z z') ∧
      ∀ z, ‖fderiv ℝ q z‖ ≤ (A+τ*B)/(Λ-τ*B) := by
  obtain ⟨q,hClose,hEq,hLip⟩ := h.inverse_sheet hB hg hτ hW hP hMargin hAt
  let R (p : E × ℝ) := sheetResidual X Y k g p.1 p.2
  have hR : ContDiff ℝ n R := (hX.sub contDiff_const).sub (hgSmooth.comp hY)
  have hL : LipschitzWith (Real.toNNReal ((A+τ*B)/(Λ-τ*B))) q := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [Real.dist_eq]
    exact (hLip z z').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hq : ContDiff ℝ n q := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hD := expanding_residual_deriv_lower (R:=R) (z:=z) (x:=q z) (hR.differentiable hn (z,q z))
      (fun u v huv => h.residual_mono (k:=k) hg hτ z huv)
    exact smooth_chosen_horizontal_root hR.contDiffAt hn hL.continuous.continuousAt hEq
      (hP.trans_le hD).ne'
  exact ⟨q,hq,hClose,hEq,hLip,fun z => by
    have s : 0 ≤ (A+τ*B)/(Λ-τ*B) := div_nonneg (add_nonneg hA (mul_nonneg hτ hB)) hP.le
    simpa only [Real.coe_toNNReal _ s] using (norm_fderiv_le_of_lipschitz ℝ (x₀:=z) hL)⟩

#print axioms smooth_chosen_horizontal_root
#print axioms ExpandingSheetBounds.smooth_inverse_sheet

end
end BasinCrisis
