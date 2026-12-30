import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticStrip
import NT.DynamicalSystems.BasinCrisis.NewtonCauchy

namespace BasinCrisis

open Set Function

noncomputable section

theorem stripExtend_add_all {s : ℝ} (f g : StripFunction s) :
    stripExtend (f+g) = stripExtend f + stripExtend g := by
  classical
  funext z
  by_cases hz : z ∈ fourierStrip s
  · simp only [Pi.add_apply, stripExtend_apply _ hz, BoundedContinuousFunction.add_apply]
  · simp only [stripExtend, dif_neg hz, Pi.add_apply, add_zero]

theorem stripExtend_smul_all {s : ℝ} (a : ℂ) (f : StripFunction s) :
    stripExtend (a • f) = a • stripExtend f := by
  classical
  funext z
  by_cases hz : z ∈ fourierStrip s
  · simp only [Pi.smul_apply, stripExtend_apply _ hz, BoundedContinuousFunction.smul_apply]
  · simp only [stripExtend, dif_neg hz, Pi.smul_apply, smul_zero]

private theorem newtonDerivAt {s : ℝ} (f : NewtonAnalytic s) {z : ℂ} (hz : z ∈ fourierStrip s) :
    HasDerivAt (stripExtend f.val) (deriv (stripExtend f.val) z) z :=
  (f.property.1.differentiableAt ((isOpen_fourierStrip s).mem_nhds hz)).hasDerivAt

/-- Complex differentiation from one positive-width analytic strip
to a strictly narrower strip. Periodicity is checked on the derivative
itself, rather than assumed for an independently chosen bounded
representative. -/
def newtonAnalyticDerivative {R s : ℝ} (h : s < R) : NewtonAnalytic R →ₗ[ℂ] NewtonAnalytic s where
  toFun f := by
    let g := fun z : fourierStrip s => deriv (stripExtend f.val) z
    let C := ‖f.val‖ / ((R-s)/2)
    have hg : DifferentiableOn ℂ (deriv (stripExtend f.val)) (fourierStrip R) :=
      f.property.1.deriv (isOpen_fourierStrip R)
    have hmem : fourierStrip s ⊆ fourierStrip R := fun _ hz => lt_trans hz h
    have hcont : Continuous g := (hg.mono hmem).continuousOn.restrict
    have hc (z : fourierStrip s) : ‖g z‖ ≤ C :=
      newton_strip_derivative_bound h f.property.1
        (fun w hw => by rw [stripExtend_apply _ hw]; exact f.val.norm_coe_le_norm _) z.property.le
    let G := BoundedContinuousFunction.ofNormedAddCommGroup g hcont C hc
    refine ⟨G, (hg.mono hmem).congr ?_, ?_⟩
    · intro z hz
      rw [stripExtend_apply _ hz]
      rfl
    · intro z
      let u : ℂ := z
      have hu : u ∈ fourierStrip R := hmem z.property
      have hu' : u + 1 ∈ fourierStrip R := by simpa using strip_real_add_mem hu 1
      have hh : HasDerivAt (fun w : ℂ => w+1) 1 u := by
        simpa only [id_eq] using (hasDerivAt_id u).add_const 1
      have hA : HasDerivAt (fun w : ℂ => stripExtend f.val (w+1))
          (deriv (stripExtend f.val) (u+1)) u := by
        simpa only [Function.comp_def, mul_one] using (newtonDerivAt f hu').comp u hh
      have he : (fun w : ℂ => stripExtend f.val (w+1)) = stripExtend f.val :=
        funext (stripExtend_periodic f.property.2)
      rw [he] at hA
      exact hA.unique (newtonDerivAt f hu)
  map_add' f g := by
    apply Subtype.ext
    ext z
    change deriv (stripExtend ((f+g).val)) (z:ℂ) =
      deriv (stripExtend f.val) (z:ℂ) + deriv (stripExtend g.val) (z:ℂ)
    rw [show (f+g).val = f.val+g.val from rfl, stripExtend_add_all, deriv_add]
    · exact (newtonDerivAt f (lt_trans z.property h)).differentiableAt
    · exact (newtonDerivAt g (lt_trans z.property h)).differentiableAt
  map_smul' a f := by
    apply Subtype.ext
    ext z
    change deriv (stripExtend ((a • f).val)) (z:ℂ) = a • deriv (stripExtend f.val) (z:ℂ)
    rw [show (a • f).val = a • f.val from rfl, stripExtend_smul_all, deriv_const_smul]
    exact (newtonDerivAt f (lt_trans z.property h)).differentiableAt

theorem newtonAnalyticDerivative_apply {R s : ℝ} (h : s < R) (f : NewtonAnalytic R) (z : fourierStrip s) :
    (newtonAnalyticDerivative h f).val z = deriv (stripExtend f.val) (z : ℂ) := rfl

theorem newtonAnalyticDerivative_bound {R s : ℝ} (h : s < R) (f : NewtonAnalytic R) :
    ‖(newtonAnalyticDerivative h f).val‖ ≤ ‖f.val‖ / ((R-s)/2) := by
  have hb : 0 ≤ ‖f.val‖ / ((R-s)/2) := div_nonneg (norm_nonneg _) (half_pos (sub_pos.mpr h)).le
  apply (BoundedContinuousFunction.norm_le hb).2
  intro z
  rw [newtonAnalyticDerivative_apply]
  exact newton_strip_derivative_bound h f.property.1
    (fun w hw => by rw [stripExtend_apply _ hw]; exact f.val.norm_coe_le_norm _) z.property.le

#print axioms newtonAnalyticDerivative_apply
#print axioms newtonAnalyticDerivative_bound

end
end BasinCrisis
