/- Frozen reference for family 024. Keep separate from the candidate import graph. -/
import NT.GeometryAndTopology.LagrangianEnds.LocalTangent
import NT.GeometryAndTopology.LagrangianEnds.AxisLimit
import NT.GeometryAndTopology.LagrangianEnds.PlaneLift

open Set Filter Topology Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace FGEnds

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local analytic data at the regular point of the product of end
character spaces. The two matrix functions are local determinant-one
lifts of evaluation of the same marked page generator on the two ends.
A smooth local extension from lifted generator tuples encodes smoothness
of the marked character quotient at this point. No velocity relation or
second-order obstruction is a field of this structure. -/
structure SmoothEndChart (B : GeometricBook) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  chart : OpenPartialHomeomorph EndClasses V
  base_source : endPlane B 0 ∈ chart.source
  source_in_target : ∀ a ∈ chart.source, ∀ e, a e ∈ B.target e
  tupleChart : (LiftSlot → Mat) → V
  tupleChart_diff : DifferentiableAt ℝ tupleChart (matrixPlane B 0)
  tupleChart_agrees : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
    tupleChart (matrixPlane B p) = chart (endPlane B p)
  eval12 : V → SL
  eval23 : V → SL
  eval12_center : eval12 (chart (endPlane B 0)) = 1
  eval23_center : eval23 (chart (endPlane B 0)) = 1
  eval12_diff : DifferentiableAt ℝ (fun w => (eval12 w).val) (chart (endPlane B 0))
  eval23_diff : DifferentiableAt ℝ (fun w => (eval23 w).val) (chart (endPlane B 0))
  eval12_trace : ∀ a ∈ chart.source, squaredSL (eval12 (chart a)) = endTrace true (a 0)
  eval23_trace : ∀ a ∈ chart.source, squaredSL (eval23 (chart a)) = endTrace false (a 1)

variable {B : GeometricBook}

def SmoothEndChart.localImage (C : SmoothEndChart B V) : Set V :=
  C.chart '' (imageEnds B ∩ C.chart.source)

def SmoothEndChart.center (C : SmoothEndChart B V) : V :=
  C.chart (endPlane B 0)

theorem SmoothEndChart.trace_relation (C : SmoothEndChart B V) {w : V}
    (hw : w ∈ C.localImage) : squaredSL (C.eval12 w) - squaredSL (C.eval23 w) = 0 := by
  obtain ⟨p,⟨hp,hd⟩,rfl⟩ := hw
  rw [C.eval12_trace p hd,C.eval23_trace p hd]
  exact discrepancy_on_image B hp

noncomputable def scalarLine (u : ℝ × ℝ) (t : ℝ) := t • u

theorem scalarLine_deriv (u : ℝ × ℝ) : HasDerivAt (scalarLine u) u 0 := by
  simpa only [scalarLine,one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u

noncomputable def SmoothEndChart.curve (C : SmoothEndChart B V) (u : ℝ × ℝ) (t : ℝ) :=
  C.chart (endPlane B (scalarLine u t))

@[simp] theorem SmoothEndChart.curve_zero (C : SmoothEndChart B V) (u : ℝ × ℝ) :
    C.curve u 0 = C.center := by simp [SmoothEndChart.curve,scalarLine,SmoothEndChart.center]

theorem SmoothEndChart.plane_diff (C : SmoothEndChart B V) :
    DifferentiableAt ℝ (fun p => C.chart (endPlane B p)) 0 := by
  have h : (fun p => C.tupleChart (matrixPlane B p)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      (fun p => C.chart (endPlane B p)) := C.tupleChart_agrees
  exact (C.tupleChart_diff.comp 0 (matrixPlane_diff B)).congr_of_eventuallyEq h.symm

theorem SmoothEndChart.plane_near (C : SmoothEndChart B V) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), endPlane B p ∈ C.chart.source :=
  (endPlane_continuous B).continuousAt.eventually (C.chart.open_source.mem_nhds C.base_source)

theorem SmoothEndChart.curve_deriv (C : SmoothEndChart B V) (u : ℝ × ℝ) :
    HasDerivAt (C.curve u)
      (fderiv ℝ (fun p => C.chart (endPlane B p)) 0 u) 0 :=
  C.plane_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (scalarLine_deriv u)
    (zero_smul ℝ u).symm

theorem SmoothEndChart.curve_near (C : SmoothEndChart B V) (u : ℝ × ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), endPlane B (scalarLine u t) ∈ C.chart.source := by
  have h := (scalarLine_deriv u).continuousAt.tendsto
  rw [show scalarLine u 0 = 0 by simp [scalarLine]] at h
  exact h.eventually C.plane_near

variable [LocPathConnectedSpace (Rep Page (PS × PS))]

theorem SmoothEndChart.diagonal_realized (C : SmoothEndChart B V) :
    ∀ u : ℝ × ℝ, (u = (1,1) ∨ u = (1,-1)) →
      Realized C.localImage C.center (fderiv ℝ (fun p => C.chart (endPlane B p)) 0 u) := by
  intro u hu
  refine ⟨C.curve u,C.curve_zero u,C.curve_deriv u,?_⟩
  filter_upwards [C.curve_near u] with t ht
  refine ⟨endPlane B (scalarLine u t),⟨?_,ht⟩,rfl⟩
  rcases hu with rfl | rfl
  · simpa [scalarLine] using (diagonals_in_image B t).1
  · simpa [scalarLine] using (diagonals_in_image B t).2

/-- The actual end image cannot be flattened to a smooth embedded
submanifold in a smooth chart at the common end value. -/
theorem not_embedded_end_image (C : SmoothEndChart B V) :
    ¬ Nonempty (EmbeddedAt C.localImage C.center) := by
  rintro ⟨H⟩
  let L := fderiv ℝ (fun p => C.chart (endPlane B p)) 0
  have h1 : Realized C.localImage C.center (L (1,1)) := C.diagonal_realized _ (Or.inl rfl)
  have h2 : Realized C.localImage C.center (L (1,-1)) := C.diagonal_realized _ (Or.inr rfl)
  obtain ⟨a,ha0,ha,haS⟩ := H.realized_add h1 h2
  have hadd : L (1,1) + L (1,-1) = L (2,0) := by
    rw [← map_add]
    congr 1
    ext <;> norm_num
  rw [hadd] at ha
  let b := C.curve (2,0)
  have hb0 : b 0 = C.center := C.curve_zero _
  have hb : HasDerivAt b (L (2,0)) 0 := C.curve_deriv _
  let U := fderiv ℝ (fun w => (C.eval12 w).val) C.center (L (2,0))
  let W := fderiv ℝ (fun w => (C.eval23 w).val) C.center (L (2,0))
  have ha12 : HasDerivAt (fun t => (C.eval12 (a t)).val) U 0 :=
    C.eval12_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha ha0.symm
  have ha23 : HasDerivAt (fun t => (C.eval23 (a t)).val) W 0 :=
    C.eval23_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha ha0.symm
  have hb12 : HasDerivAt (fun t => (C.eval12 (b t)).val) U 0 :=
    C.eval12_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb hb0.symm
  have hb23 : HasDerivAt (fun t => (C.eval23 (b t)).val) W 0 :=
    C.eval23_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb hb0.symm
  have hla := paired_trace_limit (C.eval12 ∘ a) (C.eval23 ∘ a) U W
    (by rw [Function.comp_apply,ha0]; exact C.eval12_center)
    (by rw [Function.comp_apply,ha0]; exact C.eval23_center) ha12 ha23
  have hlb := paired_trace_limit (C.eval12 ∘ b) (C.eval23 ∘ b) U W
    (by rw [Function.comp_apply,hb0]; exact C.eval12_center)
    (by rw [Function.comp_apply,hb0]; exact C.eval23_center) hb12 hb23
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (-4*U.det - (-4*W.det))) := by
    apply hla.congr'
    filter_upwards [haS.filter_mono nhdsWithin_le_nhds] with t ht
    simp [Function.comp_apply,C.trace_relation ht]
  have haxis : Tendsto (fun t : ℝ => discrepancy (endPlane B (2*t,0))/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (-4*U.det - (-4*W.det))) := by
    apply hlb.congr'
    filter_upwards [(C.curve_near (2,0)).filter_mono nhdsWithin_le_nhds] with t ht
    have hp : scalarLine (2,0) t = (2*t,0) := by
      change (t*2,t*0) = _
      simp [mul_comm]
    simp only [Function.comp_apply,b,SmoothEndChart.curve,C.eval12_trace _ ht,C.eval23_trace _ ht]
    rw [hp,discrepancy]
  have hzero : (0 : ℂ) = -4*U.det - (-4*W.det) := tendsto_nhds_unique tendsto_const_nhds hz
  have hsix : (16 : ℂ) = -4*U.det - (-4*W.det) := tendsto_nhds_unique (axis_quadratic_limit B) haxis
  exact (by norm_num : (16:ℂ) ≠ 0) (hsix.trans hzero.symm)

#print axioms not_embedded_end_image
end
end FGEnds
