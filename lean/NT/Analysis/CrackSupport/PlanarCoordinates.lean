import NT.Analysis.CrackSupport.CrackCoarea
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

/-- Cartesian product coordinates for the actual Euclidean plane. -/
def pointEquiv : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

@[simp] theorem pointEquiv_apply (x y : ℝ) : pointEquiv (x,y) = point x y := rfl

theorem pointEquiv_volume : MeasurePreserving pointEquiv ((volume : Measure ℝ).prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- Physical rectangle defined by its Euclidean coordinate projections. -/
def planeRect (J K : Set ℝ) : Set Plane := {z | coordCLM 0 z ∈ J ∧ coordCLM 1 z ∈ K}

@[simp] theorem point_mem_planeRect {J K : Set ℝ} {x y : ℝ} :
    point x y ∈ planeRect J K ↔ x ∈ J ∧ y ∈ K := Iff.rfl

theorem preimage_pointEquiv_planeRect (J K : Set ℝ) : pointEquiv ⁻¹' planeRect J K = J ×ˢ K := by
  ext ⟨x,y⟩
  rfl

theorem planeRect_measurable {J K : Set ℝ} (hJ : MeasurableSet J) (hK : MeasurableSet K) :
    MeasurableSet (planeRect J K) := ((coordCLM 0).continuous.measurable hJ).inter
      ((coordCLM 1).continuous.measurable hK)

theorem pointEquiv_volume_restrict {J K : Set ℝ} (hJ : MeasurableSet J) (hK : MeasurableSet K) :
    MeasurePreserving pointEquiv ((volume.restrict J).prod (volume.restrict K)) (volume.restrict (planeRect J K)) := by
  rw [Measure.prod_restrict]
  refine ⟨pointEquiv.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply pointEquiv.measurable hs, Measure.restrict_apply (pointEquiv.measurable hs), Measure.restrict_apply hs]
  have he : pointEquiv ⁻¹' s ∩ J ×ˢ K = pointEquiv ⁻¹' (s ∩ planeRect J K) := by
    rw [preimage_inter, preimage_pointEquiv_planeRect]
  rw [he]
  exact pointEquiv_volume.measure_preimage (hs.inter (planeRect_measurable hJ hK)).nullMeasurableSet

private theorem unitSquare_open : IsOpen unitSquare :=
  (isOpen_Ioo.preimage (coordCLM 0).continuous).inter (isOpen_Ioo.preimage (coordCLM 1).continuous)

/-- The closed carrier, before intersecting the cracks with the open square. -/
def CrackSystem.closedCarrier (S : CrackSystem) : Set Plane :=
  (↑S.isolated : Set Plane) ∪ ⋃ j, (S.arc j).map '' Icc 0 1

theorem CrackSystem.isClosed_carrier (S : CrackSystem) : IsClosed S.closedCarrier :=
  S.isolated.finite_toSet.isClosed.union (isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (S.arc i).continuous).isClosed)

theorem AdmissiblePair.isOpen_intact (P : AdmissiblePair) : IsOpen (unitSquare \ P.cracks.cut) := by
  have he : unitSquare \ P.cracks.cut = unitSquare \ P.cracks.closedCarrier := by
    ext z
    change (z ∈ unitSquare ∧ ¬ (z ∈ unitSquare ∧ z ∈ P.cracks.closedCarrier)) ↔
      (z ∈ unitSquare ∧ z ∉ P.cracks.closedCarrier)
    tauto
  rw [he]
  exact unitSquare_open.sdiff P.cracks.isClosed_carrier

theorem CrackSystem.cut_measurable (S : CrackSystem) : MeasurableSet S.cut :=
  unitSquare_open.measurableSet.inter S.isClosed_carrier.measurableSet

theorem AdmissiblePair.fit_differentiableAt_intact (P : AdmissiblePair) {z : Plane}
    (hz : z ∈ unitSquare \ P.cracks.cut) : DifferentiableAt ℝ P.fit z :=
  (P.differentiable z hz).differentiableAt (P.isOpen_intact.mem_nhds hz)

theorem point_vertical_affine (x y : ℝ) : point x y = point x 0 + y • point 0 1 := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [point]

private theorem point_horizontal_affine (x y : ℝ) : point x y = point 0 y + x • point 1 0 := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [point]

theorem point_vertical_hasDerivAt (x y : ℝ) : HasDerivAt (point x) (point 0 1) y := by
  have he := ((hasDerivAt_id y).smul_const (point 0 1)).const_add (point x 0)
  simp only [id_eq,one_smul,←point_vertical_affine] at he
  exact he

theorem point_horizontal_hasDerivAt (x y : ℝ) : HasDerivAt (fun t => point t y) (point 1 0) x := by
  have he := ((hasDerivAt_id x).smul_const (point 1 0)).const_add (point 0 y)
  simp only [id_eq,one_smul,←point_horizontal_affine] at he
  exact he

/-- Actual first-coordinate derivative, zeroed on the crack and off the
square. This value of the mask does not assert that the fit is regular there. -/
def AdmissiblePair.horizontalDerivative (P : AdmissiblePair) : Plane → ℝ :=
  (unitSquare \ P.cracks.cut).indicator (fun z => fderiv ℝ P.fit z (point 1 0))

/-- Actual second-coordinate derivative with the same zero mask. -/
def AdmissiblePair.verticalDerivative (P : AdmissiblePair) : Plane → ℝ :=
  (unitSquare \ P.cracks.cut).indicator (fun z => fderiv ℝ P.fit z (point 0 1))

theorem AdmissiblePair.horizontalDerivative_measurable (P : AdmissiblePair) : Measurable P.horizontalDerivative :=
  (measurable_fderiv_apply_const ℝ P.fit _).indicator P.isOpen_intact.measurableSet

theorem AdmissiblePair.verticalDerivative_measurable (P : AdmissiblePair) : Measurable P.verticalDerivative :=
  (measurable_fderiv_apply_const ℝ P.fit _).indicator P.isOpen_intact.measurableSet

theorem AdmissiblePair.vertical_fit_hasDerivAt (P : AdmissiblePair) {x y : ℝ}
    (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    HasDerivAt (fun t => P.fit (point x t)) (P.verticalDerivative (point x y)) y := by
  rw [AdmissiblePair.verticalDerivative, indicator_of_mem hz]
  exact (P.fit_differentiableAt_intact hz).hasFDerivAt.comp_hasDerivAt y (point_vertical_hasDerivAt x y)

theorem AdmissiblePair.horizontal_fit_hasDerivAt (P : AdmissiblePair) {x y : ℝ}
    (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    HasDerivAt (fun t => P.fit (point t y)) (P.horizontalDerivative (point x y)) x := by
  rw [AdmissiblePair.horizontalDerivative, indicator_of_mem hz]
  exact (P.fit_differentiableAt_intact hz).hasFDerivAt.comp_hasDerivAt x (point_horizontal_hasDerivAt x y)

/-- Exact relation to the gradient density used in the original planar energy. -/
theorem AdmissiblePair.dirichletDensity_eq_components (P : AdmissiblePair) {x y : ℝ}
    (hz : point x y ∈ unitSquare \ P.cracks.cut) :
    dirichletDensity P.fit (point x y) =
      (P.horizontalDerivative (point x y))^2 + (P.verticalDerivative (point x y))^2 := by
  change (deriv (fun a => P.fit (point a y)) x)^2 + (deriv (fun b => P.fit (point x b)) y)^2 = _
  rw [(P.horizontal_fit_hasDerivAt hz).deriv, (P.vertical_fit_hasDerivAt hz).deriv]

#print axioms pointEquiv_volume_restrict
#print axioms AdmissiblePair.dirichletDensity_eq_components

end
end MumfordShah
