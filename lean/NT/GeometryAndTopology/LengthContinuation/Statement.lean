import NT.GeometryAndTopology.LengthContinuation.TileVolume
import NT.GeometryAndTopology.LengthContinuation.IntegralDiscreteness

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups Matrix.Norms.Elementwise UpperHalfPlane ENNReal

noncomputable section

def pairChart : Set (M2×M2) := {P | P.1∈matrixChart}

def pairLength (P : M2×M2) : ℂ := matrixLength P.1

def pairPath (u : UnitInterval) : M2×M2 := (explicitA.val,(Bpath u).val)

theorem open_pairChart : IsOpen pairChart := isOpen_matrixChart.preimage continuous_fst

theorem holomorphic_pairChart : DifferentiableOn ℂ pairLength pairChart :=
  holomorphic_matrix.comp differentiable_fst.differentiableOn fun _ h=>h

theorem continuous_pairPath : Continuous pairPath :=
  continuous_const.prodMk Bpath_continuous

theorem pairPath_mem_chart (u : UnitInterval) : pairPath u∈pairChart :=
  explicit_chart

theorem chart_value_all_along (u : UnitInterval) :
    pairLength (pairPath u) =
      ((dist UpperHalfPlane.I (diagReal ev (by linarith [ev_gt_one]) • UpperHalfPlane.I) : ℝ):ℂ) := by
  change matrixLength explicitA.val = _
  rw [real_base_value,(hyperbolic_length ev_gt_one).2]

/-- Exact two-matrix continuation and projective endpoint obstruction.
The analytic structure of the published framed moduli space is not
identified with this ambient matrix presentation in this declaration. -/
theorem matrix_path_witness :
    IsOpen pairChart ∧ DifferentiableOn ℂ pairLength pairChart ∧
      Continuous pairPath ∧ (∀ u, pairPath u∈pairChart) ∧
      Function.Injective (representation explicitA (Bpath startTime)) ∧
      ¬ Function.Injective (representation explicitA (Bpath endTime)) :=
  ⟨open_pairChart,holomorphic_pairChart,continuous_pairPath,pairPath_mem_chart,
    start_to_end_faithfulness.1,start_to_end_faithfulness.2⟩

#print axioms matrix_path_witness
#print axioms chart_value_all_along
#print axioms real_start_finite_area_cover
#print axioms Bpath_fixed_frame
#print axioms Bpath_end_projective_order_two

end
end FGLength
