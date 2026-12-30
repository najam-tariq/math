import NT.GeometryAndTopology.LengthContinuation.ExplicitData
import NT.GeometryAndTopology.LengthContinuation.PeripheralFrame
import NT.GeometryAndTopology.LengthContinuation.MetricBridge
import Mathlib.Analysis.Complex.CauchyIntegral

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups UpperHalfPlane

noncomputable section

abbrev UnitInterval := Set.Icc (0:ℝ) 1

def startTime : UnitInterval := ⟨0,by norm_num⟩
def endTime : UnitInterval := ⟨1,by norm_num⟩

def Bpath (u : UnitInterval) : SLC :=
  twist explicitB (pathT bb₀ bb₂ u.val) (pathT_ne bb₀_pos bb₂_pos u.property)

theorem Bpath_coords (u : UnitInterval) :
    (Bpath u).val = rawTwist bb₀ bb₁ bb₁ bb₂ (pathT bb₀ bb₂ u.val) := by
  unfold Bpath explicitB
  rw [twist_entries]

theorem Bpath_continuous : Continuous (fun u => (Bpath u).val) := by
  have h : Continuous (fun u : UnitInterval => pathT bb₀ bb₂ u.val) :=
    (continuous_pathT bb₀ bb₂).comp continuous_subtype_val
  have hg : ∀ u : UnitInterval, pathT bb₀ bb₂ u.val ∈ {t : ℂ | t ≠ 0} :=
    fun u => pathT_ne bb₀_pos bb₂_pos u.property
  have hb : ContinuousOn
      (fun u : UnitInterval => rawTwist bb₀ bb₁ bb₁ bb₂ (pathT bb₀ bb₂ u.val)) univ :=
    (continuous_rawTwistOn _ _ _ _).comp h.continuousOn (fun x _ => hg x)
  have he : (fun u => (Bpath u).val) =
      (fun u : UnitInterval=>rawTwist bb₀ bb₁ bb₁ bb₂ (pathT bb₀ bb₂ u.val)) :=
    funext Bpath_coords
  rw [he,←continuousOn_univ]
  exact hb

theorem Bpath_start : Bpath startTime=explicitB := by
  apply Subtype.ext
  rw [Bpath_coords]
  simp [startTime,rawTwist,explicitB,initialB]

theorem Bpath_comm (u : UnitInterval) :
    comm explicitA (Bpath u)=comm explicitA explicitB := by
  apply comm_twist

theorem Bpath_irreducible (u : UnitInterval) (v : Fin 2→ℂ) (c d : ℂ)
    (ha : explicitA.val.mulVec v=c • v) (hb : (Bpath u).val.mulVec v=d • v) : v=0 := by
  have hq : (bb₁:ℂ) ≠ 0 := by exact_mod_cast bb₁_pos.ne'
  exact twisted_irreducible ev_ne (pathT_ne bb₀_pos bb₂_pos u.property)
    bb_det ev_ne_inv hq hq v c d ha hb

def fixedPeripheralVector : Fin 2 → ℂ := frameVector (comm explicitA explicitB)

theorem Bpath_fixed_frame :
    fixedPeripheralVector ≠ 0 ∧ ∀ u : UnitInterval,
      (comm explicitA (Bpath u)).val.mulVec fixedPeripheralVector =
          (-1:ℂ) • fixedPeripheralVector ∧
        ∀ v : Fin 2→ℂ, ∀ c : ℂ, (comm explicitA (Bpath u)).val.mulVec v=c • v →
          ∃ k : ℂ, v=k • fixedPeripheralVector := by
  refine ⟨frameVector_ne _ explicit_comm_noncentral_entry,?_⟩
  intro u
  rw [Bpath_comm]
  exact ⟨frameVector_eigen _ explicit_comm_trace,
    peripheral_frame_unique _ explicit_comm_trace explicit_comm_noncentral_entry⟩

theorem Bpath_end_trace : trace (Bpath endTime).val=0 := by
  unfold Bpath explicitB
  rw [trace_twist]
  change (bb₀:ℂ)*pathT bb₀ bb₂ 1 + (bb₂:ℂ)*(pathT bb₀ bb₂ 1)⁻¹=0
  rw [pathT_one]
  exact end_trace_zero bb₀_pos bb₂_pos

theorem Bpath_end_projective_order_two :
    (project (Bpath endTime))^2=1 ∧ project (Bpath endTime)≠1 := by
  refine ⟨project_square_of_trace_zero _ Bpath_end_trace,
    project_not_one _ ev_ne ev_ne_inv ?_⟩
  rw [Bpath_coords]
  change (bb₁:ℂ)*(pathT bb₀ bb₂ 1)⁻¹ ≠ 0
  rw [pathT_one]
  have hq : (bb₁:ℂ)≠0 := by exact_mod_cast bb₁_pos.ne'
  exact mul_ne_zero hq (inv_ne_zero (tEnd_ne bb₀_pos bb₂_pos))

theorem Bpath_end_nonfaithful :
    ¬ Function.Injective (representation explicitA (Bpath endTime)) :=
  endpoint_nonfaithful _ _ Bpath_end_trace

theorem analytic_scalar : AnalyticOnNhd ℂ lengthOnHalfPlane rightHalf :=
  holomorphic_scalar.analyticOnNhd open_rightHalf

theorem real_base_value :
    matrixLength explicitA.val = ((2*Real.log ev:ℝ):ℂ) := by
  have h : traceSq explicitA.val=(((ev+ev⁻¹)^2:ℝ):ℂ) := by
    rw [traceSq,explicitA.property,div_one,explicit_traceA,ev_trace]
    norm_num
  unfold matrixLength
  rw [h]
  exact positive_real_length ev_gt_one

/-- The open ambient chart, the exact fixed holomorphic value,
the fixed peripheral frame, and the nonfaithful endpoint. This statement
does not build a hyperbolic marked surface quotient. -/
theorem checked_matrix_continuation :
    IsOpen matrixChart ∧ DifferentiableOn ℂ matrixLength matrixChart ∧
    explicitA.val ∈ matrixChart ∧
    Continuous (fun u => (Bpath u).val) ∧
    Bpath startTime=explicitB ∧
    matrixLength explicitA.val = ((2*Real.log ev:ℝ):ℂ) ∧
    (∀ u, comm explicitA (Bpath u)=comm explicitA explicitB) ∧
    ¬ Function.Injective (representation explicitA (Bpath endTime)) :=
  ⟨isOpen_matrixChart,holomorphic_matrix,explicit_chart,Bpath_continuous,
    Bpath_start,real_base_value,Bpath_comm,Bpath_end_nonfaithful⟩

#print axioms checked_matrix_continuation
#print axioms Bpath_fixed_frame
#print axioms Bpath_end_projective_order_two
#print axioms analytic_scalar

end
end FGLength
