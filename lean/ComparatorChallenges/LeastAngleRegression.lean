/- Frozen reference for family 046. Keep separate from the candidate import graph. -/
import NT.StatisticsAndLearning.LeastAngleRegression.Statement

namespace LastLasso

open MeasureTheory Filter Set
open scoped Topology BigOperators

noncomputable section

/-- The strict finite bound holds in an open neighborhood, and for each
experiment in that neighborhood the fit used in its covariance is almost
surely the actual last Lasso fit with exactly two nonzero coefficients. -/
theorem lastTwo_robust_witness : ArchivedNeighborhood := by
  unfold ArchivedNeighborhood
  have hu : {x : FamilyPoint | 25000<familyCovariance (1/1000000) x} ∈
      𝓝 (atDesign (shiftedMean (1/1000000))) := familyCovariance_gt_25000_near
  obtain ⟨U,hU,hOpen,hMem⟩ := mem_nhds_iff.mp hu
  refine ⟨U,hOpen,hMem,fun x hx => ⟨hU hx,?_⟩⟩
  exact familySelected_exact_ae x.1 x.2 (show (0:ℝ)<1/1000000 by norm_num)

/-- The covariance approximation at the source's last size-two model
can fail by more than 25,000 minus two. The concrete design is full rank,
centered and normalized, and the failure is unbounded as noise decreases. -/
theorem lars_lastTwo_source_result : ArchivedCounterexample := by
  unfold ArchivedCounterexample
  exact ⟨design_full_rank,fun i => ⟨design_centered i,design_unit i⟩,
    lastTwo_covariance_gt_25000,lastTwo_global_divergence.1,lastTwo_global_divergence.2,
    fun _ hσ => distinctKnotEvents_ae hσ⟩

#print axioms lars_lastTwo_source_result
#print axioms lastTwo_robust_witness

end
end LastLasso
