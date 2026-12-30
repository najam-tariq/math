import Witness.LanfordSmoothExpandingLine
import Witness.LanfordResidualRange

namespace FeigenbaumTangency
open Set
noncomputable section

/-- The completed real return, after subtracting a real
scalar outside the leading bound, has closed range. -/
theorem LanfordBranchSetup.realJetLinearReturn_residual_closed_range
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {lam : ℝ} (hLam : (3:ℝ)/5 < |lam|) :
    IsClosed (Set.range (fun x : CompletedOldRealJets 4 => B.realJetLinearReturn 4 x-lam • x)) := by
  obtain ⟨C,hC,hWeak⟩ := B.realJetLinearReturn_strong_weak H
  let X := CompletedOldRealJets 4
  let Y := OldRealJetTuple
  let A : X→L[ℝ] X := B.realJetLinearReturn 4
  let P : X→L[ℝ] Y := oldRealLowerProjection
  letI : CompleteSpace X := completedOldRealJets_completeSpace 4
  have hh : ∀ x : X, ‖A x‖≤((3:ℝ)/5)*‖x‖+C*‖P x‖ := hWeak
  exact @isClosed_range_residual_of_compact_weak X Y
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4) inferInstance
    inferInstance (by
      have h := completedOldRealJets_completeSpace 4
      exact h) A P oldRealLowerProjection_isCompactOperator (3/5) C lam hC hLam hh

#print axioms LanfordBranchSetup.realJetLinearReturn_residual_closed_range
end
end FeigenbaumTangency
