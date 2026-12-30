import Witness.LanfordDepth32ThroughTwentySeven
import Witness.LanfordDepth32CrossingReduction
import Witness.LanfordDepth32Replay27To32Left
import Witness.LanfordDepth32Replay27To32Middle
import Witness.LanfordDepth32Replay27To32Right
import Witness.LanfordDepth32Mid27Check
import Witness.LanfordDepth32Mid28Check
import Witness.LanfordDepth32Mid29Check
import Witness.LanfordDepth32Mid30Check
import Witness.LanfordDepth32Mid31Check

namespace FeigenbaumTangency
open Set
noncomputable section
namespace LanfordGrid.Depth32

/-- The frozen midpoint tube for each exterior input, including its
complete derivative bound from the sixteen finite checks. -/
theorem exterior_midpoint_checked (k : ℕ) (hk : 19≤k) (hk' : k<24) :
    ∃ t : ForwardGridTube, t.coeff=Path.middle.row k ∧ t.error=Path.middle.radius k ∧
      t.Guards ∧ ∀ j<16, t.columnSize j≤6*unit := by
  interval_cases k
  · exact ⟨Depth32Mid27.testTube,by decide +kernel,by decide +kernel,
      Depth32Mid27.testTube_guards,Depth32Mid27.testTube_columns⟩
  · exact ⟨Depth32Mid28.testTube,by decide +kernel,by decide +kernel,
      Depth32Mid28.testTube_guards,Depth32Mid28.testTube_columns⟩
  · exact ⟨Depth32Mid29.testTube,by decide +kernel,by decide +kernel,
      Depth32Mid29.testTube_guards,Depth32Mid29.testTube_columns⟩
  · exact ⟨Depth32Mid30.testTube,by decide +kernel,by decide +kernel,
      Depth32Mid30.testTube_guards,Depth32Mid30.testTube_columns⟩
  · exact ⟨Depth32Mid31.testTube,by decide +kernel,by decide +kernel,
      Depth32Mid31.testTube_guards,Depth32Mid31.testTube_columns⟩

/-- The three late paths use individual point residuals and integer
budgets, not an enlargement of their smaller endpoint radii. -/
theorem Path.exterior_point_checked (p : Path) (k : ℕ) (hk : 19≤k) (hk' : k<24) :
    ∃ c, Point.StepCheck c (p.row k) (p.row (k+1)) ∧
      6*p.radius k+10*(Point.value c (p.row k)).radius≤p.radius (k+1) := by
  cases p <;> interval_cases k
  · exact ⟨_,Left.Step27.checkedPoint,Left.Step27.checkedBudget⟩
  · exact ⟨_,Left.Step28.checkedPoint,Left.Step28.checkedBudget⟩
  · exact ⟨_,Left.Step29.checkedPoint,Left.Step29.checkedBudget⟩
  · exact ⟨_,Left.Step30.checkedPoint,Left.Step30.checkedBudget⟩
  · exact ⟨_,Left.Step31.checkedPoint,Left.Step31.checkedBudget⟩
  · exact ⟨_,Middle.Step27.checkedPoint,Middle.Step27.checkedBudget⟩
  · exact ⟨_,Middle.Step28.checkedPoint,Middle.Step28.checkedBudget⟩
  · exact ⟨_,Middle.Step29.checkedPoint,Middle.Step29.checkedBudget⟩
  · exact ⟨_,Middle.Step30.checkedPoint,Middle.Step30.checkedBudget⟩
  · exact ⟨_,Middle.Step31.checkedPoint,Middle.Step31.checkedBudget⟩
  · exact ⟨_,Right.Step27.checkedPoint,Right.Step27.checkedBudget⟩
  · exact ⟨_,Right.Step28.checkedPoint,Right.Step28.checkedBudget⟩
  · exact ⟨_,Right.Step29.checkedPoint,Right.Step29.checkedBudget⟩
  · exact ⟨_,Right.Step30.checkedPoint,Right.Step30.checkedBudget⟩
  · exact ⟨_,Right.Step31.checkedPoint,Right.Step31.checkedBudget⟩

theorem lanford_depth32_remaining_checks : RemainingChecks := by
  intro p k _ hk
  by_cases h : k<19
  · obtain ⟨n,hStep⟩ := p.checked_until_nineteen k h
    exact ⟨6,10*((Point.value n (p.row k)).radius:ℝ)/(unit:ℝ),hStep.sound⟩
  · have hn := le_of_not_gt h
    obtain ⟨c,hCoeff,hError,hGuards,hCols⟩ := exterior_midpoint_checked k hn hk
    obtain ⟨n,hStep,hBudget⟩ := p.exterior_point_checked k hn hk
    have hCover := p.shared_ball k hk.le
    rw [←hCoeff,←hError] at hCover
    have hS := hStep.sound_in_shared_tube c hGuards (by decide : (2:ℤ)≤6) hCols hCover hBudget
    exact ⟨(6:ℝ),10*((Point.value n (p.row k)).radius:ℝ)/(unit:ℝ),hS⟩

/-- An exact first endpoint zero at the thirty-second return on the
certified expanding seed. The theorem does not identify this selected
seed with any external signed time family. -/
theorem lanford_depth32_first_endpoint_zero :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∃ s∈Ioo lanfordDepth32Low lanfordDepth32High,
      let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
      lanfordRealCoeffMap (u 32) 1=0 ∧
      (∀ n<32, lanfordRealCoeffMap (u n) 1<0) ∧
      (∀ n<32, EqOn (lanfordRealCoeffMap (u (n+1)))
        (normalizedRealReturn (lanfordRealCoeffMap (u n))) (Icc (-1:ℝ) 1)) ∧
      ∀ k≤24, EqOn (lanfordRealCoeffMap (u (k+8)))
        ((normalizedRealReturn^[k]) (lanfordRealCoeffMap (u 8))) (Icc (-1:ℝ) 1) :=
  lanford_depth32_crossing_of_remaining_checks lanford_depth32_remaining_checks

#print axioms exterior_midpoint_checked
#print axioms Path.exterior_point_checked
#print axioms lanford_depth32_remaining_checks
#print axioms lanford_depth32_first_endpoint_zero

end LanfordGrid.Depth32
end
end FeigenbaumTangency
