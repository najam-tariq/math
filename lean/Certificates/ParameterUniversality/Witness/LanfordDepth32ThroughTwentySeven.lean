import Witness.LanfordDepth32ThroughSixteen
import Witness.LanfordDepth32Replay16To20Left
import Witness.LanfordDepth32Replay16To20Middle
import Witness.LanfordDepth32Replay16To20Right
import Witness.LanfordDepth32Replay20To24Left
import Witness.LanfordDepth32Replay20To24Middle
import Witness.LanfordDepth32Replay20To24Right
import Witness.LanfordDepth32Replay24To27Left
import Witness.LanfordDepth32Replay24To27Middle
import Witness.LanfordDepth32Replay24To27Right

namespace FeigenbaumTangency
open Function Set
noncomputable section
namespace LanfordGrid.Depth32

/-- The derivative bound from the repaired coefficient ball applies at
the inputs of the first nineteen numerical transitions. -/
theorem Path.checked_until_nineteen (p : Path) (n : ℕ) (hn : n < 19) :
    ∃ truncation, Point.CheckedStep truncation (p.row n) (p.row (n+1)) (p.radius n) (p.radius (n+1)) := by
  by_cases h : n<8
  · exact p.checked_until_eight n h
  · cases p <;> interval_cases n
    · exact ⟨_,Left.Step16.checked⟩
    · exact ⟨_,Left.Step17.checked⟩
    · exact ⟨_,Left.Step18.checked⟩
    · exact ⟨_,Left.Step19.checked⟩
    · exact ⟨_,Left.Step20.checked⟩
    · exact ⟨_,Left.Step21.checked⟩
    · exact ⟨_,Left.Step22.checked⟩
    · exact ⟨_,Left.Step23.checked⟩
    · exact ⟨_,Left.Step24.checked⟩
    · exact ⟨_,Left.Step25.checked⟩
    · exact ⟨_,Left.Step26.checked⟩
    · exact ⟨_,Middle.Step16.checked⟩
    · exact ⟨_,Middle.Step17.checked⟩
    · exact ⟨_,Middle.Step18.checked⟩
    · exact ⟨_,Middle.Step19.checked⟩
    · exact ⟨_,Middle.Step20.checked⟩
    · exact ⟨_,Middle.Step21.checked⟩
    · exact ⟨_,Middle.Step22.checked⟩
    · exact ⟨_,Middle.Step23.checked⟩
    · exact ⟨_,Middle.Step24.checked⟩
    · exact ⟨_,Middle.Step25.checked⟩
    · exact ⟨_,Middle.Step26.checked⟩
    · exact ⟨_,Right.Step16.checked⟩
    · exact ⟨_,Right.Step17.checked⟩
    · exact ⟨_,Right.Step18.checked⟩
    · exact ⟨_,Right.Step19.checked⟩
    · exact ⟨_,Right.Step20.checked⟩
    · exact ⟨_,Right.Step21.checked⟩
    · exact ⟨_,Right.Step22.checked⟩
    · exact ⟨_,Right.Step23.checked⟩
    · exact ⟨_,Right.Step24.checked⟩
    · exact ⟨_,Right.Step25.checked⟩
    · exact ⟨_,Right.Step26.checked⟩

/-- All three paths are enclosed through return twenty-seven. The
midpoint ball controls the earlier signs for the entire bracket. -/
theorem exists_lanford_depth32_through_twenty_seven :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      (∀ s∈I, ∀ n≤27, lanfordRealCoeffMap ((lanfordWeightedReturn^[n]) (Ψ s)) 1<0) ∧
      ∀ s∈I, ∀ p : Path, p=.middle ∨ s=p.amplitude →
        ∀ k≤19,
          ‖(lanfordWeightedReturn^[k+8]) (Ψ s)-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) := by
  obtain ⟨Ψ,hΨ,hEarly,hInit⟩ := exists_lanford_depth32_through_sixteen
  have hAll (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) (p : Path)
      (hP : p=.middle ∨ s=p.amplitude) (k : ℕ) (hk : k≤19) :
      ‖(lanfordWeightedReturn^[k+8]) (Ψ s)-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) := by
    have h0 := (hInit s hs p hP 0 (by norm_num)).1
    simp only [zero_add] at h0
    have hTube : LanfordForwardTube ((lanfordWeightedReturn^[8]) (Ψ s)) p.center
        (fun n => (p.radius n:ℝ)/(unit:ℝ)) 19 := by
      refine ⟨h0,fun n hn => ?_⟩
      obtain ⟨c,h⟩ := p.checked_until_nineteen n hn
      exact ⟨6,10*((Point.value c (p.row n)).radius:ℝ)/(unit:ℝ),h.sound⟩
    rw [Function.iterate_add_apply]
    exact hTube.error k hk
  refine ⟨Ψ,hΨ,fun s hs n hn => ?_,hAll⟩
  by_cases hn' : n≤16
  · exact (hEarly s hs n hn').trans_lt (by norm_num)
  · have h := midpoint_earlier_endpoint (n:=n-8) (by omega)
      (hAll s hs .middle (Or.inl rfl) (n-8) (by omega))
    rw [show n-8+8=n by omega] at h
    exact h.trans_lt (by norm_num)

#print axioms Path.checked_until_nineteen
#print axioms exists_lanford_depth32_through_twenty_seven

end LanfordGrid.Depth32
end
end FeigenbaumTangency
