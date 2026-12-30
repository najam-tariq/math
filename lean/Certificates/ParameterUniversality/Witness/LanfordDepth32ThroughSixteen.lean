import Witness.LanfordDepth32ThroughTwelve
import Witness.LanfordDepth32Replay12To16Left
import Witness.LanfordDepth32Replay12To16Middle
import Witness.LanfordDepth32Replay12To16Right

namespace FeigenbaumTangency
open Function Set
noncomputable section
namespace LanfordGrid.Depth32

theorem Path.inside_to_eight (p : Path) (n : ℕ) (hn : n≤8) :
    Metric.closedBall (p.center n) ((p.radius n:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  apply Point.tube_inside_of_check
  cases p <;> interval_cases n <;> decide +kernel

theorem Path.checked_until_eight (p : Path) (n : ℕ) (hn : n < 8) :
    ∃ truncation, Point.CheckedStep truncation (p.row n) (p.row (n+1)) (p.radius n) (p.radius (n+1)) := by
  by_cases h : n<4
  · exact p.checked_until_four n h
  · cases p <;> interval_cases n
    · exact ⟨_,Left.Step12.checked⟩
    · exact ⟨_,Left.Step13.checked⟩
    · exact ⟨_,Left.Step14.checked⟩
    · exact ⟨_,Left.Step15.checked⟩
    · exact ⟨_,Middle.Step12.checked⟩
    · exact ⟨_,Middle.Step13.checked⟩
    · exact ⟨_,Middle.Step14.checked⟩
    · exact ⟨_,Middle.Step15.checked⟩
    · exact ⟨_,Right.Step12.checked⟩
    · exact ⟨_,Right.Step13.checked⟩
    · exact ⟨_,Right.Step14.checked⟩
    · exact ⟨_,Right.Step15.checked⟩

/-- Compose any checked initial segment that remains in the repaired
coefficient ball. The source of the initial enclosure is independent. -/
theorem Path.inside_segment_of_seed (p : Path) {N : ℕ} {u : WienerCoeffs}
    (hu : ‖u-p.center 0‖≤(p.radius 0:ℝ)/(unit:ℝ))
    (hSteps : ∀ n<N, ∃ c, Point.CheckedStep c (p.row n) (p.row (n+1)) (p.radius n) (p.radius (n+1)))
    (hInside : ∀ k≤N, Metric.closedBall (p.center k) ((p.radius k:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    ∀ k≤N,
      ‖(lanfordWeightedReturn^[k]) u-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) ∧
      (lanfordWeightedReturn^[k]) u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  have hTube : LanfordForwardTube u p.center (fun n => (p.radius n:ℝ)/(unit:ℝ)) N := by
    refine ⟨hu,fun n hn => ?_⟩
    obtain ⟨c,h⟩ := hSteps n hn
    exact ⟨6,10*((Point.value c (p.row n)).radius:ℝ)/(unit:ℝ),h.sound⟩
  intro k hk
  refine ⟨hTube.error k hk,hInside k hk (Metric.mem_closedBall.mpr ?_)⟩
  rw [dist_eq_norm]
  exact hTube.error k hk

/-- The exact depth-32 seed, with the midpoint and endpoint paths
enclosed independently through return sixteen. -/
theorem exists_lanford_depth32_through_sixteen :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      (∀ s∈I, ∀ n≤16, lanfordRealCoeffMap ((lanfordWeightedReturn^[n]) (Ψ s)) 1≤ -(399:ℝ)/1000) ∧
      ∀ s∈I, ∀ p : Path, p=.middle ∨ s=p.amplitude →
        ∀ k≤8,
          let u := (lanfordWeightedReturn^[k+8]) (Ψ s)
          ‖u-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) ∧
          u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  obtain ⟨Ψ,hΨ,hEarly,hInit⟩ := exists_lanford_depth32_through_twelve
  have hAll (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) (p : Path)
      (hP : p=.middle ∨ s=p.amplitude) (k : ℕ) (hk : k≤8) :
      let u := (lanfordWeightedReturn^[k+8]) (Ψ s)
      ‖u-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    have h0 := (hInit s hs p hP 0 (by norm_num)).1
    simp only [zero_add] at h0
    have h := p.inside_segment_of_seed h0 p.checked_until_eight p.inside_to_eight k hk
    simpa only [Function.iterate_add_apply] using h
  refine ⟨Ψ,hΨ,fun s hs n hn => ?_,hAll⟩
  by_cases hn' : n≤8
  · exact hEarly s hs n hn'
  · have h := Point.endpoint_negative_of_inside (hAll s hs .middle (Or.inl rfl) (n-8) (by omega)).2
    rwa [show n-8+8=n by omega] at h

#print axioms Path.inside_segment_of_seed
#print axioms exists_lanford_depth32_through_sixteen

end LanfordGrid.Depth32
end
end FeigenbaumTangency
