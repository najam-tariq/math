import Witness.LanfordDepth32TubeGeometry
import Witness.LanfordDepth32Replay8To12Left
import Witness.LanfordDepth32Replay8To12Middle
import Witness.LanfordDepth32Replay8To12Right

namespace FeigenbaumTangency
open Function Set
noncomputable section
namespace LanfordGrid.Depth32

def Path.prefixGrid : Path→ℤ
  | .middle => 15*10^48
  | _ => 53*10^44

theorem Path.row_zero (p : Path) : p.seedBall.center=p.row 0 := by
  cases p <;> decide +kernel

theorem Path.seed_radius_grid (p : Path) : p.prefixGrid+10*p.seedBall.radius≤p.radius 0 := by
  cases p <;> decide +kernel

theorem Path.prefixGrid_cast (p : Path) :
    ((p.prefixGrid:ℝ)/(unit:ℝ))= if p=.middle then (15:ℝ)/10^24 else (53:ℝ)/10^28 := by
  cases p <;> norm_num [Path.prefixGrid,unit] <;> decide

theorem Path.seed_error (p : Path) {u : WienerCoeffs}
    (h : ‖u-lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)‖≤
      ((p.prefixGrid:ℝ)/(unit:ℝ))) :
    ‖u-p.center 0‖≤(p.radius 0:ℝ)/(unit:ℝ) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub u
    (lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)) (p.center 0)
  have hr := p.seed_round_error
  rw [Path.row_zero] at hr
  have hg : (p.prefixGrid:ℝ)+10*(p.seedBall.radius:ℝ)≤(p.radius 0:ℝ) := by
    exact_mod_cast p.seed_radius_grid
  apply ht.trans
  refine (add_le_add h hr).trans ?_
  rw [←add_div]
  exact div_le_div_of_nonneg_right hg unitR_pos.le

theorem Path.inside_to_four (p : Path) (n : ℕ) (hn : n ≤ 4) :
    Metric.closedBall (p.center n) ((p.radius n:ℝ)/(unit:ℝ)) ⊆
      Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  apply Point.tube_inside_of_check
  cases p <;> interval_cases n <;> decide +kernel

theorem Path.checked_until_four (p : Path) (n : ℕ) (hn : n < 4) :
    ∃ truncation, Point.CheckedStep truncation (p.row n) (p.row (n+1)) (p.radius n) (p.radius (n+1)) := by
  cases p <;> interval_cases n
  · exact ⟨_,Left.Step8.checked⟩
  · exact ⟨_,Left.Step9.checked⟩
  · exact ⟨_,Left.Step10.checked⟩
  · exact ⟨_,Left.Step11.checked⟩
  · exact ⟨_,Middle.Step8.checked⟩
  · exact ⟨_,Middle.Step9.checked⟩
  · exact ⟨_,Middle.Step10.checked⟩
  · exact ⟨_,Middle.Step11.checked⟩
  · exact ⟨_,Right.Step8.checked⟩
  · exact ⟨_,Right.Step9.checked⟩
  · exact ⟨_,Right.Step10.checked⟩
  · exact ⟨_,Right.Step11.checked⟩

theorem Path.firstFour_of_seed (p : Path) {u : WienerCoeffs}
    (hu : ‖u-p.center 0‖≤(p.radius 0:ℝ)/(unit:ℝ)) :
    ∀ k≤4,
      ‖(lanfordWeightedReturn^[k]) u-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) ∧
      (lanfordWeightedReturn^[k]) u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
  have hTube : LanfordForwardTube u p.center (fun n => (p.radius n:ℝ)/(unit:ℝ)) 4 := by
    refine ⟨hu,fun n hn => ?_⟩
    obtain ⟨c,h⟩ := p.checked_until_four n hn
    exact ⟨6,10*((Point.value c (p.row n)).radius:ℝ)/(unit:ℝ),h.sound⟩
  intro k hk
  refine ⟨hTube.error k hk,p.inside_to_four k hk (Metric.mem_closedBall.mpr ?_)⟩
  rw [dist_eq_norm]
  exact hTube.error k hk

/-- The same seed curve is enclosed through return twelve for all
parameters, with separate tighter balls for the endpoint parameters. -/
theorem exists_lanford_depth32_through_twelve :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      (∀ s∈I, ∀ n≤8, lanfordRealCoeffMap ((lanfordWeightedReturn^[n]) (Ψ s)) 1≤ -(399:ℝ)/1000) ∧
      ∀ s∈I, ∀ p : Path, p=.middle ∨ s=p.amplitude →
        ∀ k≤4,
          let u := (lanfordWeightedReturn^[k+8]) (Ψ s)
          ‖u-p.center k‖≤(p.radius k:ℝ)/(unit:ℝ) ∧
          lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  obtain ⟨Ψ,hΨ,_,hInit⟩ := exists_lanford_deep_forward_input_eight
  refine ⟨Ψ,hΨ,fun s hs n hn => (hInit s hs).2.1 n hn,?_⟩
  intro s hs p hP k hk
  let u := (lanfordWeightedReturn^[8]) (Ψ s)
  have hA : ‖u-lanfordDeepLine (trialLambda^8*lanfordDepth32Input p.amplitude)‖≤
      (p.prefixGrid:ℝ)/(unit:ℝ) := by
    rw [p.prefixGrid_cast]
    rcases hP with rfl | hEq
    · rw [if_pos rfl]
      change ‖u-lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤_
      have ht := norm_sub_le_norm_sub_add_norm_sub u
        (lanfordDeepLine (trialLambda^8*lanfordDepth32Input s))
        (lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid))
      linarith only [ht,lanford_deep_step_eight_midpoint_line s hs,(hInit s hs).1]
    · rw [←hEq]
      exact (hInit s hs).1.trans (by split <;> norm_num)
  obtain ⟨he,hB⟩ := p.firstFour_of_seed (p.seed_error hA) k hk
  rw [Function.iterate_add_apply]
  exact ⟨he,Point.endpoint_negative_of_inside hB⟩

#print axioms Path.seed_error
#print axioms Path.firstFour_of_seed
#print axioms exists_lanford_depth32_through_twelve

end LanfordGrid.Depth32
end
end FeigenbaumTangency
