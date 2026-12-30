import NT.DynamicalSystems.BasinCrisis.NewtonRefinedAngleMesh

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def newtonDifferenceTopWidth (s w : ℝ) (i l : ℕ) : ℝ :=
  newtonFiveSubwork s w i 2 4 l

def newtonDifferenceScaleWidth (s w : ℝ) (i l : ℕ) : ℝ :=
  newtonFiveSubwork s w i 4 4 l

/-- A concrete placement of the comparison solves. The retained
direction is controlled above the original height strip; the refined
scale solve is above the next active width. -/
structure NewtonDifferenceSolveWidths
    (T H U V R S t h u : ℝ) : Prop where
  top_source : R < T
  top_slow : S < R
  top_direction : t < S
  direction_above_height : H < t
  scale_source : h < U
  scale_solution : u < h
  scale_above_restart : V < u
  direction_pos : 0 < t
  scale_pos : 0 < u
  gap₁ : R-S ≤ 1
  gap₂ : S-t ≤ 1
  gap₃ : h-u ≤ 1

theorem newton_difference_widths {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw₁ : w ≤ 1) (i : ℕ) :
    NewtonDifferenceSolveWidths (newtonFiveWork s w i 2) (newtonFiveWork s w i 3)
      (newtonFiveWork s w i 4) (newtonFiveWork s w (i+1) 0)
      (newtonDifferenceTopWidth s w i 1) (newtonDifferenceTopWidth s w i 2)
      (newtonDifferenceTopWidth s w i 3) (newtonDifferenceScaleWidth s w i 1)
      (newtonDifferenceScaleWidth s w i 2) := by
  have h0 : 0 < (4:ℕ) := by decide
  have hTop (l : ℕ) : newtonDifferenceTopWidth s w i (l+1) < newtonDifferenceTopWidth s w i l :=
    newtonFiveSubwork_lt hw i 2 l h0
  have hScale (l : ℕ) : newtonDifferenceScaleWidth s w i (l+1) < newtonDifferenceScaleWidth s w i l :=
    newtonFiveSubwork_lt hw i 4 l h0
  have hEnd : newtonDifferenceTopWidth s w i 4 = newtonFiveWork s w i 3 :=
    newtonFiveSubwork_end s w i 2 h0
  have hEnd' : newtonDifferenceScaleWidth s w i 4 = newtonFiveWork s w (i+1) 0 :=
    (newtonFiveSubwork_end s w i 4 h0).trans (newtonFiveWork_restart s w i)
  have hH : newtonFiveWork s w i 3 < newtonDifferenceTopWidth s w i 3 := by
    rw [← hEnd]
    exact hTop 3
  have hV : newtonFiveWork s w (i+1) 0 < newtonDifferenceScaleWidth s w i 2 := by
    rw [← hEnd']
    exact (hScale 3).trans (hScale 2)
  have hP : 0 < newtonFiveWork s w i 3 := hs.trans
    (newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (3:ℕ) ≤ 5))
  have hQ : 0 < newtonFiveWork s w (i+1) 0 := hs.trans
    (newtonWorkWidth_above_fixed (s:=s) (n:=i+1) hw (by decide : 0 < (5:ℕ)) (by decide : (0:ℕ) ≤ 5))
  have hGap (k l : ℕ) : newtonFiveSubwork s w i k 4 l-newtonFiveSubwork s w i k 4 (l+1) ≤ 1 := by
    rw [newtonFiveSubwork_gap]
    exact (div_le_div_of_nonneg_right (newtonFive_gap_le_one hw₁ i k) (by norm_num)).trans (by norm_num)
  refine ⟨?_,hTop 1,hTop 2,hH,?_,hScale 1,hV,hP.trans hH,hQ.trans hV,
    hGap 2 1,hGap 2 2,hGap 4 1⟩
  · simpa only [newtonDifferenceTopWidth,newtonFiveSubwork_zero] using hTop 0
  · simpa only [newtonDifferenceScaleWidth,newtonFiveSubwork_zero] using hScale 0

/-- All additional gaps use the same factor-four subdivision. Its
fixed power suffices for the narrowed expanding forcing and the
three comparison cohomology solves. -/
theorem newton_difference_width_costs {s w γ K : ℝ} (hw : 0 < w) (i n : ℕ)
    (hK : 0 ≤ K)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K)
    (hCo : ∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K) :
    let B := (4:ℝ)^(n+1)*K
    (1/((newtonFiveWork s w i 2-newtonDifferenceTopWidth s w i 1)/2) ≤ B) ∧
    (1/((newtonFiveWork s w i 4-newtonDifferenceScaleWidth s w i 1)/2) ≤ B) ∧
    newtonGapCost (newtonDifferenceTopWidth s w i 1) (newtonDifferenceTopWidth s w i 2) n γ ≤ B ∧
    newtonGapCost (newtonDifferenceTopWidth s w i 2) (newtonDifferenceTopWidth s w i 3) n γ ≤ B ∧
    newtonGapCost (newtonDifferenceScaleWidth s w i 1) (newtonDifferenceScaleWidth s w i 2) n γ ≤ B := by
  have h0 : 0 < (4:ℕ) := by decide
  have h4 : (4:ℝ) ≤ 4^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ n+1 by omega)
  have hc (k : ℕ) : 1/((newtonFiveWork s w i k-newtonFiveSubwork s w i k 4 1)/2) ≤ (4:ℝ)^(n+1)*K := by
    rw [← newtonFiveSubwork_zero s w i k 4,newtonFiveSubwork_cauchy_cost hw i k 0 h0]
    have hg : 0 < (newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2 :=
      half_pos (sub_pos.mpr (newtonFiveWork_lt hw i k))
    exact mul_le_mul h4 (hCauchy k) (div_nonneg (by norm_num) hg.le) (by positivity)
  have hq (k l : ℕ) :
      newtonGapCost (newtonFiveSubwork s w i k 4 l) (newtonFiveSubwork s w i k 4 (l+1)) n γ ≤ (4:ℝ)^(n+1)*K := by
    rw [newtonFiveSubwork_cohomology_cost hw i k l n h0]
    exact mul_le_mul_of_nonneg_left (hCo k) (by positivity)
  exact ⟨hc 2,hc 4,hq 2 1,hq 2 2,hq 4 1⟩

#print axioms newton_difference_widths
#print axioms newton_difference_width_costs

end
end CoupledNewtonData
end BasinCrisis
