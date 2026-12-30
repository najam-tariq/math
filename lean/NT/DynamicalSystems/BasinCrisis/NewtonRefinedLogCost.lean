import NT.DynamicalSystems.BasinCrisis.NewtonDifferenceSolveWidths
import NT.DynamicalSystems.BasinCrisis.NewtonFixedLiteralThirdPivot

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Refining the direction and scale solves leaves their two response
strips separated by at least the original height-to-residual gap.
The log-operator cost thus grows by a fixed constant. -/
theorem newton_refined_log_response_cost {s w ρ C K : ℝ} {i : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hρ : ρ ≤ 1/16) (hK : 0 ≤ K) (hC : 25*C ≤ K)
    (hOld : 1/((newtonFiveWork s w i 3-newtonFiveWork s w i 4)/2) ≤ K) :
    NewtonOldState.literalLogResponseCost (newtonDifferenceTopWidth s w i 3)
      (newtonDifferenceScaleWidth s w i 1) ρ C ≤ 16*K := by
  let M := newtonDifferenceTopWidth s w i 3
  let N := newtonDifferenceScaleWidth s w i 1
  let W := newton_difference_widths hs hw hw₁ i
  have h₃ : newtonFiveWork s w i 3 < M := W.direction_above_height
  have h₄ : N < newtonFiveWork s w i 4 := W.scale_source
  have hg := half_pos (sub_pos.mpr (newtonFiveWork_lt (s:=s) hw i 3))
  have hInv : 1/((M-N)/2) ≤ K :=
    (one_div_le_one_div_of_le hg (by linarith)).trans hOld
  have hMax : max (2/((M-N)/2)) (8*C) ≤ 2*K := by
    apply max_le _ (by linarith)
    linarith [show 2/((M-N)/2)=2*(1/((M-N)/2)) by ring]
  have hF : (5/3:ℝ)*(3+6*(2*ρ)) ≤ 8 := by linarith
  have hMax₀ : 0 ≤ max (2/((M-N)/2)) (8*C) :=
    (div_nonneg (by norm_num) (by linarith : 0 ≤ (M-N)/2)).trans (le_max_left _ _)
  change (5/3)*(3+6*(2*ρ))*max (2/((M-N)/2)) (8*C) ≤ _
  exact (mul_le_mul hF hMax hMax₀ (by norm_num)).trans_eq (by ring)

#print axioms newton_refined_log_response_cost

end
end CoupledNewtonData
end BasinCrisis
