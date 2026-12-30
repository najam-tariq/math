import Witness.LanfordDeepPrefix

namespace FeigenbaumTangency
open Set
noncomputable section
open LanfordGrid

/-- The entire inward shell has no larger initial scalar displacement
than the old high trial endpoint. -/
theorem lanfordDepth32_input_bound_extended (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) :
    |lanfordDepth32Input s|≤(16:ℝ)/10^22 := by
  have hL : 0 < trialLambda := by linarith only [trialLambda_bounds.1]
  unfold lanfordDepth32Input
  rw [abs_neg,abs_of_nonneg (by positivity [hs.1])]
  apply (div_le_iff₀ (pow_pos hL _)).2
  have hμ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4669201609102/10^12) trialLambda_bounds.1 32
  calc
    10*s ≤ 10*((5:ℝ)/12) := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
    _ ≤ ((16:ℝ)/10^22)*(((4669201609102:ℝ)/10^12)^32) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by norm_num)

theorem lanfordDepth32_input_bound_broad (s : ℝ) (hs : s∈Icc (0:ℝ) lanfordDepth32High) :
    |lanfordDepth32Input s|≤(16:ℝ)/10^22 :=
  lanfordDepth32_input_bound_extended s ⟨hs.1,hs.2.trans (by norm_num [lanfordDepth32High])⟩

theorem lanford_deep_prefix_parameter_extended (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12))
    (n : ℕ) : |trialLambda^n*lanfordDepth32Input s|≤(lanfordDeepPrefixParameter n:ℝ) := by
  have hL : 0≤trialLambda := by linarith only [trialLambda_bounds.1]
  have hU : trialLambda≤(47:ℝ)/10 := by linarith only [trialLambda_bounds.2]
  rw [abs_mul,abs_of_nonneg (pow_nonneg hL _),lanfordDeepPrefixParameter]
  push_cast
  rw [mul_comm ((16:ℝ)/10^22)]
  exact mul_le_mul (pow_le_pow_left₀ hL hU _) (lanfordDepth32_input_bound_extended s hs)
    (abs_nonneg _) (by positivity)

theorem lanford_deep_prefix_parameter_broad (s : ℝ) (hs : s∈Icc (0:ℝ) lanfordDepth32High)
    (n : ℕ) : |trialLambda^n*lanfordDepth32Input s|≤(lanfordDeepPrefixParameter n:ℝ) :=
  lanford_deep_prefix_parameter_extended s ⟨hs.1,hs.2.trans (by norm_num [lanfordDepth32High])⟩ n

#print axioms lanford_deep_prefix_parameter_extended
#print axioms lanfordDepth32_input_bound_extended
#print axioms lanfordDepth32_input_bound_broad
#print axioms lanford_deep_prefix_parameter_broad

end
end FeigenbaumTangency
