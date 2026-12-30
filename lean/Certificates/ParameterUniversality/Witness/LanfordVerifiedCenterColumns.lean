import Witness.LanfordCenterColumnKernel10
import Witness.LanfordCenterColumnKernel11
import Witness.LanfordCenterColumnKernel12
namespace FeigenbaumTangency.LanfordPolyBox
open CenterTrace
/-- Every unit column with index below 13 has verified center norm at most 3/4. -/
theorem first_13_center_columns (j : ℕ) (hj : j<13) :
    ‖lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)‖ ≤ (3:ℝ)/4 := by
  have hi : (centerColumnBox j).l1Upper ≤ 750000000000000 := by
    have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact column_0_checked
    · exact column_1_checked
    · exact column_2_checked
    · exact column_3_checked
    · exact column_4_checked
    · exact column_5_checked
    · exact column_6_checked
    · exact column_7_checked
    · exact column_8_checked
    · exact column_9_checked
    · exact column_10_checked
    · exact column_11_checked
    · exact column_12_checked
  have hr : ((centerColumnBox j).l1Upper:ℚ) ≤ 750000000000000 := by exact_mod_cast hi
  have hscale : (lanfordIntervalScale:ℚ)*((3:ℚ)/4) = (750000000000000:ℚ) := by
    norm_num [lanfordIntervalScale]
  have he : ((centerColumnBox j).l1Upper:ℚ) ≤ (lanfordIntervalScale:ℚ)*((3:ℚ)/4) :=
    hscale.symm ▸ hr
  have hcast : (((3:ℚ)/4 : ℚ):ℝ) = (3:ℝ)/4 := by norm_num
  exact hcast ▸ centerColumn_norm_bound j he
#print axioms first_13_center_columns
end FeigenbaumTangency.LanfordPolyBox
