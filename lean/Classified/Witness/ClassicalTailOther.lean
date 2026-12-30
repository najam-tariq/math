module

public import Witness.DivisorTailBuckets
public import Witness.SmallExceptional

@[expose] public section

namespace HS.AlmostSimple

/-! Factored divisor-tail data for the manuscript's small-field classical
screen.  Each score, factorization and primality claim is checked by the
kernel.  Group order and minimum-index identification enter separately. -/

def tailU3_3 : BucketRow := ⟨"U3(3)", 20, 2, 6048, [(2, 5)], [(3, 3), (7, 1)], false⟩
def tailU3_4 : BucketRow := ⟨"U3(4)", 51, 4, 62400, [(2, 6)], [(5, 2), (3, 1), (13, 1)], false⟩
def tailU3_5 : BucketRow := ⟨"U3(5)", 50, 6, 126000, [(2, 4), (7, 1)], [(5, 3), (3, 2)], false⟩
def tailU4_2 : BucketRow := ⟨"U4(2)", 27, 2, 25920, [(2, 6)], [(3, 4), (5, 1)], false⟩
def tailU4_3 : BucketRow := ⟨"U4(3)", 112, 8, 3265920, [(2, 7), (7, 1)], [(3, 6), (5, 1)], false⟩
def tailU5_2 : BucketRow := ⟨"U5(2)", 85, 2, 13685760, [(2, 10), (11, 1)], [(3, 5), (5, 1)], false⟩
def tailU6_2 : BucketRow := ⟨"U6(2)", 341, 6, 9196830720, [(2, 15), (11, 1)], [(3, 6), (5, 1), (7, 1)], false⟩
def tailS4_4 : BucketRow := ⟨"S4(4)", 64, 4, 979200, [(2, 8), (17, 1)], [(3, 2), (5, 2)], false⟩
def tailS4_5 : BucketRow := ⟨"S4(5)", 125, 2, 4680000, [(2, 6), (13, 1)], [(5, 4), (3, 2)], false⟩
def tailS4_7 : BucketRow := ⟨"S4(7)", 343, 2, 138297600, [(2, 8), (5, 2)], [(7, 4), (3, 2)], false⟩
def tailS4_8 : BucketRow := ⟨"S4(8)", 512, 6, 1056706560, [(2, 12), (5, 1)], [(3, 4), (7, 2), (13, 1)], false⟩
def tailS4_9 : BucketRow := ⟨"S4(9)", 729, 4, 1721606400, [(2, 8), (5, 2)], [(3, 8), (41, 1)], false⟩
def tailS6_3 : BucketRow := ⟨"S6(3)", 243, 2, 4585351680, [(2, 9), (5, 1), (13, 1)], [(3, 9), (7, 1)], false⟩
def tailB7_3 : BucketRow := ⟨"B7(3)", 243, 2, 4585351680, [(2, 9), (5, 1), (13, 1)], [(3, 9), (7, 1)], false⟩
def tailDplus8_2 : BucketRow := ⟨"+8(2)", 64, 6, 174182400, [(2, 12), (7, 1)], [(3, 5), (5, 2)], true⟩
def tailDplus8_3 : BucketRow := ⟨"+8(3)", 729, 24, 4952179814400, [(2, 12), (5, 2)], [(3, 12), (7, 1), (13, 1)], false⟩
def tailDplus10_2 : BucketRow := ⟨"+10(2)", 256, 2, 23499295948800, [(2, 20), (17, 1)], [(3, 5), (5, 2), (7, 1), (31, 1)], false⟩
def tailDminus8_2 : BucketRow := ⟨"-8(2)", 64, 2, 197406720, [(2, 12), (17, 1)], [(3, 4), (5, 1), (7, 1)], false⟩
def tailDminus8_3 : BucketRow := ⟨"-8(3)", 729, 4, 10151968619520, [(3, 12), (7, 1), (41, 1)], [(2, 10), (5, 1), (13, 1)], false⟩
def tailDminus10_2 : BucketRow := ⟨"-10(2)", 256, 2, 25015379558400, [(2, 20), (7, 1), (17, 1)], [(3, 6), (5, 2), (11, 1)], false⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem tailU3_3_checked : tailU3_3.Checks := by decide +kernel
theorem tailU3_4_checked : tailU3_4.Checks := by decide +kernel
theorem tailU3_5_checked : tailU3_5.Checks := by decide +kernel
theorem tailU4_2_checked : tailU4_2.Checks := by decide +kernel
theorem tailU4_3_checked : tailU4_3.Checks := by decide +kernel
theorem tailU5_2_checked : tailU5_2.Checks := by decide +kernel
theorem tailU6_2_checked : tailU6_2.Checks := by decide +kernel
theorem tailS4_4_checked : tailS4_4.Checks := by decide +kernel
theorem tailS4_5_checked : tailS4_5.Checks := by decide +kernel
theorem tailS4_7_checked : tailS4_7.Checks := by decide +kernel
theorem tailS4_8_checked : tailS4_8.Checks := by decide +kernel
theorem tailS4_9_checked : tailS4_9.Checks := by decide +kernel
theorem tailS6_3_checked : tailS6_3.Checks := by decide +kernel
theorem tailB7_3_checked : tailB7_3.Checks := by decide +kernel
theorem tailDplus8_2_checked : tailDplus8_2.Checks := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  change (tailDplus8_2.numerator : ℚ) * quotientMassBound 6 < _
  have h := quotientMassBound_le_outerFourCap 6
  have h' : quotientMassBound 6 ≤ 2 := by
    change quotientMassBound 6 ≤ (8 : ℚ)/4 at h
    norm_num at h
    exact h
  have hs : tailDplus8_2.numerator * 2 < tailDplus8_2.size := by decide +kernel
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_lt (by exact_mod_cast hs)
theorem tailDplus8_3_checked : tailDplus8_3.Checks := by decide +kernel
theorem tailDplus10_2_checked : tailDplus10_2.Checks := by decide +kernel
theorem tailDminus8_2_checked : tailDminus8_2.Checks := by decide +kernel
theorem tailDminus8_3_checked : tailDminus8_3.Checks := by decide +kernel
theorem tailDminus10_2_checked : tailDminus10_2.Checks := by decide +kernel

def tailRowsOther : List BucketRow :=
  [tailU3_3, tailU3_4, tailU3_5, tailU4_2, tailU4_3, tailU5_2,
    tailU6_2, tailS4_4, tailS4_5, tailS4_7, tailS4_8, tailS4_9,
    tailS6_3, tailB7_3, tailDplus8_2, tailDplus8_3, tailDplus10_2, tailDminus8_2,
    tailDminus8_3, tailDminus10_2]

theorem tailRowsOther_checked (r : BucketRow) (h : r ∈ tailRowsOther) : r.Checks := by
  simp only [tailRowsOther, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
  | exact tailU3_3_checked
  | exact tailU3_4_checked
  | exact tailU3_5_checked
  | exact tailU4_2_checked
  | exact tailU4_3_checked
  | exact tailU5_2_checked
  | exact tailU6_2_checked
  | exact tailS4_4_checked
  | exact tailS4_5_checked
  | exact tailS4_7_checked
  | exact tailS4_8_checked
  | exact tailS4_9_checked
  | exact tailS6_3_checked
  | exact tailB7_3_checked
  | exact tailDplus8_2_checked
  | exact tailDplus8_3_checked
  | exact tailDplus10_2_checked
  | exact tailDminus8_2_checked
  | exact tailDminus8_3_checked
  | exact tailDminus10_2_checked

#print axioms tailRowsOther_checked

end HS.AlmostSimple
