module

public import Witness.DivisorTailBuckets
public import Witness.SmallExceptional

@[expose] public section

namespace HS.AlmostSimple

/-! Factored divisor-tail data for the manuscript's small-field classical
screen.  Each score, factorization and primality claim is checked by the
kernel.  Group order and minimum-index identification enter separately. -/

def tailL2_7 : BucketRow := ⟨"L2(7)", 7, 2, 168, [(2, 3)], [(3, 1), (7, 1)], false⟩
def tailL2_8 : BucketRow := ⟨"L2(8)", 8, 3, 504, [(2, 3)], [(3, 2), (7, 1)], false⟩
def tailL2_11 : BucketRow := ⟨"L2(11)", 11, 2, 660, [(2, 2), (11, 1)], [(3, 1), (5, 1)], false⟩
def tailL2_13 : BucketRow := ⟨"L2(13)", 13, 2, 1092, [(2, 2), (13, 1)], [(3, 1), (7, 1)], false⟩
def tailL2_16 : BucketRow := ⟨"L2(16)", 16, 4, 4080, [(2, 4)], [(3, 1), (5, 1), (17, 1)], false⟩
def tailL2_17 : BucketRow := ⟨"L2(17)", 17, 2, 2448, [(2, 4)], [(3, 2), (17, 1)], false⟩
def tailL2_19 : BucketRow := ⟨"L2(19)", 19, 2, 3420, [(2, 2), (5, 1)], [(3, 2), (19, 1)], false⟩
def tailL2_23 : BucketRow := ⟨"L2(23)", 23, 2, 6072, [(2, 3), (23, 1)], [(3, 1), (11, 1)], false⟩
def tailL2_25 : BucketRow := ⟨"L2(25)", 25, 4, 7800, [(2, 3), (13, 1)], [(5, 2), (3, 1)], false⟩
def tailL2_27 : BucketRow := ⟨"L2(27)", 27, 6, 9828, [(3, 3), (13, 1)], [(2, 2), (7, 1)], false⟩
def tailL2_29 : BucketRow := ⟨"L2(29)", 29, 2, 12180, [(2, 2), (7, 1)], [(3, 1), (5, 1), (29, 1)], false⟩
def tailL2_31 : BucketRow := ⟨"L2(31)", 31, 2, 14880, [(2, 5)], [(3, 1), (5, 1), (31, 1)], false⟩
def tailL2_32 : BucketRow := ⟨"L2(32)", 32, 5, 32736, [(2, 5)], [(3, 1), (11, 1), (31, 1)], false⟩
def tailL2_37 : BucketRow := ⟨"L2(37)", 37, 2, 25308, [(2, 2), (19, 1)], [(3, 2), (37, 1)], false⟩
def tailL2_41 : BucketRow := ⟨"L2(41)", 41, 2, 34440, [(2, 3), (7, 1)], [(3, 1), (5, 1), (41, 1)], false⟩
def tailL2_43 : BucketRow := ⟨"L2(43)", 43, 2, 39732, [(2, 2), (11, 1)], [(3, 1), (7, 1), (43, 1)], false⟩
def tailL2_47 : BucketRow := ⟨"L2(47)", 47, 2, 51888, [(2, 4)], [(3, 1), (23, 1), (47, 1)], false⟩
def tailL2_49 : BucketRow := ⟨"L2(49)", 49, 4, 58800, [(2, 4), (3, 1)], [(5, 2), (7, 2)], false⟩
def tailL2_53 : BucketRow := ⟨"L2(53)", 53, 2, 74412, [(3, 3), (53, 1)], [(2, 2), (13, 1)], false⟩
def tailL2_59 : BucketRow := ⟨"L2(59)", 59, 2, 102660, [(2, 2), (29, 1)], [(3, 1), (5, 1), (59, 1)], false⟩
def tailL2_61 : BucketRow := ⟨"L2(61)", 61, 2, 113460, [(2, 2), (31, 1)], [(3, 1), (5, 1), (61, 1)], false⟩
def tailL2_64 : BucketRow := ⟨"L2(64)", 64, 6, 262080, [(2, 6), (13, 1)], [(3, 2), (5, 1), (7, 1)], true⟩
def tailL2_67 : BucketRow := ⟨"L2(67)", 67, 2, 150348, [(2, 2), (17, 1)], [(3, 1), (11, 1), (67, 1)], false⟩
def tailL2_71 : BucketRow := ⟨"L2(71)", 71, 2, 178920, [(2, 3), (7, 1)], [(3, 2), (5, 1), (71, 1)], false⟩
def tailL2_73 : BucketRow := ⟨"L2(73)", 73, 2, 194472, [(2, 3), (73, 1)], [(3, 2), (37, 1)], false⟩
def tailL2_79 : BucketRow := ⟨"L2(79)", 79, 2, 246480, [(2, 4), (79, 1)], [(3, 1), (5, 1), (13, 1)], false⟩
def tailL2_81 : BucketRow := ⟨"L2(81)", 81, 8, 265680, [(2, 4), (5, 1)], [(3, 4), (41, 1)], false⟩
def tailL2_83 : BucketRow := ⟨"L2(83)", 83, 2, 285852, [(2, 2), (41, 1)], [(3, 1), (7, 1), (83, 1)], false⟩
def tailL2_89 : BucketRow := ⟨"L2(89)", 89, 2, 352440, [(2, 3), (11, 1)], [(3, 2), (5, 1), (89, 1)], false⟩
def tailL2_121 : BucketRow := ⟨"L2(121)", 121, 4, 885720, [(2, 3), (5, 1)], [(11, 2), (3, 1), (61, 1)], false⟩
def tailL2_125 : BucketRow := ⟨"L2(125)", 125, 6, 976500, [(5, 3), (7, 1), (31, 1)], [(2, 2), (3, 2)], false⟩
def tailL3_5 : BucketRow := ⟨"L3(5)", 25, 2, 372000, [(2, 5), (31, 1)], [(5, 3), (3, 1)], false⟩
def tailL3_7 : BucketRow := ⟨"L3(7)", 49, 6, 1876896, [(2, 5), (19, 1)], [(7, 3), (3, 2)], false⟩
def tailL3_8 : BucketRow := ⟨"L3(8)", 64, 6, 16482816, [(2, 9)], [(3, 2), (7, 2), (73, 1)], false⟩
def tailL3_9 : BucketRow := ⟨"L3(9)", 81, 4, 42456960, [(2, 7), (7, 1)], [(3, 6), (5, 1), (13, 1)], false⟩
def tailL3_11 : BucketRow := ⟨"L3(11)", 121, 2, 212427600, [(2, 4), (3, 1), (7, 1)], [(11, 3), (5, 2), (19, 1)], false⟩
def tailL3_13 : BucketRow := ⟨"L3(13)", 169, 6, 270178272, [(2, 5), (7, 1), (61, 1)], [(13, 3), (3, 2)], false⟩
def tailL3_16 : BucketRow := ⟨"L3(16)", 256, 24, 1425715200, [(2, 12), (13, 1)], [(3, 2), (5, 2), (7, 1), (17, 1)], false⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem tailL2_7_checked : tailL2_7.Checks := by decide +kernel
theorem tailL2_8_checked : tailL2_8.Checks := by decide +kernel
theorem tailL2_11_checked : tailL2_11.Checks := by decide +kernel
theorem tailL2_13_checked : tailL2_13.Checks := by decide +kernel
theorem tailL2_16_checked : tailL2_16.Checks := by decide +kernel
theorem tailL2_17_checked : tailL2_17.Checks := by decide +kernel
theorem tailL2_19_checked : tailL2_19.Checks := by decide +kernel
theorem tailL2_23_checked : tailL2_23.Checks := by decide +kernel
theorem tailL2_25_checked : tailL2_25.Checks := by decide +kernel
theorem tailL2_27_checked : tailL2_27.Checks := by decide +kernel
theorem tailL2_29_checked : tailL2_29.Checks := by decide +kernel
theorem tailL2_31_checked : tailL2_31.Checks := by decide +kernel
theorem tailL2_32_checked : tailL2_32.Checks := by decide +kernel
theorem tailL2_37_checked : tailL2_37.Checks := by decide +kernel
theorem tailL2_41_checked : tailL2_41.Checks := by decide +kernel
theorem tailL2_43_checked : tailL2_43.Checks := by decide +kernel
theorem tailL2_47_checked : tailL2_47.Checks := by decide +kernel
theorem tailL2_49_checked : tailL2_49.Checks := by decide +kernel
theorem tailL2_53_checked : tailL2_53.Checks := by decide +kernel
theorem tailL2_59_checked : tailL2_59.Checks := by decide +kernel
theorem tailL2_61_checked : tailL2_61.Checks := by decide +kernel
theorem tailL2_64_checked : tailL2_64.Checks := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  change (tailL2_64.numerator : ℚ) * quotientMassBound 6 < _
  have h := quotientMassBound_le_outerFourCap 6
  have h' : quotientMassBound 6 ≤ 2 := by
    change quotientMassBound 6 ≤ (8 : ℚ)/4 at h
    norm_num at h
    exact h
  have hs : tailL2_64.numerator * 2 < tailL2_64.size := by decide +kernel
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_lt (by exact_mod_cast hs)
theorem tailL2_67_checked : tailL2_67.Checks := by decide +kernel
theorem tailL2_71_checked : tailL2_71.Checks := by decide +kernel
theorem tailL2_73_checked : tailL2_73.Checks := by decide +kernel
theorem tailL2_79_checked : tailL2_79.Checks := by decide +kernel
theorem tailL2_81_checked : tailL2_81.Checks := by decide +kernel
theorem tailL2_83_checked : tailL2_83.Checks := by decide +kernel
theorem tailL2_89_checked : tailL2_89.Checks := by decide +kernel
theorem tailL2_121_checked : tailL2_121.Checks := by decide +kernel
theorem tailL2_125_checked : tailL2_125.Checks := by decide +kernel
theorem tailL3_5_checked : tailL3_5.Checks := by decide +kernel
theorem tailL3_7_checked : tailL3_7.Checks := by decide +kernel
theorem tailL3_8_checked : tailL3_8.Checks := by decide +kernel
theorem tailL3_9_checked : tailL3_9.Checks := by decide +kernel
theorem tailL3_11_checked : tailL3_11.Checks := by decide +kernel
theorem tailL3_13_checked : tailL3_13.Checks := by decide +kernel
theorem tailL3_16_checked : tailL3_16.Checks := by decide +kernel

def tailRowsLinearSmall : List BucketRow :=
  [tailL2_7, tailL2_8, tailL2_11, tailL2_13, tailL2_16, tailL2_17,
    tailL2_19, tailL2_23, tailL2_25, tailL2_27, tailL2_29, tailL2_31,
    tailL2_32, tailL2_37, tailL2_41, tailL2_43, tailL2_47, tailL2_49,
    tailL2_53, tailL2_59, tailL2_61, tailL2_64, tailL2_67, tailL2_71,
    tailL2_73, tailL2_79, tailL2_81, tailL2_83, tailL2_89, tailL2_121,
    tailL2_125, tailL3_5, tailL3_7, tailL3_8, tailL3_9, tailL3_11,
    tailL3_13, tailL3_16]

theorem tailRowsLinearSmall_checked (r : BucketRow) (h : r ∈ tailRowsLinearSmall) : r.Checks := by
  simp only [tailRowsLinearSmall, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
  | exact tailL2_7_checked
  | exact tailL2_8_checked
  | exact tailL2_11_checked
  | exact tailL2_13_checked
  | exact tailL2_16_checked
  | exact tailL2_17_checked
  | exact tailL2_19_checked
  | exact tailL2_23_checked
  | exact tailL2_25_checked
  | exact tailL2_27_checked
  | exact tailL2_29_checked
  | exact tailL2_31_checked
  | exact tailL2_32_checked
  | exact tailL2_37_checked
  | exact tailL2_41_checked
  | exact tailL2_43_checked
  | exact tailL2_47_checked
  | exact tailL2_49_checked
  | exact tailL2_53_checked
  | exact tailL2_59_checked
  | exact tailL2_61_checked
  | exact tailL2_64_checked
  | exact tailL2_67_checked
  | exact tailL2_71_checked
  | exact tailL2_73_checked
  | exact tailL2_79_checked
  | exact tailL2_81_checked
  | exact tailL2_83_checked
  | exact tailL2_89_checked
  | exact tailL2_121_checked
  | exact tailL2_125_checked
  | exact tailL3_5_checked
  | exact tailL3_7_checked
  | exact tailL3_8_checked
  | exact tailL3_9_checked
  | exact tailL3_11_checked
  | exact tailL3_13_checked
  | exact tailL3_16_checked

#print axioms tailRowsLinearSmall_checked

end HS.AlmostSimple
