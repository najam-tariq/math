module

public import Witness.DivisorTailBuckets

@[expose] public section

namespace HS.AlmostSimple

/-! Factored divisor-tail data for the manuscript's small-field classical
screen.  Each score, factorization and primality claim is checked by the
kernel.  Group order and minimum-index identification enter separately. -/

def tailL4_4 : BucketRow := ⟨"L4(4)", 64, 4, 987033600, [(2, 12), (7, 1)], [(3, 4), (5, 2), (17, 1)], true⟩
def tailL4_5 : BucketRow := ⟨"L4(5)", 125, 8, 7254000000, [(2, 7), (13, 1), (31, 1)], [(5, 6), (3, 2)], false⟩
def tailL5_3 : BucketRow := ⟨"L5(3)", 81, 2, 237783237120, [(3, 10), (5, 1), (13, 1)], [(2, 9), (11, 2)], false⟩
def tailL5_4 : BucketRow := ⟨"L5(4)", 256, 4, 258492255436800, [(2, 20), (11, 1), (31, 1)], [(3, 5), (5, 2), (7, 1), (17, 1)], false⟩
def tailL6_3 : BucketRow := ⟨"L6(3)", 243, 4, 21032402889738240, [(3, 15), (13, 2), (7, 1)], [(2, 11), (11, 2), (5, 1)], false⟩
def tailL7_2 : BucketRow := ⟨"L7(2)", 64, 2, 163849992929280, [(2, 21), (31, 1)], [(3, 4), (7, 2), (5, 1), (127, 1)], true⟩
def tailL8_2 : BucketRow := ⟨"L8(2)", 128, 2, 5348063769211699200, [(2, 28), (17, 1), (127, 1)], [(3, 5), (5, 2), (7, 2), (31, 1)], false⟩
def tailL9_2 : BucketRow := ⟨"L9(2)", 256, 2, 699612310033197642547200, [(2, 36), (17, 1), (73, 1)], [(3, 5), (7, 3), (5, 2), (31, 1), (127, 1)], false⟩
def tailL10_2 : BucketRow := ⟨"L10(2)", 512, 2, 366440137299948128422802227200, [(2, 45), (31, 2), (17, 1), (127, 1)], [(3, 6), (7, 3), (5, 2), (11, 1), (73, 1)], false⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem tailL4_4_checked : tailL4_4.Checks := by decide +kernel
theorem tailL4_5_checked : tailL4_5.Checks := by decide +kernel
theorem tailL5_3_checked : tailL5_3.Checks := by decide +kernel
theorem tailL5_4_checked : tailL5_4.Checks := by decide +kernel
theorem tailL6_3_checked : tailL6_3.Checks := by decide +kernel
theorem tailL7_2_checked : tailL7_2.Checks := by decide +kernel
theorem tailL8_2_checked : tailL8_2.Checks := by decide +kernel
theorem tailL9_2_checked : tailL9_2.Checks := by decide +kernel
theorem tailL10_2_checked : tailL10_2.Checks := by decide +kernel

def tailRowsLinearLarge : List BucketRow :=
  [tailL4_4, tailL4_5, tailL5_3, tailL5_4, tailL6_3, tailL7_2,
    tailL8_2, tailL9_2, tailL10_2]

theorem tailRowsLinearLarge_checked (r : BucketRow) (h : r ∈ tailRowsLinearLarge) : r.Checks := by
  simp only [tailRowsLinearLarge, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
  | exact tailL4_4_checked
  | exact tailL4_5_checked
  | exact tailL5_3_checked
  | exact tailL5_4_checked
  | exact tailL6_3_checked
  | exact tailL7_2_checked
  | exact tailL8_2_checked
  | exact tailL9_2_checked
  | exact tailL10_2_checked

#print axioms tailRowsLinearLarge_checked

end HS.AlmostSimple
