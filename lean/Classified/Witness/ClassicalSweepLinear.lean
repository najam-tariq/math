module

public import Witness.ClassicalSweepData

@[expose] public section

namespace HS.AlmostSimple
namespace ClassicalCase

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem check_L2 : cellCheck .L 2 := by decide +kernel
private theorem check_L3 : cellCheck .L 3 := by decide +kernel
private theorem check_L4 : cellCheck .L 4 := by decide +kernel
private theorem check_L5 : cellCheck .L 5 := by decide +kernel
private theorem check_L6 : cellCheck .L 6 := by decide +kernel
private theorem check_L7 : cellCheck .L 7 := by decide +kernel
private theorem check_L8 : cellCheck .L 8 := by decide +kernel
private theorem check_L9 : cellCheck .L 9 := by decide +kernel
private theorem check_L10 : cellCheck .L 10 := by decide +kernel
private theorem check_L11 : cellCheck .L 11 := by decide +kernel
private theorem check_L12 : cellCheck .L 12 := by decide +kernel

theorem checked_L (n : ℕ) (h : ClassicalFamily.allowedDimension .L n) (hn : n ≤ 12) :
    cellCheck .L n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_L2
  · exact check_L3
  · exact check_L4
  · exact check_L5
  · exact check_L6
  · exact check_L7
  · exact check_L8
  · exact check_L9
  · exact check_L10
  · exact check_L11
  · exact check_L12

#print axioms ClassicalCase.checked_L

end ClassicalCase
end HS.AlmostSimple
