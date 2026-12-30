module

public import Witness.ClassicalSweepData

@[expose] public section

namespace HS.AlmostSimple
namespace ClassicalCase

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem check_U3 : cellCheck .U 3 := by decide +kernel
private theorem check_U4 : cellCheck .U 4 := by decide +kernel
private theorem check_U5 : cellCheck .U 5 := by decide +kernel
private theorem check_U6 : cellCheck .U 6 := by decide +kernel
private theorem check_U7 : cellCheck .U 7 := by decide +kernel
private theorem check_U8 : cellCheck .U 8 := by decide +kernel
private theorem check_U9 : cellCheck .U 9 := by decide +kernel
private theorem check_U10 : cellCheck .U 10 := by decide +kernel
private theorem check_U11 : cellCheck .U 11 := by decide +kernel
private theorem check_U12 : cellCheck .U 12 := by decide +kernel

theorem checked_U (n : ℕ) (h : ClassicalFamily.allowedDimension .U n) (hn : n ≤ 12) :
    cellCheck .U n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_U3
  · exact check_U4
  · exact check_U5
  · exact check_U6
  · exact check_U7
  · exact check_U8
  · exact check_U9
  · exact check_U10
  · exact check_U11
  · exact check_U12

#print axioms ClassicalCase.checked_U

end ClassicalCase
end HS.AlmostSimple
