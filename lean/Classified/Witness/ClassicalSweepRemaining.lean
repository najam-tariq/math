module

public import Witness.ClassicalShort

@[expose] public section

namespace HS.AlmostSimple
namespace ClassicalCase

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem check_S4 : shortCellCheck .S 4 := by decide +kernel
private theorem check_S6 : shortCellCheck .S 6 := by decide +kernel
private theorem check_S8 : shortCellCheck .S 8 := by decide +kernel
private theorem check_S10 : shortCellCheck .S 10 := by decide +kernel
private theorem check_S12 : shortCellCheck .S 12 := by decide +kernel

theorem checked_S (n : ℕ) (h : ClassicalFamily.allowedDimension .S n) (hn : n ≤ 12) :
    shortCellCheck .S n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact check_S4
  · exact check_S6
  · exact check_S8
  · exact check_S10
  · exact check_S12

#print axioms ClassicalCase.checked_S

private theorem check_B7 : shortCellCheck .B 7 := by decide +kernel
private theorem check_B9 : shortCellCheck .B 9 := by decide +kernel
private theorem check_B11 : shortCellCheck .B 11 := by decide +kernel

theorem checked_B (n : ℕ) (h : ClassicalFamily.allowedDimension .B n) (hn : n ≤ 12) :
    shortCellCheck .B n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 7 ∨ n = 9 ∨ n = 11 := by omega
  rcases hd with rfl|rfl|rfl
  · exact check_B7
  · exact check_B9
  · exact check_B11

#print axioms ClassicalCase.checked_B

private theorem check_plus8 : shortCellCheck .plus 8 := by decide +kernel
private theorem check_plus10 : shortCellCheck .plus 10 := by decide +kernel
private theorem check_plus12 : shortCellCheck .plus 12 := by decide +kernel

theorem checked_plus (n : ℕ) (h : ClassicalFamily.allowedDimension .plus n) (hn : n ≤ 12) :
    shortCellCheck .plus n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases hd with rfl|rfl|rfl
  · exact check_plus8
  · exact check_plus10
  · exact check_plus12

#print axioms ClassicalCase.checked_plus

private theorem check_minus8 : shortCellCheck .minus 8 := by decide +kernel
private theorem check_minus10 : shortCellCheck .minus 10 := by decide +kernel
private theorem check_minus12 : shortCellCheck .minus 12 := by decide +kernel

theorem checked_minus (n : ℕ) (h : ClassicalFamily.allowedDimension .minus n) (hn : n ≤ 12) :
    shortCellCheck .minus n := by
  simp only [ClassicalFamily.allowedDimension] at h
  have hd : n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases hd with rfl|rfl|rfl
  · exact check_minus8
  · exact check_minus10
  · exact check_minus12

#print axioms ClassicalCase.checked_minus

end ClassicalCase
end HS.AlmostSimple
