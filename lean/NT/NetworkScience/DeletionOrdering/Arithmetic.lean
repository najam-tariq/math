import Mathlib.Tactic.NormNum

namespace Newman

theorem deletion_threshold_inequalities :
    (3 / 5 : ℚ) * (26 / 25) * (13 / 10) < 1 ∧
    (2 / 5 : ℚ) * (96 / 25) > 1 ∧
    2 * (160 / 550 : ℚ) + (4 / 10) * (1 / 550) < 1 ∧
    2 * (1 / 50 : ℚ) + (4 / 10) * (48 / 50) < 1 ∧
    (9 / 10 : ℚ) * 2 * (15410 / 27500) = 13869 / 13750 ∧
    (13869 / 13750 : ℚ) > 1 ∧
    (9 / 10 : ℚ) * (3 / 178) < 3 / 100 ∧
    (3 / 100 : ℚ) < (3 + 55 / 10) / 178 := by norm_num

#print axioms deletion_threshold_inequalities

end Newman
