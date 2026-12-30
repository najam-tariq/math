import NT.GraphAlgorithms.FixedDegree.Statement
import NT.GraphAlgorithms.FixedDegree.Example
import NT.GraphAlgorithms.FixedDegree.Tower

namespace BSS

/-- Numerical comparisons used after the analytic sine and spectral estimates. -/
theorem subdivision_constants :
    (121 / (360 * 1002) : ℚ)^2 > 1 / 2999^2 ∧
    (6000 / 2999 : ℚ) - 2 = 2 / 2999 ∧
    (4 * 2999^2 : ℚ) = 35976004 := by norm_num

#print axioms subdivision_constants

end BSS
