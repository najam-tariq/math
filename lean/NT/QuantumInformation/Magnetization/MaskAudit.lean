import NT.QuantumInformation.Magnetization.PinningPolynomial
import Mathlib.Data.Nat.Choose.Basic

namespace MagnetizationPulse

/-- Compute the two-site coefficient by first conditioning on its two
signs; the remaining spin count runs from zero to n−2. -/
def conditionedCoefficient (n : ℕ) : ℚ :=
  (n:ℚ)^2 * ((List.range (n-1)).map fun k =>
    ((n-2).choose k:ℚ)/(2:ℚ)^n * ([(-1:ℚ),1].map fun a =>
      ([(-1:ℚ),1].map fun b =>
        a*b*peval (((2*(k:ℚ)-(n-2:ℕ)+a+b)^2)/n) P).sum).sum).sum

/-- Compute the same coefficient using permutation symmetry and
the quadratic magnetization observable. -/
def magnetizationCoefficient (n : ℕ) : ℚ :=
  (n:ℚ)^2/((n:ℚ)-1) * ((List.range (n+1)).map fun k =>
    (n.choose k:ℚ)/(2:ℚ)^n *
      (((2*(k:ℚ)-n)^2)/n-1)*peval (((2*(k:ℚ)-n)^2)/n) P).sum

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exact_two_site_fixture : conditionedCoefficient 25=magnetizationCoefficient 25 := by
  decide +kernel

/-- The exact ratio of numbers of unseen completions for prescribed
counts k and k+1, including the boundary k=u. -/
theorem adjacent_completion_ratio (u k : ℕ) (hk : k≤u) :
    (u.choose (k+1):ℚ)/(u.choose k:ℚ)=((u:ℚ)-k)/(k+1) := by
  have hb : (u.choose k:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hk₁ : (k:ℚ)+1≠0 := by positivity
  have h := Nat.choose_succ_right_eq u k
  field_simp [hb,hk₁]
  exact_mod_cast h

#print axioms exact_two_site_fixture
#print axioms adjacent_completion_ratio
end MagnetizationPulse
