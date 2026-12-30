module

public import Witness.ProjectivePrimePowerExtensions

set_option backward.privateInPublic true

@[expose] public section

namespace HS.AlmostSimple.RankTwo

/-- Nonprime field orders below 4096 left out by this prime-divisor test.
Four and nine have separate concrete alternating-group proofs. -/
def primePowerResidualOrders : Finset ℕ := {4,8,9,25,27,49,64,169,1331}

private theorem finite_power_partition :
    ∀ p : Fin 64, ∀ f : Fin 12,
      Nat.Prime p → 2 ≤ (f:ℕ) → (p:ℕ)^(f:ℕ) < 4096 →
      (∃ r ∈ checkedProjectivePowerRows, r.prime = (p:ℕ) ∧ r.exponent = (f:ℕ)) ∨
      (p:ℕ)^(f:ℕ) ∈ primePowerResidualOrders := by
  decide +kernel

/-- Exact arithmetic scope of the finite nonprime-field screen. Each
parameter in the range is either a certified row or a named residual order. -/
theorem primePowerScope_below4096 {p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f)
    (h : p^f < 4096) :
    (∃ r ∈ checkedProjectivePowerRows, r.prime = p ∧ r.exponent = f) ∨
      p^f ∈ primePowerResidualOrders := by
  have h1 : p < 64 := by
    by_contra! hlarge
    have hleft := Nat.pow_le_pow_left hlarge 2
    have hright := Nat.pow_le_pow_right hp.pos hf
    norm_num at hleft
    omega
  have h2 : f < 12 := by
    by_contra! hlarge
    have hleft := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have hright := Nat.pow_le_pow_left hp.two_le f
    norm_num at hleft
    omega
  exact finite_power_partition ⟨p,h1⟩ ⟨f,h2⟩ hp hf h

#print axioms primePowerScope_below4096

end HS.AlmostSimple.RankTwo
