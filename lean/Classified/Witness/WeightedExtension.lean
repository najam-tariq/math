module

public import Witness.DivisorMoment
public import Witness.SolvableQuotient

@[expose] public section

/-! Order and index alone suffice in the indicated range, with a
solvable quotient. This replaces a bound on the number of conjugacy
classes of maximal subgroups by a universal divisor estimate. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

variable {G : Type} [Group G] [Finite G]

theorem strict_kernel {m t : ℕ} (hm : ∀ H : Subgroup G, H ≠ ⊤ → m ≤ H.index)
    (hcheck : (17 * quotientMassBound t)^24 * (Nat.card G : ℚ) < (m:ℚ)^12) :
    kernelMass G * quotientMassBound t < 1 := by
  by_contra! h
  have h0 : (1:ℝ) ≤ (kernelMass G:ℝ) * (quotientMassBound t:ℝ) := by exact_mod_cast h
  have hv := kernel_estimate hm
  have hp : (17*(quotientMassBound t:ℝ))^24 * (Nat.card G:ℝ) < (m:ℝ)^12 := by
    exact_mod_cast hcheck
  exact (not_le_of_gt hp) (calc
    (m:ℝ)^12 ≤ ((kernelMass G:ℝ) * quotientMassBound t)^24 * m^12 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ h0)
    _ = ((kernelMass G:ℝ)^24 * m^12) * (quotientMassBound t:ℝ)^24 := by ring
    _ ≤ (17^24 * (Nat.card G:ℝ)) * (quotientMassBound t:ℝ)^24 :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring)

theorem field_criterion {q r a t : ℕ} (N : Subgroup G) [N.Normal]
    [Group.IsSolvable (G ⧸ N)] (ht : t ≠ 0) (hd : Nat.card (G ⧸ N) ∣ t)
    (hq : 0 < q) (hs : Nat.card N ≤ q^r) (hexp : r ≤ 12*a)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → q^a ≤ H.index)
    (hcheck : (17 * quotientMassBound t)^24 < (q:ℚ)^(12*a-r)) :
    CosetIndexRepetition G := by
  apply normal_extension_of_solvable_quotient N ht hd
  apply strict_kernel hi
  calc
    _ ≤ (17 * quotientMassBound t)^24 * (q:ℚ)^r :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
    _ < (q:ℚ)^(12*a-r) * (q:ℚ)^r := mul_lt_mul_of_pos_right hcheck (by positivity)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hexp,mul_comm, pow_mul,Nat.cast_pow]

#print axioms strict_kernel
#print axioms field_criterion
end
end HS.AlmostSimple.Weighted
