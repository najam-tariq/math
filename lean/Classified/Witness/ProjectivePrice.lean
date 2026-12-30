module

public import Witness.BinaryMassSmall

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry


open BinaryMass Finset Real
noncomputable section

/-- After charging one copy of each prime to the group order,
only small primes have a factor above one. -/
def excess (D p : ℕ) : ℝ := max 1 (factor p ^ D / p)

theorem factor_le {p q : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) : factor q ≤ factor p := by
  have h := Real.sqrt_le_sqrt (show (p:ℝ) ≤ q by exact_mod_cast hq)
  apply (div_le_div_iff₀ (sub_pos.mpr (root_gt (hp.trans hq))) (sub_pos.mpr (root_gt hp))).mpr
  nlinarith

theorem excess_trivial {B D p : ℕ} (hb : 2 ≤ B) (ht : num B ^ D ≤ B * den B ^ D)
    (hp : B ≤ p) : excess D p=1 := by
  apply max_eq_left
  apply (div_le_iff₀ (by exact_mod_cast (show 0<p by omega))).mpr
  rw [one_mul]
  have hd : 0 < (den B : ℝ) := by exact_mod_cast (show 0 < den B from Nat.sub_pos_of_lt (num_gt hb))
  refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_factor (hb.trans hp)))
    ((factor_le hb hp).trans (upper_factor hb)) D).trans ?_
  rw [div_pow]
  refine le_trans ?_ (show (B:ℝ) ≤ p by exact_mod_cast hp)
  apply (div_le_iff₀ (pow_pos hd _)).mpr
  exact_mod_cast ht

def costDen (D p : ℕ) := p * den p ^ D
def costNum (D p : ℕ) := max (costDen D p) (num p ^ D)

theorem cost_pos {p : ℕ} (hp : 2 ≤ p) (D : ℕ) : 0 < costDen D p :=
  Nat.mul_pos (by omega) (pow_pos (Nat.sub_pos_of_lt (num_gt hp)) D)

theorem cost_bound {p : ℕ} (hp : 2 ≤ p) (D : ℕ) :
    excess D p ≤ (costNum D p:ℝ) / costDen D p := by
  have hd : 0 < (costDen D p:ℝ) := by exact_mod_cast cost_pos hp D
  apply max_le
  · exact (one_le_div hd).mpr (by exact_mod_cast (le_max_left (costDen D p) (num p ^ D)))
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (one_le_factor hp))
    (upper_factor hp) D) hpos.le).trans ?_
  rw [div_pow,div_div]
  have he : (den p:ℝ)^D * p = (costDen D p:ℝ) := by
    rw [mul_comm,costDen,Nat.cast_mul,Nat.cast_pow]
  rw [he]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (le_max_right (costDen D p) (num p ^ D))) hd.le

def Accept (D k c : ℕ) : Prop :=
  2 ≤ 2^k ∧ num (2^k)^D ≤ 2^k * den (2^k)^D ∧
  block (masked 0 (costNum D)) k 0 ≤ 2^c * block (masked 0 (costDen D)) k 0

instance (D k c : ℕ) : Decidable (Accept D k c) := by unfold Accept; infer_instance

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem price32 : Accept 32 7 208 := by decide +kernel
theorem price96 : Accept 96 9 962 := by decide +kernel

#print axioms cost_bound
#print axioms price32
#print axioms price96
end

end HS.AlmostSimple.FieldGeometry
