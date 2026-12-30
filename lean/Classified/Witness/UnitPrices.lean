module

public import Witness.UnitSocle
public import Witness.ProjectiveEnvelope
public import Witness.ProjectiveMassCap

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open FieldGeometry Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem price64 : Accept 64 8 543 := by decide +kernel
theorem price128 : Accept 128 9 1447 := by decide +kernel

theorem cap (i : Fin 176) : quotientMassBound (2*i.val) ≤ 6 := by
  by_cases h : i.val<148
  · exact cap_six ⟨i.val,h⟩
  have hx : ∀ j : Fin 28, quotientMassBound (2*(j.val+148)) ≤ 6 := by decide +kernel
  have hy : quotientMassBound (2*(i.val-148+148)) ≤ 6 := hx ⟨i.val-148,by omega⟩
  rwa [Nat.sub_add_cancel (by omega : 148 ≤ i.val)] at hy

def cutoff : ℕ → ℕ
  | 6 => 89
  | 7 => 130
  | 8 => 22
  | 9 => 26
  | 10 => 11
  | 11 => 12
  | 12 => 7
  | 13 => 8
  | 14 | 15 => 6
  | 16 | 17 => 5
  | 18 | 19 | 20 | 21 | 22 | 23 => 4
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 35 => 3
  | _ => 2

def charge (n : ℕ) := (1+∑ i∈upper n, (i+2))*2

def Enough (n q w D c : ℕ) : Prop :=
  (2^c*w^D)^2 < q^(exponent n*D-charge n)

instance (n q w D c : ℕ) : Decidable (Enough n q w D c) := by unfold Enough; infer_instance

def Accepted (n q w : ℕ) :=
  Enough n q w 32 208 ∨ Enough n q w 64 543 ∨ Enough n q w 96 962 ∨ Enough n q w 128 1447

instance (n q w : ℕ) : Decidable (Accepted n q w) := by unfold Accepted; infer_instance

theorem checks : ∀ i : Fin 102, 6 ≤ i.val →
    Accepted i.val (max 3 (cutoff i.val)) 6 ∧
    (cutoff i.val≤2 → Accepted i.val 2 2) := by decide +kernel

#print axioms price64
#print axioms price128
#print axioms cap
#print axioms checks

end
end HS.AlmostSimple.Hermitian
