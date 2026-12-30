module

public import Witness.QuadEightProject
public import Witness.UnitPrices

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open Finset FieldGeometry

def cutoff : ℕ → ℕ
  | 6 => 1603
  | 7 => 129
  | 8 => 34
  | 9 => 18
  | 10 => 11
  | 11 => 8
  | 12 | 13 => 6
  | 14 => 5
  | 15 | 16 | 17 | 18 => 4
  | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => 3
  | _ => 2

def charge (n : ℕ) := (1+∑ i∈upper n,(i+1))*2

def Fits (n q D c : ℕ) : Prop := charge n ≤ (n-4)*D ∧
  (2^c)^2 < 2^D*q^((n-4)*D-charge n)

instance (n q D c : ℕ) : Decidable (Fits n q D c) := by unfold Fits; infer_instance

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 18000 in
theorem checks : ∀ i : Fin 103, 6 ≤ i.val →
    Fits i.val (cutoff i.val) 32 208 ∨ Fits i.val (cutoff i.val) 64 543 ∨
    Fits i.val (cutoff i.val) 96 962 ∨ Fits i.val (cutoff i.val) 128 1447 := by
  decide +kernel

theorem Fits.expand {n q Q D c : ℕ} (h : Fits n Q D c) (hq : 1<q) (hc : Q≤q) :
    (2^c)^2 * q^charge n < (2*q^(n-4))^D := by
  obtain ⟨he,ht⟩ := h
  rw [mul_pow,←pow_mul q,←Nat.sub_add_cancel he,pow_add q (_-_),←mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _)
  exact ht.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))

#print axioms checks

end
end HS.AlmostSimple.Quadratic
