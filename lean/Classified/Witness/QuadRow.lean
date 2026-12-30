module

public import Witness.QuadMiddle
public import Witness.SymplecticMass

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryGeometry Finset

structure Row where
  d : ℕ
  q : ℕ
  s : ℕ
  k : ℕ
  fs : List (ℕ × ℕ)

def Row.key (r : Row) := (r.d,r.q,r.s)
def Row.Accepted (r : Row) : Prop :=
  let a := factorValue r.fs
  r.fs.all (fun pe => fastPrime pe.1)=true ∧ a=total r.q r.s r.d ∧
    2^r.k ≤ floorIndex r.q r.s r.d ∧ fastSigma r.fs-prefixSum a r.k 0 < a

instance (r : Row) : Decidable r.Accepted := by unfold Row.Accepted; dsimp only; infer_instance

theorem Row.apply {X : Type} [Group X] [Finite X] {d q s : ℕ}
    (ho : Nat.card X∣total q s d)
    (hi : ∀ H : Subgroup X, H≠⊤ → floorIndex q s d ≤ H.index)
    (r : Row) (ha : r.Accepted) (hk : r.key=(d,q,s)) : kernelMass X<1 := by
  obtain ⟨j,l,g,k,fs⟩ := r
  simp only [Row.key,Prod.mk.injEq] at hk
  obtain ⟨rfl,rfl,rfl⟩ := hk
  obtain ⟨hp,he,hd,hc⟩ := ha
  try dsimp only at he hd hc
  have hprime : ∀ pe∈fs, pe.1.Prime :=
    fun pe h => fastPrime_sound _ (List.all_eq_true.mp hp pe h)
  have hpos := factorValue_pos hprime
  have hb := complement_le _ (2^k) k hpos le_rfl
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,sigma_eq hprime] at hu
  have hl : ((factorValue fs).divisors.filter (fun a => a*2^k ≤ factorValue fs)).sum id
      < factorValue fs := by omega
  have hm := BinarySp.mass_of_multiple (X:=X) (m:=2^k) hpos (ho.trans (dvd_of_eq he.symm))
    (fun H hH => hd.trans (hi H hH))
  apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0:ℚ) ≤ factorValue fs)
  rw [one_mul]
  exact hm.trans_lt (Nat.cast_lt.mpr hl)

#print axioms Row.apply

end
end HS.AlmostSimple.Quadratic
