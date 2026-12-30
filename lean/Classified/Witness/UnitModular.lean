module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

def modular (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | d+1, k =>
    let u := modular m a d (k/2)
    (u*u*(if k%2=0 then 1 else a))%m

theorem modular_spec (m a d k : ℕ) (hk : k<2^d) :
    (modular m a d k : ZMod m)=(a:ZMod m)^k := by
  induction d generalizing k with
  | zero =>
    have : k=0 := by simpa using hk
    rw [modular,ZMod.natCast_mod,this,pow_zero,Nat.cast_one]
  | succ d ih =>
    rw [pow_succ] at hk
    rw [modular,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ (by omega),←pow_add]
    split
    · rw [Nat.cast_one,mul_one]
      congr 1
      omega
    · rw [←pow_succ]
      congr 1
      omega

def value (m a k : ℕ) := modular m a (k.log2+1) k

theorem value_spec (m a k : ℕ) (hm : 1<m) : value m a k=1 ↔ (a:ZMod m)^k=1 := by
  haveI : NeZero m := ⟨by omega⟩
  have hlt : value m a k<m := by unfold value; rw [modular]; exact Nat.mod_lt _ (by omega)
  rw [←modular_spec m a _ k (Nat.lt_log2_self (n:=k))]
  change value m a k=1 ↔ (value m a k : ZMod m)=1
  constructor
  · intro e; rw [e,Nat.cast_one]
  intro e
  have hh := congrArg ZMod.val e
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hlt,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm] at hh
  exact hh

#print axioms value_spec

end
end HS.AlmostSimple.Hermitian
