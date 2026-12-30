module

public import Witness.UnitSolvable
public import Witness.UnitHigh

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def expBound (n : ℕ) := if 6≤n then exponent n else 1
def bits (q n : ℕ) := (q^expBound n).log2+1

theorem size_field [Finite K] (h : FieldSize K q) :
    ∃ p f : ℕ, p.Prime ∧ CharP K p ∧ 0<f ∧ q=p^f := by
  obtain ⟨l,hl,hc,_⟩ := char_dvd h
  letI : CharP K l := hc
  letI := Fintype.ofFinite K
  obtain ⟨j,_,he⟩ := FiniteField.card K l
  rw [←Nat.card_eq_fintype_card,h.card] at he
  obtain ⟨f,_,hf⟩ := (Nat.dvd_prime_pow hl).mp
    ((dvd_pow_self q (by decide : 2≠0)).trans (dvd_of_eq he))
  have hq := h.two
  exact ⟨l,f,hl,hc,Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at hf; omega),hf⟩

theorem bound_outer {f : ℕ} (hp : p.Prime) (he : q=p^f) (hn : 3≤n)
    (hm : 100 ≤ bits q n) : 2*f*Nat.gcd (q+1) n ≤ (bits q n)^2 := by
  have hx : 2^(f*expBound n) ≤ q^expBound n := by rw [he,←pow_mul]; exact Nat.pow_le_pow_left hp.two_le _
  have hh : f*expBound n < bits q n := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (hx.trans_lt Nat.lt_log2_self)
  have hle : Nat.gcd (q+1) n ≤ 5*expBound n := by
    apply (Nat.le_of_dvd (by omega : 0<n) (Nat.gcd_dvd_right (q+1) n)).trans
    unfold expBound exponent
    split <;> omega
  calc
    _ ≤ 2*f*(5*expBound n) := Nat.mul_le_mul_left _ hle
    _ = 10*(f*expBound n) := by ring
    _ ≤ bits q n*bits q n := Nat.mul_le_mul (by omega) hh.le
    _ = _ := (pow_two _).symm

theorem high_bits (hq : 2≤q) (hn : 102≤n) : 100 ≤ bits q n := by
  have he : 99≤expBound n := by unfold expBound exponent; split <;> omega
  have hh := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he).trans (Nat.pow_le_pow_left hq _)
  exact Nat.succ_le_succ ((Nat.le_log2 (pow_ne_zero _ (by omega : q≠0))).mpr hh)

#print axioms bound_outer
#print axioms high_bits

end
end HS.AlmostSimple.Hermitian
