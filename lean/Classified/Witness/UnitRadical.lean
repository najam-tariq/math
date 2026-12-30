module

public import Witness.UnitFactors
public import Mathlib.Data.Int.NatAbs

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Finset BinaryMass
variable {n q p : ℕ}

def support (q n : ℕ) := q * ∏ i∈upper n, term q (i+1)

theorem support_pos (hq : 2≤q) (n : ℕ) : 0<support q n :=
  Nat.mul_pos (by omega) (Finset.prod_pos (fun _ _ => term_pos hq (by omega)))

theorem support_dvd [Finite K] (h : FieldSize K q) (hn : 3≤n) (hp : p.Prime)
    (hd : p ∣ Nat.card (PSU K n)) : p ∣ support q n := by
  have he := congrArg Int.natAbsHom (projective_card h hn)
  rw [map_prod] at he
  have ha : p ∣ ∏ i∈range n, q^i*term q (i+1) := by
    simp only [map_mul,map_pow,Int.natAbsHom_apply,Int.natAbs_natCast] at he
    unfold term
    rw [←he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  obtain ⟨i,hi,hp'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp ha
  rcases hp.dvd_mul.mp hp' with hq|ht
  · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hq) _
  obtain ⟨j,hj,hj'⟩ := push_up q (Nat.succ_pos i) (mem_range.mp hi)
  exact dvd_mul_of_dvd_right ((ht.trans hj').trans (dvd_prod_of_mem (fun i => term q (i+1)) hj)) _

theorem support_bound (hq : 2≤q) (n : ℕ) :
    support q n ≤ q^(1+∑ i∈upper n, (i+2)) := by
  rw [pow_add,pow_one]
  apply Nat.mul_le_mul_left
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => term_bound hq (i+1)

def exponent (n : ℕ) := 2*(n/2-1)

theorem support_room {m : ℕ} (hn : 6≤n) (hm : 100 ≤ m) (he : exponent n ≤ m) :
    (1+∑ i∈upper n, (i+2))*2 ≤ exponent n*(m+1) := by
  have hsum (k : ℕ) : (∑ i∈range k, (i+2))*2=k*(k+3) := by
    rw [sum_add_distrib,Nat.add_mul,sum_range_id_mul_two,sum_const,card_range,smul_eq_mul]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  have ha := Finset.sum_sdiff (f:=fun i => i+2) (range_mono (show n/2≤n by omega))
  have hb : (∑ i∈upper n, (i+2))*2+(n/2)*(n/2+3)=n*(n+3) := by
    rw [←hsum,←Nat.add_mul,upper,ha,hsum]
  let d := n/2
  have hd : 3≤d := by unfold d; omega
  have he' : exponent n=2*d-2 := by unfold exponent d; omega
  have hn' : n≤2*d+1 := by unfold d; omega
  have ht := Nat.mul_le_mul hn' (Nat.add_le_add_right hn' 3)
  change _ + d*(d+3)=_ at hb
  by_cases h : 14≤d
  · refine le_trans ?_ (Nat.mul_le_mul_left (exponent n) (Nat.add_le_add_right he 1))
    have hh : exponent n+2=2*d := by omega
    nlinarith [Nat.mul_le_mul_left d h]
  refine le_trans ?_ (Nat.mul_le_mul_left (exponent n) (Nat.add_le_add_right hm 1))
  have hh : exponent n+2=2*d := by omega
  nlinarith [Nat.mul_le_mul_left d (by omega : d≤13)]

#print axioms support_room
#print axioms support_dvd
#print axioms support_bound

end
end HS.AlmostSimple.Hermitian
