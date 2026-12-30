module

public import Witness.QuadUniqueLift

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section


variable {q d r s : ℕ}

theorem triality_factor (hq : 2≤q) (hd : 3≤d)
    (hv : q^(d-2+s)+1 ∣ q^d-1) : d=4 ∧ s=0 := by
  have hqd : 1<q^d := one_lt_pow₀ hq (by omega)
  have hlt : q^(d-2+s)+1 ≤ q^d-1 := Nat.le_of_dvd (by omega) hv
  have hs : s<2 := by
    by_contra! e
    have hu : q^d≤q^(d-2+s) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha : q^(d-2+s)+1 ∣ q^(2-s)+1 := by
    have hm : q^(d-2+s)+1 ∣ (q^(d-2+s)+1)*q^(2-s) := dvd_mul_right _ _
    rw [add_mul,one_mul,←pow_add,show d-2+s+(2-s)=d by omega] at hm
    have hh := Nat.dvd_sub hm hv
    rwa [show q^d+q^(2-s)-(q^d-1)=q^(2-s)+1 by omega] at hh
  have he : d-2+s ≤ 2-s := by
    by_contra! e
    have ht := Nat.le_of_dvd (by omega : 0<q^(2-s)+1) ha
    have hu := Nat.pow_lt_pow_right hq e
    omega
  have hs0 : s=0 := by omega
  subst s
  by_cases h4 : d=4
  · exact ⟨h4,rfl⟩
  have h3 : d=3 := by omega
  subst d
  change q^1+1 ∣ q^2+1 at ha
  rw [pow_one,pow_two] at ha
  have hm := Nat.dvd_sub (dvd_mul_right (q+1) q) ha
  rw [add_mul,one_mul,show q*q+q-(q*q+1)=q-1 by omega] at hm
  have ht := Nat.le_of_dvd (by omega : 0<q-1) hm
  omega

theorem dimension_from_pairs (hq : 2≤q) (hd : 3≤d) (hr : 1≤r) (hu : r≤d)
    (hv : (q^(d-1)-1)*(q^(d-2+s)+1) ∣ (q^r-1)*(q^(r-1)-1)) :
    r=1 ∨ (d=4 ∧ s=0 ∧ r=4) := by
  by_cases h1 : r=1
  · exact Or.inl h1
  have hp : 0<q^r-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
  have ht : 0<q^(r-1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
  have he : r=d := by
    by_contra hn
    have ha : q^r-1≤q^(d-1)-1 := Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by omega) (by omega)) 1
    have hb : q^(r-1)≤q^(d-2+s) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (not_lt.mpr (Nat.le_of_dvd (Nat.mul_pos hp ht) hv))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : q^(r-1)-1<q^(d-2+s)+1) hp)
        (Nat.mul_le_mul_right _ ha))
  subst r
  rw [mul_comm (q^d-1),Nat.mul_dvd_mul_iff_left ht] at hv
  obtain ⟨ha,hb⟩ := triality_factor hq hd hv
  exact Or.inr ⟨ha,hb,ha⟩

#print axioms dimension_from_pairs

end
end HS.AlmostSimple.Quadratic
