module

public import Witness.UnitBinary

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Finset
variable {n : ℕ} [CharP K 2]

theorem orth_sign [Fintype K] (h : FieldSize K 2) (L : Finset (Vec K n)) :
    ∑ z, (∑ x∈L, signB x z)^2 = (L.card:ℤ)*4^n := by
  classical
  have entry (x y : Vec K n) : ∑ z, signB x z*signB y z=if x=y then (4:ℤ)^n else 0 := by
    simp_rw [←sign_mul h]
    split
    · subst y
      have he : x+x=0 := by ext i; exact CharTwo.add_self_eq_zero (x i)
      rw [he]
      have hc := h.card
      rw [Nat.card_eq_fintype_card] at hc
      simp [signB,cross,Vec,hc]
    rename_i he
    exact cancel_sign h (fun e => he (by
      have hh : y+y=0 := by ext i; exact CharTwo.add_self_eq_zero (y i)
      exact add_right_cancel (e.trans hh.symm)))
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  have hu (x) (hx : x∈L) : ∑ z, ∑ y∈L, signB y z*signB x z=(4:ℤ)^n := by
    rw [sum_comm]
    simp_rw [entry]
    simp [hx]
  rw [sum_congr rfl hu]
  simp

theorem orth_count [Finite K] (h : FieldSize K 2) (L : Finset (Vec K n))
    (hl : ∀ x∈L, ∀ y∈L, cross x y=0) : L.card ≤ 2^n := by
  letI := Fintype.ofFinite K
  have hh (z) (hz : z∈L) : (∑ x∈L, signB x z)^2=(L.card:ℤ)^2 := by
    have he (x) (hx : x∈L) : signB x z=1 := by simp [signB,hl x hx z hz]
    rw [sum_congr rfl he]
    simp
  have he : (L.card:ℤ)*(L.card:ℤ)^2 ≤ (L.card:ℤ)*4^n := by
    rw [←orth_sign h L]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ L)
      (fun _ _ _ => sq_nonneg _))
    exact le_of_eq (by rw [sum_congr rfl hh]; simp)
  by_cases hx : L.card=0
  · simp [hx]
  have hb := le_of_mul_le_mul_left he (by positivity)
  rw [show (4:ℤ)=2^2 by norm_num,←pow_mul,mul_comm 2,pow_mul] at hb
  exact_mod_cast le_of_sq_le_sq hb (by positivity)

#print axioms orth_count

end
end HS.AlmostSimple.Hermitian
