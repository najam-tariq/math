import NT.Combinatorics.MincNine.Model
import Mathlib.Data.Nat.Digits.Defs

namespace Minc
open Finset
open scoped BigOperators

theorem row_val_le (r : Row) (j : I) : r.val j≤3 := by
  unfold Row.val
  split_ifs <;> decide

theorem row_sum (r : Row) : ∑ j,r.val j=3 := by
  simp [Row.val,Finset.sum_add_distrib]

def packN {n : ℕ} (r : Fin n→ℕ) : ℕ := ∑ j,r j*4^j.val

theorem packN_succ {n : ℕ} (r : Fin (n+1)→ℕ) :
    packN r=r 0+4*packN (fun j=>r j.succ) := by
  rw [packN,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  dsimp [packN]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  rw [pow_succ]
  ring

theorem digit_packN {n : ℕ} (r : Fin n→ℕ) (hr : ∀ j,r j<4) (j : Fin n) :
    (packN r/4^j.val)%4=r j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    revert j
    refine Fin.cases ?_ (fun j=> ?_)
    · simp only [packN_succ,Fin.val_zero,pow_zero,Nat.div_one]
      simpa [Nat.add_mod,Nat.mod_eq_of_lt (hr 0)]
    · simp only [packN_succ,Fin.val_succ]
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      have hh : (r 0+4*packN (fun j=>r j.succ))/4=packN (fun j=>r j.succ) := by
        have hz := hr 0
        omega
      rw [hh]
      exact ih (fun j=>r j.succ) (fun j=>hr j.succ) j

theorem pack_add (r s : I→ℕ) : pack (fun j=>r j+s j)=pack r+pack s := by
  simp only [pack,add_mul,Finset.sum_add_distrib]

theorem pack_const_three : pack (fun _=>3)=4^9-1 := by
  change packN (fun _ : Fin 9=>3)=4^9-1
  simp only [packN_succ]
  rfl

private theorem pack_exchange_int {J : Type*} [Fintype J] [DecidableEq J]
    (u weight : J→ℤ) {i j : J} (h : i≠j) :
    (∑ x,u (Equiv.swap i j x)*weight x) =
      (∑ x,u x*weight x) + (u j-u i)*(weight i-weight j) := by
  have hh (x : J) :
      u (Equiv.swap i j x)*weight x =
        u x*weight x +
          (if x=i then (u j-u i)*weight i else 0) +
          (if x=j then (u i-u j)*weight j else 0) := by
    by_cases hi : x=i
    · subst x; simp [h]; ring
    · by_cases hj : x=j
      · subst x; simp [h.symm]; ring
      · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne]
  simp only [hh,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',mem_univ,if_true]
  ring

theorem pack_swap_lt (r : I→ℕ) {i j : I} (h : i<j) (hm : r i<r j) :
    pack (fun x=>r (Equiv.swap i j x))<pack r := by
  have hh := pack_exchange_int (fun x=>(r x:ℤ)) (fun x=>(4:ℤ)^x.val) h.ne
  have hpow : (4:ℤ)^i.val < (4:ℤ)^j.val :=
    pow_lt_pow_right₀ (by norm_num) (show i.val<j.val from h)
  have hd : (0:ℤ)<(r j:ℤ)-r i := by exact_mod_cast (show (0:ℤ)<(r j:ℤ)-r i by omega)
  have he := mul_neg_of_pos_of_neg hd (sub_neg.mpr hpow)
  have hl : (∑ x,(r (Equiv.swap i j x):ℤ)*(4:ℤ)^x.val) <
      (∑ x,(r x:ℤ)*(4:ℤ)^x.val) := by
    rw [hh]
    exact add_lt_of_neg_right _ he
  unfold pack
  exact_mod_cast hl

end Minc
