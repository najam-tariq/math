module

public import Witness.QuadStrong

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryMass Finset
variable {n q m p r d : ℕ}


def upper (n : ℕ) := range n \ range (n/2)
def peak (q n : ℕ) := q * ∏ i∈upper n, (q^(i+1)-1)

theorem peak_pos (hq : 1<q) (n : ℕ) : 0<peak q n :=
  Nat.mul_pos (by omega) (prod_pos fun _ _ => Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega)))

theorem push_up (hq : 1<q) {i : ℕ} (hi : 0 < i) (hl : i ≤ n) :
    ∃ j∈upper n, q^i-1 ∣ q^(j+1)-1 := by
  by_cases h : 2*i ≤ n
  · obtain ⟨j,hj,he⟩ := push_up hq (i:=2*i) (by omega) h
    refine ⟨j,hj,dvd_trans ?_ he⟩
    rw [mul_comm 2,pow_mul]
    refine ⟨q^i+1,?_⟩
    have ht := one_lt_pow₀ hq hi.ne'
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]
    omega
  refine ⟨i-1,mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun e => ?_⟩,by rw [Nat.sub_add_cancel hi]⟩
  have := mem_range.mp e
  omega
termination_by n-i
decreasing_by omega

theorem peak_dvd (hq : 1<q) (hp : p.Prime) (hd : p∣linearSize q n) : p∣peak q n := by
  have hpart : part q n=∏ i∈range n,(q^(i+1)-1) := by
    clear hd
    induction n with
    | zero => simp [part]
    | succ i ih =>
      rw [part,prod_range_succ,ih]
  rw [linearSize_eq,hpart] at hd
  rcases hp.dvd_mul.mp hd with he|he
  · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow he) _
  obtain ⟨i,hi,he'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp he
  obtain ⟨j,hj,hj'⟩ := push_up hq (Nat.succ_pos i) (mem_range.mp hi)
  exact dvd_mul_of_dvd_right ((he'.trans hj').trans (dvd_prod_of_mem (fun i => q^(i+1)-1) hj)) _

theorem peak_bound (q n : ℕ) : peak q n ≤ q^(1+∑ i∈upper n,(i+1)) := by
  rw [peak,pow_add,pow_one,←prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul_left q (prod_le_prod' fun i _ => Nat.sub_le _ _)

#print axioms peak_dvd
#print axioms peak_bound

end
end HS.AlmostSimple.Quadratic
