module

public import Witness.UnitRows

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Finset
variable {n q i p : ℕ}

def term (q i : ℕ) := ((q:ℤ)^i-(-1)^i).natAbs

theorem term_pos (hq : 2≤q) (hi : 0 < i) : 0<term q i := by
  apply Int.natAbs_pos.mpr
  apply sub_ne_zero.mpr
  intro e
  have he := congrArg Int.natAbs e
  simp at he
  omega

theorem term_bound (hq : 2≤q) (i : ℕ) : term q i≤q^(i+1) := by
  apply (Int.natAbs_sub_le _ _).trans
  simp only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg,Int.natAbs_one,one_pow]
  rw [pow_succ]
  have he := Nat.mul_le_mul_left (q^i) hq
  have hh : 0<q^i := pow_pos (by omega) i
  omega

theorem term_double (q i : ℕ) : term q i ∣ term q (2*i) := by
  unfold term
  rw [mul_comm 2,pow_mul,pow_mul,sq_sub_sq,Int.natAbs_mul]
  exact dvd_mul_left _ _

def upper (n : ℕ) := range n \ range (n/2)

theorem push_up (q : ℕ) {i : ℕ} (hi : 0 < i) (hl : i ≤ n) :
    ∃ j∈upper n, term q i ∣ term q (j+1) := by
  by_cases h : 2*i ≤ n
  · obtain ⟨j,hj,he⟩ := push_up q (i:=2*i) (by omega) h
    exact ⟨j,hj,(term_double q i).trans he⟩
  refine ⟨i-1,mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun e => ?_⟩,by rw [Nat.sub_add_cancel hi]⟩
  have := mem_range.mp e
  omega
termination_by n-i
decreasing_by omega

#print axioms push_up

end
end HS.AlmostSimple.Hermitian
