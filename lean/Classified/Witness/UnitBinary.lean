module

public import Witness.UnitMedium
public import Mathlib.Algebra.CharP.Two

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix Finset
variable {n d : ℕ}

theorem one_norm [Finite K] (h : FieldSize K 2) {b : K} (hb : b≠0) : norm b=1 := by
  rw [norm_pow h]
  let a := Units.mk0 b hb
  have he : a^Nat.card Kˣ=1 := pow_card_eq_one'
  rw [units_size h] at he
  exact congrArg Units.val he

theorem fixed_bit (h : FieldSize K 2) {b : K} (hb : star b=b) : b=0 ∨ b=1 := by
  rw [h.conj,pow_two] at hb
  by_cases he : b=0
  · exact Or.inl he
  exact Or.inr (mul_left_cancel₀ he (hb.trans (mul_one _).symm))

theorem trace_bit (h : FieldSize K 2) (b : K) :
    star b+b=0 ∨ star b+b=1 :=
  fixed_bit h (by rw [star_add,star_star,add_comm])

def cross (v w : Vec K n) := pair v w+pair w v

theorem cross_bit (h : FieldSize K 2) (v w : Vec K n) : cross v w=0 ∨ cross v w=1 := by
  rw [cross,←flip w v]
  exact trace_bit h _

theorem cross_hit [Finite K] [CharP K 2] (h : FieldSize K 2) {v : Vec K n} (hv : v≠0) :
    ∃ z, cross v z=1 := by
  obtain ⟨u,hu⟩ := partner hv
  obtain ⟨b,hb⟩ := nonfixed h
  refine ⟨b • u,(cross_bit h _ _).resolve_left ?_⟩
  rw [cross,←flip v (b • u),right_smul,hu,mul_one,add_comm]
  intro ht
  exact hb ((eq_neg_of_add_eq_zero_left ht).trans (CharTwo.neg_eq b))

open Classical in
def signB (v w : Vec K n) : ℤ := if cross v w=0 then 1 else -1

theorem cross_add (v w z : Vec K n) : cross (v+w) z=cross v z+cross w z := by
  simp only [cross,left_add,right_add]
  ring

theorem cross_comm (v w : Vec K n) : cross v w=cross w v := add_comm _ _

theorem sign_mul [CharP K 2] (h : FieldSize K 2) (v w z : Vec K n) :
    signB (v+w) z=signB v z*signB w z := by
  unfold signB
  rw [cross_add]
  rcases cross_bit h v z with he|he <;> rcases cross_bit h w z with ht|ht <;>
    simp [he,ht,CharTwo.add_self_eq_zero]

theorem cancel_sign [Fintype K] [CharP K 2] (h : FieldSize K 2) {v : Vec K n} (hv : v≠0) :
    ∑ w, signB v w=0 := by
  obtain ⟨z,hz⟩ := cross_hit h hv
  have hh := Equiv.sum_comp (Equiv.addLeft z) (signB v)
  have he (x : Vec K n) : signB v (z+x)= -signB v x := by
    have hc (a b : Vec K n) : signB a b=signB b a := by unfold signB; rw [cross_comm]
    rw [hc,sign_mul h,hc z,hc x,show signB v z= -1 by simp [signB,hz],neg_one_mul]
  simp only [Equiv.coe_addLeft,he,sum_neg_distrib] at hh
  omega

#print axioms cancel_sign

end
end HS.AlmostSimple.Hermitian
