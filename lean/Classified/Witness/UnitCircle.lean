module

public import Witness.UnitDouble
public import Witness.EvenTrace

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

theorem two_preimages {a b : K} (ha : norm a=1) (hb : norm b=1)
    (he : star a-a=star b-b) (hne : b≠a) : b= -star a := by
  apply eq_neg_of_add_eq_zero_left
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [zero_mul]
  unfold norm at ha hb
  linear_combination hb - ha + b*he

theorem choose_phase [Finite K] (h : FieldSize K q) (M : AddSubgroup (traceZero K)) (hm : M≠⊤)
    {d : K} (hd : d≠0) (f : K → traceZero K) (hf : ∀ b, (f b).val=(star b-b)*d) :
    ∃ b, norm b=1 ∧ f b∉M := by
  by_contra! he
  let C := {b : K // norm b=1}
  let g : C → M := fun b => ⟨f b.val,he _ b.property⟩
  have aux {a b : C} (e : g a=g b) (hn : b≠a) : b.val= -star a.val := by
    have hh : (f a.val).val=(f b.val).val := congrArg (fun u : M => u.val.val) e
    rw [hf,hf] at hh
    exact two_preimages a.property b.property (mul_right_cancel₀ hd hh) (fun h => hn (Subtype.ext h))
  have ht := Polar.fiber_two g (fun _ _ _ h1 h2 hn hn' =>
    Subtype.ext ((aux h1 hn).trans (aux h2 hn').symm))
  have hc : Nat.card C=q+1 := norm_card h (star_one K) one_ne_zero
  have hh := M.index_mul_card
  rw [trace_card h] at hh
  have hq : 2≤M.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨M.index_ne_zero_of_finite,mt AddSubgroup.index_eq_one.mp hm⟩
  have := (Nat.mul_le_mul_right (Nat.card M) hq).trans_eq hh
  omega

#print axioms choose_phase

end
end HS.AlmostSimple.Hermitian
