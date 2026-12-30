module

public import Witness.UnitPhase

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def Choice (x y : K) := y=x ∨ y= -star x

theorem Choice.fixed {x y : K} (h : Choice x y) : star (y-x)=y-x := by
  rcases h with rfl | rfl
  · simp
  rw [star_sub,star_neg,star_star]
  ring

theorem Choice.neg {x y : K} (h : Choice x y) (hne : y≠x) : y= -star x :=
  Or.resolve_left h hne

theorem rigid_comparison {c c' b b' d : K} (hc : Choice c c') (hne : c'≠c)
    (hb : Choice b b') (hd : star d≠d)
    (ht : Choice (c+d*(b-c)) (c'+d*(b'-c'))) : b=c := by
  have h0 : star ((b'-c')-(b-c))=(b'-c')-(b-c) := by
    rw [show (b'-c')-(b-c)=b'-b-(c'-c) by ring,star_sub,hb.fixed,hc.fixed]
  have h1 := ht.fixed
  rw [show c'+d*(b'-c')-(c+d*(b-c))=c'-c+d*((b'-c')-(b-c)) by ring,
    star_add,hc.fixed,StarMul.star_mul,h0,add_right_inj,mul_comm d] at h1
  have h2 : b'-c'=b-c := sub_eq_zero.mp (by
    by_contra e
    exact hd (mul_left_cancel₀ e h1))
  have hb' : b'≠b := by intro e; rw [e] at h2; exact hne (sub_right_inj.mp h2)
  have hx : star (b-c)= -(b-c) := by
    rw [star_sub]
    linear_combination -h2 + (hb.neg hb') - (hc.neg hne)
  have ht' : c'+d*(b'-c')≠c+d*(b-c) := by rw [h2]; exact fun e => hne (add_right_cancel e)
  have he := ht.neg ht'
  rw [h2,hc.neg hne,star_add,StarMul.star_mul,hx] at he
  apply sub_eq_zero.mp
  by_contra hn
  apply hd
  apply mul_left_cancel₀ hn
  linear_combination -he

#print axioms rigid_comparison

end
end HS.AlmostSimple.Hermitian
