module

public import Witness.UnitMixed

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)} {r s z z' : Vec K n}

def GoodAt (F : MulAut (PSU K n)) (v u r s : Vec K n) :=
  ∀ x y, View F v u x y → pair y s=pair x r

theorem sym_pair {a b c d : Vec K n} (h : pair a b=pair c d) : pair b a=pair d c := by
  rw [←flip,←flip c,h]

theorem sym_skew (h : pair z r= -star (pair z r)) : pair r z= -star (pair r z) := by
  rw [flip] at h ⊢
  exact (neg_eq_iff_eq_neg.mpr h).symm

theorem good_neighbor [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hr : View F v u r s) (hx : View F v u x y)
    (hg : GoodAt F v u r s) (ha : pair r x≠ -star (pair r x)) :
    GoodAt F v u x y := by
  intro z z' hz
  exact consistent_row h hn hv hx hr hz (hg _ _ hx) (fun e => ha (sym_skew e))

theorem skew_of_bad [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hr : View F v u r s) (hz : View F v u z z')
    (hg : GoodAt F v u r s) (hb : ¬GoodAt F v u z z') :
    pair z r= -star (pair z r) := by
  by_contra ha
  exact hb (good_neighbor h hn hv hr hz hg (fun e => ha (sym_skew e)))

theorem bend_ne {a t : K} (ht : star t= -t) (ha : a≠ -star a) (hd : 1+t*a≠0) :
    (1+t*a)⁻¹*a≠ -star ((1+t*a)⁻¹*a) := by
  intro he
  have hz : star (1+t*a)≠0 := by intro e; apply hd; simpa only [star_star,star_zero] using congrArg star e
  rw [star_add,star_one,StarMul.star_mul,ht,mul_neg,mul_comm (star a)] at hz
  rw [StarMul.star_mul,star_inv₀,star_add,star_one,StarMul.star_mul,ht,mul_neg,mul_comm (star a)] at he
  field_simp at he
  apply ha
  linear_combination he

theorem two_skew {b c d : K} (hb : b= -star b) (hc : c= -star c)
    (hd : star d≠d) (he : c+d*(b-c)= -star (c+d*(b-c))) : b=c := by
  by_contra hn
  rw [star_add,StarMul.star_mul,star_sub,show star b= -b from (neg_eq_iff_eq_neg.mpr hb).symm,
    show star c= -c from (neg_eq_iff_eq_neg.mpr hc).symm] at he
  apply hd
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination -he

#print axioms good_neighbor
#print axioms bend_ne

end
end HS.AlmostSimple.Hermitian
