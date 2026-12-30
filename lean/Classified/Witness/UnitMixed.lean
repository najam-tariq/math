module

public import Witness.UnitView

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)} {r s z z' : Vec K n} [Finite K]

theorem mixed_equal (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hr : View F v u r s) (hx : View F v u x y) (hz : View F v u z z')
    (he : pair s y=pair r x) (ha : pair r x≠ -star (pair r x))
    (hb : pair z' s≠pair z r) : pair z x=pair z r := by
  obtain ⟨a,ht⟩ := par_exists h
  have hd := scale_nonfixed ha (par_ne ht) a.toAdd.property
  have h0 : 1+par a*pair r x≠0 := by intro e; apply hd; rw [e,star_zero]
  have hh := View.choice h hn hv hz (hr.bend hx he a h0)
  rw [bend_pair _ h0,bend_pair _ h0] at hh
  exact rigid_comparison (View.choice h hn hv hz hr) hb (View.choice h hn hv hz hx)
    (by rw [star_inv₀]; exact fun e => hd (inv_injective e)) hh

theorem consistent_row (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hr : View F v u r s) (hx : View F v u x y) (hz : View F v u z z')
    (he : pair s y=pair r x) (ha : pair r x≠ -star (pair r x)) :
    pair z' s=pair z r := by
  by_contra hb
  obtain ⟨a,ht⟩ := par_exists h
  have hw := mixed_equal h hn hv hr hx hz he ha hb
  have hh := mixed_equal h hn hv hr (hx.shift hv a) hz (by
    rw [right_add,right_add,right_smul,right_smul,←flip u s,←flip v r,hr.left,hr.right,he])
    (by
      rw [right_add,right_smul,←flip v r,hr.left,star_one,mul_one,star_add,
        show star (par a)= -par a from a.toAdd.property,neg_add,neg_neg]
      exact fun e => ha (add_right_cancel e)) hb
  rw [right_add,right_smul,←flip v z,hz.left,star_one,mul_one,hw,add_eq_left] at hh
  exact par_ne ht hh

#print axioms consistent_row

end
end HS.AlmostSimple.Hermitian
