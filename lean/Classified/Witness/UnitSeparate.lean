module

public import Witness.UnitConnected

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)} {r s z z' : Vec K n} [Finite K]

theorem separate (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hr : View F v u r s) (hx : View F v u x y) (hz : View F v u z z')
    (hg : GoodAt F v u r s) (ha : pair r x≠ -star (pair r x))
    (hb : ¬GoodAt F v u z z') : pair z x=pair z r := by
  obtain ⟨a,ht⟩ := par_exists h
  have hd := scale_nonfixed ha (par_ne ht) a.toAdd.property
  have h0 : 1+par a*pair r x≠0 := by intro e; apply hd; rw [e,star_zero]
  have hw := hr.bend hx (sym_pair (hg _ _ hx)) a h0
  have hw' := good_neighbor h hn hv hr hw hg (by
    rw [right_smul,right_add,right_smul,show pair r r=0 from hr.linked.source,mul_zero,add_zero]
    exact bend_ne a.toAdd.property ha h0)
  have he := skew_of_bad h hn hv hw hz hw' hb
  rw [bend_pair _ h0] at he
  exact two_skew (skew_of_bad h hn hv hx hz (good_neighbor h hn hv hr hx hg ha) hb)
    (skew_of_bad h hn hv hr hz hg hb) (by rw [star_inv₀]; exact fun e => hd (inv_injective e)) he

theorem global_rule (h : FieldSize K q) (hn : 3≤n) (hv : Aligned F v u) :
    (∀ x y r s, View F v u x y → View F v u r s → pair y s=pair x r) ∨
    (∀ x y r s, View F v u x y → View F v u r s → pair y s= -star (pair x r)) := by
  by_cases hd : ∀ x y r s, View F v u x y → View F v u r s → pair y s= -star (pair x r)
  · exact Or.inr hd
  push Not at hd
  obtain ⟨r,s,x,y,hr,hx,he⟩ := hd
  have hf : pair s y=pair r x := Or.resolve_right (View.choice h hn hv hr hx) he
  have ha : pair r x≠ -star (pair r x) := fun e => he (hf.trans e)
  have hg : GoodAt F v u r s := fun _ _ hz => consistent_row h hn hv hr hx hz hf ha
  have hall (z z') (hz : View F v u z z') : GoodAt F v u z z' := by
    by_contra hb
    obtain ⟨a,ht⟩ := par_exists h
    have hw := separate h hn hv hr hx hz hg ha hb
    have hh := separate h hn hv hr (hx.shift hv a) hz hg (by
      rw [right_add,right_smul,←flip v r,hr.left,star_one,mul_one,star_add,
        show star (par a)= -par a from a.toAdd.property,neg_add,neg_neg]
      exact fun e => ha (add_right_cancel e)) hb
    rw [right_add,right_smul,←flip v z,hz.left,star_one,mul_one,hw,add_eq_left] at hh
    exact par_ne ht hh
  exact Or.inl fun _ _ _ _ h1 h2 => hall _ _ h2 _ _ h1

#print axioms global_rule

end
end HS.AlmostSimple.Hermitian
