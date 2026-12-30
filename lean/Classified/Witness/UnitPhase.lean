module

public import Witness.UnitAlignChart

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)} {r s : Vec K n}

theorem Aligned.move (hv : Aligned F v u) (hx : Aligned F x y) (a : Parameter K) :
    Aligned F ((transvection hv.source a.toAdd).val *ᵥ x)
      ((transvection hv.target a.toAdd).val *ᵥ y) := by
  let g := transvection hv.source a.toAdd
  let k := transvection hv.target a.toAdd
  refine ⟨(preserve g x x).trans hx.source,(preserve k y y).trans hx.target,fun b => ?_⟩
  have he := congrArg F (conj_root g hx.source b)
  have ha : F (π K n g)=π K n k := hv.param a
  rw [map_mul,map_mul,map_inv,ha,hx.param,conj_root] at he
  exact he.symm

theorem phase {t x y : K} (ht : star t= -t) (hn : t≠0)
    (he : norm x=norm y) (ha : norm (x+t)=norm (y+t)) :
    x=y ∨ x= -star y := by
  unfold norm at *
  rw [star_add,star_add,ht] at ha
  have hh : star x-x=star y-y := by
    apply mul_right_cancel₀ hn
    linear_combination ha - he
  have hz : (x-y)*(x+star y)=0 := by linear_combination he - x*hh
  simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using hz

theorem chart_phase [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hx : Aligned F x y) (hr : Aligned F r s)
    (h1 : pair v x=1) (h2 : pair u y=1) (h3 : pair v r=1) (h4 : pair u s=1) :
    pair y s=pair x r ∨ pair y s= -star (pair x r) := by
  obtain ⟨a,ha⟩ := par_exists h
  have he := Aligned.norm_eq h hn hx (hv.move hr a)
  rw [tr_apply,tr_apply,h3,h4,mul_one,right_add,right_add,right_smul,right_smul,
    ←flip u y,←flip v x,h2,h1,star_one,mul_one] at he
  exact phase a.toAdd.property (par_ne ha) (Aligned.norm_eq h hn hx hr) he

#print axioms chart_phase

end
end HS.AlmostSimple.Hermitian
