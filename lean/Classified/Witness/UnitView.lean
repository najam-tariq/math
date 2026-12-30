module

public import Witness.UnitChoice

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)}

theorem null_smul (hx : lengthSq x=0) (b : K) : lengthSq (b • x)=0 := by
  change pair _ _=0
  rw [left_smul,right_smul,show pair x x=0 from hx,mul_zero,mul_zero]

def scaled (b : K) (a : Parameter K) : Parameter K :=
  Multiplicative.ofAdd ⟨par a*norm b,by
    change star _= -_
    rw [StarMul.star_mul,norm_fixed,show star (par a)= -par a from a.toAdd.property,
      mul_neg,mul_comm]⟩

theorem root_scaled (hx : lengthSq x=0) (b : K) (a : Parameter K) :
    root (null_smul hx b) a=root hx (scaled b a) := by
  apply congrArg (π K n)
  apply Subtype.ext
  change 1+par a • vecMulVec (b • x) (star (b • x))=1+(par a*norm b) • vecMulVec x (star x)
  rw [star_smul,vecMulVec_smul,smul_vecMulVec,smul_smul,smul_smul,mul_assoc,norm]

theorem Aligned.scale (hx : Aligned F x y) (b : K) : Aligned F (b • x) (b • y) :=
  ⟨null_smul hx.source b,null_smul hx.target b,fun a => by rw [root_scaled hx.source,root_scaled hx.target,hx.param]⟩

structure View (F : MulAut (PSU K n)) (v u x y : Vec K n) : Prop where
  linked : Aligned F x y
  left : pair v x=1
  right : pair u y=1

variable {r s z z' : Vec K n}

theorem View.choice [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (hv : Aligned F v u) (hx : View F v u x y) (hr : View F v u r s) :
    Choice (pair x r) (pair y s) :=
  chart_phase h hn hv hx.linked hr.linked hx.left hx.right hr.left hr.right

theorem View.shift (hv : Aligned F v u) (hx : View F v u x y) (a : Parameter K) :
    View F v u (x+par a • v) (y+par a • u) := by
  have hh := hv.move hx.linked a
  rw [tr_apply,tr_apply,hx.left,hx.right,mul_one] at hh
  exact ⟨hh,by simp [show pair v v=0 from hv.source,hx.left],
    by simp [show pair u u=0 from hv.target,hx.right]⟩

theorem scale_nonfixed {b t : K} (hb : b≠ -star b) (ht : t≠0) (ht' : star t= -t) :
    star (1+t*b)≠1+t*b := by
  intro he
  rw [star_add,star_one,StarMul.star_mul,ht',add_right_inj,mul_neg,mul_comm (star b),
    ←mul_neg] at he
  exact hb (mul_left_cancel₀ ht he).symm

theorem View.bend (hr : View F v u r s) (hx : View F v u x y)
    (he : pair s y=pair r x) (a : Parameter K)
    (hd : 1+par a*pair r x≠0) :
    let t := par a*pair r x
    View F v u ((1+t)⁻¹ • (x+t • r)) ((1+t)⁻¹ • (y+t • s)) := by
  have hh := hr.linked.move hx.linked a
  rw [tr_apply,tr_apply,he] at hh
  refine ⟨hh.scale _,?_,?_⟩
  · rw [right_smul,right_add,right_smul,hx.left,hr.left,mul_one,inv_mul_cancel₀ hd]
  rw [right_smul,right_add,right_smul,hx.right,hr.right,mul_one,inv_mul_cancel₀ hd]

theorem bend_pair (t : K) (ht : 1+t≠0) (x r z : Vec K n) :
    pair z ((1+t)⁻¹ • (x+t • r))=pair z r+(1+t)⁻¹*(pair z x-pair z r) := by
  rw [right_smul,right_add,right_smul]
  field_simp
  ring

#print axioms View.bend

end
end HS.AlmostSimple.Hermitian
