module

public import Witness.SymplecticPlane

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

def shear (v w : V) : sp B := tr B (v+w)*tr B w*tr B v

theorem shear_apply {v w : V} (h : B.pair v w=0) (x : V) :
    (shear B v w).val x=x+B.pair v x • w+B.pair w x • v := by
  simp only [shear,act_mul,tr_apply,map_add,LinearMap.add_apply,map_smul,
    B.alt,h,sym B w v,add_zero,add_smul,smul_add]
  abel_nf
  simp [two_smul,twice]

theorem shear_comm {v w : V} (h : B.pair v w=0) : Commute (tr B v) (shear B v w) := by
  have ht : B.pair v (v+w)=0 := by rw [map_add,B.alt,h,add_zero]
  exact (((tr_comm B _ _).mpr ht).mul_right ((tr_comm B _ _).mpr h)).mul_right (Commute.refl _)

theorem shear_sym {v w : V} (h : B.pair v w=0) : shear B v w=shear B w v := by
  apply sp_ext B
  intro x
  rw [shear_apply B h,shear_apply B ((sym B w v).trans h),add_right_comm]

theorem shear_mul {v w z : V} (hw : B.pair v w=0) (hz : B.pair v z=0) :
    shear B v w * shear B v z =
      (if B.pair w z=0 then 1 else tr B v) * shear B v (w+z) := by
  have hp : B.pair v (w+z)=0 := by rw [map_add,hw,hz,zero_add]
  apply sp_ext B
  intro x
  rw [act_mul,shear_apply B hw,shear_apply B hz,act_mul,shear_apply B hp]
  rcases bits (B.pair w z) with h|h
  · simp only [map_add,LinearMap.add_apply,map_smul,smul_eq_mul,B.alt,hw,hz,sym B w v,h,
      mul_zero,add_zero,if_true,act_one,smul_add,add_smul]
    abel
  · rw [if_neg (by rw [h]; exact one_ne_zero),tr_apply]
    simp only [map_add,LinearMap.add_apply,map_smul,smul_eq_mul,B.alt,hw,hz,sym B w v,h,
      mul_zero,mul_one,add_zero,smul_add,add_smul]
    abel

theorem shear_conj (g : sp B) (v w : V) :
    g*shear B v w*g⁻¹=shear B (g.val v) (g.val w) := by
  rw [shear,shear,←map_add,←conj_tr,←conj_tr,←conj_tr]
  group

theorem shear_trivial (v : V) : shear B v 0=1 := by
  simp [shear,tr_zero,tr_sq]

theorem shear_self (v : V) : shear B v v=1 := by
  simp [shear,twice,tr_zero,tr_sq]

#print axioms shear_mul
#print axioms shear_conj

end
end HS.AlmostSimple.BinarySp
