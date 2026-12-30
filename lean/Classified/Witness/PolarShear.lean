module

public import Witness.PolarOrder

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

def shear (v w : V) := tr B (v+w) 1 * tr B w (-1) * tr B v (-1)

variable {v w z : V}

theorem shear_apply (h : B.pair v w=0) (x : V) :
    (shear B v w).val x=x+B.pair v x • w+B.pair w x • v := by
  simp only [shear,act_mul,tr_apply,map_add,LinearMap.add_apply,map_smul,
    B.alt,h,skew B w v,neg_zero,mul_zero,add_zero,one_mul]
  simp only [neg_mul,one_mul,neg_smul,add_smul,smul_add]
  abel_nf
  simp

theorem shear_fix (h : B.pair v w=0) : (shear B v w).val v=v := by
  rw [shear_apply B h,B.alt,skew B w v,h,neg_zero,zero_smul,zero_smul,add_zero,add_zero]

theorem shear_mul (hw : B.pair v w=0) (hz : B.pair v z=0) :
    shear B v w * shear B v z =
      tr B v (B.pair w z) * shear B v (w+z) := by
  have hp : B.pair v (w+z)=0 := by rw [map_add,hw,hz,zero_add]
  apply sp_ext B
  intro x
  rw [act_mul,shear_apply B hw,shear_apply B hz,act_mul,shear_apply B hp]
  simp only [tr_apply,map_add,LinearMap.add_apply,map_smul,smul_eq_mul,B.alt,hw,hz,
    skew B w v,neg_zero,mul_zero,add_zero,smul_add,add_smul,mul_comm (B.pair v x)]
  abel_nf
  simp

theorem shear_conj (g : sp B) (v w : V) :
    g*shear B v w*g⁻¹=shear B (g.val v) (g.val w) := by
  rw [shear,shear,←map_add,←conj_tr,←conj_tr,←conj_tr]
  group

theorem shear_trivial (v : V) : shear B v 0=1 := by
  apply sp_ext B
  intro x
  rw [shear_apply B (by simp)]
  simp

theorem vec_fix_comm {g : sp B} (h : g.val v=v) (a : K) :
    Commute g (tr B v a) := by
  have he := conj_tr B g v a
  rw [h,mul_inv_eq_iff_eq_mul] at he
  exact he

theorem tr_fix (v : V) (c : K) : (tr B v c).val v=v := by simp [tr_apply,B.alt]

theorem act_perp {x y : V} (h : B.pair x y=1)
    (u w : perp B x y) (hu : u≠0) (hw : w≠0) :
    ∃ g : sp B, g.val x=x ∧ g.val u.val=w.val := by
  obtain ⟨z,hz,hz'⟩ := common (residual B h) hu hw
  let a := (B.pair z.val u.val)⁻¹
  let b := (B.pair w.val z.val)⁻¹
  refine ⟨tr B (w.val-z.val) b * tr B (z.val-u.val) a,?_,?_⟩
  · exact ((stabilizer B x y).mul_mem (tr_mem B (w-z) b) (tr_mem B (z-u) a)).1
  · rw [act_mul,tr_eq B u.val z.val hz,tr_eq B z.val w.val hz']

#print axioms act_perp
#print axioms shear_mul

end
end HS.AlmostSimple.Polar
