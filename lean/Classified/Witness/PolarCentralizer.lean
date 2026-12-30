module

public import Witness.PolarRadical

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v w z : V} {p : ℕ}

theorem perp_line (hv : v≠0) (h : ∀ x, B.pair v x=0 → B.pair w x=0) :
    ∃ a : K, w=a • v := by
  obtain ⟨u,hu⟩ := partner B hv
  refine ⟨B.pair w u,sub_eq_zero.mp (B.nondeg _ ?_)⟩
  intro x
  have ht := h (x-B.pair v x • u) (by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul] at ht
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  exact ht

theorem shear_inj (hv : v≠0) (h2 : (2:K)≠0)
    (hw : B.pair v w=0) (hz : B.pair v z=0) (he : shear B v w=shear B v z) : w=z := by
  obtain ⟨u,hu⟩ := partner B hv
  have h := congrArg (fun g : sp B => g.val u) he
  try dsimp only at h
  rw [shear_apply B hw,shear_apply B hz,hu,one_smul,one_smul,add_assoc,add_assoc,add_right_inj] at h
  have hh := congrArg (B.pair · u) h
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,hu,mul_one,←two_mul] at hh
  rw [mul_left_cancel₀ h2 hh,add_left_inj] at h
  exact h

theorem fixed_perp {g : sp B} (hv : v≠0)
    (h : ∀ w, B.pair v w=0 → g.val w=w) :
    ∃ a, g=tr B v a := by
  obtain ⟨u,hu⟩ := partner B hv
  have hh (x) (hx : B.pair v x=0) : B.pair (g.val u-u) x=0 := by
    have ht := g.property u x
    rw [h x hx] at ht
    rw [map_sub,LinearMap.sub_apply,ht,sub_self]
  obtain ⟨a,ha⟩ := perp_line B hv hh
  refine ⟨a,sp_ext B ?_⟩
  intro x
  have ht := h (x-B.pair v x • u) (by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,sub_eq_iff_eq_add.mp ha,smul_add,smul_smul] at ht
  rw [tr_apply,mul_comm a]
  rw [sub_eq_iff_eq_add.mp ht]
  abel

def dilation (a : K) (ha : a^2=1) : sp B := by
  let f : V →ₗ[K] V := a • LinearMap.id
  have hf : Function.Involutive f := fun x => by
    change a • a • x = x
    rw [←mul_smul,←pow_two,ha,one_smul]
  exact ⟨{ f with invFun := f, left_inv := hf, right_inv := hf },by
    intro x y
    change B.pair (a • x) (a • y)=_
    rw [map_smul,map_smul,LinearMap.smul_apply,←mul_smul,←pow_two,ha,one_smul]⟩

theorem dilation_center (a : K) (ha : a^2=1) : dilation B a ha ∈ Subgroup.center (sp B) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact sp_ext B fun x => map_smul g.val a x

#print axioms fixed_perp
#print axioms shear_inj

end
end HS.AlmostSimple.Polar
