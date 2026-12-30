module

public import Witness.PolarProjective

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v w : V}

theorem shear_pow (h : B.pair v w=0) (m : ℕ) :
    shear B v w ^ m = shear B v ((m:K) • w) := by
  induction m with
  | zero => simp [shear_trivial]
  | succ m ih =>
    rw [pow_succ,ih,shear_mul B (by rw [map_smul,h,smul_zero]) h,map_smul,
      LinearMap.smul_apply,B.alt,smul_zero,tr_zero,one_mul,Nat.cast_succ,add_smul,one_smul]

theorem shear_char (p : ℕ) [CharP K p] (h : B.pair v w=0) :
    shear B v w ^ p=1 := by
  rw [shear_pow B h,CharP.cast_eq_zero K p,zero_smul,shear_trivial]

def radical (v : V) : Subgroup (sp B) where
  carrier := {g | ∃ w, B.pair v w=0 ∧ ∃ t, g=tr B v t * shear B v w}
  one_mem' := ⟨0,by simp,0,by rw [tr_zero,shear_trivial,one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨w,hw,a,rfl⟩ ⟨z,hz,b,rfl⟩
    refine ⟨w+z,by rw [map_add,hw,hz,add_zero],a+b+B.pair w z,?_⟩
    rw [mul_assoc,←mul_assoc (shear B v w),(vec_fix_comm B (shear_fix B hw) b).eq,
      mul_assoc (tr B v b),shear_mul B hw hz,tr_add,tr_add]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨w,hw,a,rfl⟩
    have hn : B.pair v (-w)=0 := by rw [map_neg,hw,neg_zero]
    refine ⟨-w,hn,-a,?_⟩
    have he : (shear B v w)⁻¹=shear B v (-w) := by
      apply inv_eq_of_mul_eq_one_right
      rw [shear_mul B hw hn,map_neg,B.alt,neg_zero,tr_zero,add_neg_cancel,shear_trivial,one_mul]
    rw [mul_inv_rev,he,tr_inv,(vec_fix_comm B (shear_fix B hn) _).eq]

theorem radical_pow (p : ℕ) [CharP K p] {g : sp B} (hg : g∈radical B v) : g^p=1 := by
  obtain ⟨w,hw,a,rfl⟩ := hg
  rw [(vec_fix_comm B (shear_fix B hw) a).symm.mul_pow,tr_char B p,shear_char B p hw,one_mul]

theorem radical_pgroup (p : ℕ) [CharP K p] (v : V) : IsPGroup p (radical B v) := by
  intro g
  exact ⟨1,by rw [pow_one]; exact Subtype.ext (by rw [Subgroup.coe_pow,radical_pow B p g.property]; rfl)⟩

#print axioms radical_pgroup

end
end HS.AlmostSimple.Polar
