module

public import Witness.PolarRootCenter
public import Mathlib.Algebra.CharP.Two

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v w : V}

theorem evsym (v w : V) : B.pair v w=B.pair w v := by
  rw [skew,CharTwo.neg_eq]

theorem evsq [Finite K] (x : K) : ∃ t : K, t^2=x :=
  ((Nat.bijective_iff_injective_and_card (fun t : K => t^2)).mpr
    ⟨CharTwo.sq_injective,rfl⟩).2 x

theorem ev_inv (v : V) (a : K) : (tr B v a)⁻¹=tr B v a := by
  rw [tr_inv,CharTwo.neg_eq]

theorem ev_twice (v : V) (a : K) : tr B v a*tr B v a=1 := by
  rw [←tr_add,CharTwo.add_self_eq_zero,tr_zero]

theorem ev_inj : Function.Injective (fun x : V => tr B x 1) := by
  have step (x y : V) (hx : x≠0) (he : tr B x 1=tr B y 1) : x=y := by
    obtain ⟨t,ht,h⟩ := tr_vector B one_ne_zero hx he
    have hy : y≠0 := by intro e; apply hx; rw [h,e,smul_zero]
    rw [h,tr_scale,mul_one] at he
    have hh : t=1 := CharTwo.sq_injective ((tr_inj B hy he).trans (one_pow 2).symm)
    rwa [hh,one_smul] at h
  intro x y he
  by_cases hx : x=0
  · by_cases hy : y=0
    · exact hx.trans hy.symm
    exact (step y x hy he.symm).symm
  exact step x y hx he

theorem ev_comm (v w : V) : Commute (tr B v 1) (tr B w 1) ↔ B.pair v w=0 := by
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul,conj_tr]
  change (fun x : V => tr B x 1) ((tr B v 1).val w) = (fun x => tr B x 1) w ↔ _
  rw [(ev_inj B).eq_iff,tr_apply,one_mul,add_eq_left,smul_eq_zero]
  exact or_iff_left_of_imp (by intro h; simp [h])

theorem ev_center : Subgroup.center (sp B)=⊥ := by
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply sp_ext B
  intro x
  apply ev_inj B
  change tr B (g.val x) 1=tr B x 1
  rw [←conj_tr,←Subgroup.mem_center_iff.mp hg (tr B x 1),mul_inv_cancel_right]

theorem ev_shear_line (h : B.pair v w=0) (t : K) :
    shear B v (w+t • v)=shear B v w := by
  apply sp_ext B
  intro x
  rw [shear_apply B (by rw [map_add,map_smul,h,B.alt,smul_zero,add_zero]),shear_apply B h,
    map_add B.pair,LinearMap.add_apply,map_smul B.pair,LinearMap.smul_apply,smul_eq_mul,
    smul_add,smul_smul,add_smul,mul_comm t,←add_assoc,add_right_comm _ _ (B.pair w x • v)]
  abel_nf
  simp [two_smul,←add_smul,CharTwo.add_self_eq_zero]

#print axioms ev_inj
#print axioms ev_center

end
end HS.AlmostSimple.Polar
