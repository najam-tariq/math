module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import Witness.BinaryAbelianOrbitCount
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section


abbrev F := ZMod 2

structure Form (V : Type) [AddCommGroup V] [Module F V] where
  pair : V →ₗ[F] V →ₗ[F] F
  alt : ∀ x, pair x x=0
  nondeg : ∀ x, (∀ y, pair x y=0) → x=0

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

theorem bits (a : F) : a=0 ∨ a=1 := (by decide : ∀ t : F, t=0 ∨ t=1) a
theorem twice (x : V) : x+x=0 := by
  rw [←one_smul F x,←add_smul,show (1:F)+1=0 by decide,zero_smul]

theorem same_of_sum {x y : V} (h : x+y=0) : x=y :=
  add_right_cancel (h.trans (twice y).symm)

theorem sym (x y : V) : B.pair x y=B.pair y x := by
  have h := B.alt (x+y)
  simp only [map_add,LinearMap.add_apply,B.alt,zero_add,add_zero] at h
  exact (same_of_sum h).symm

theorem partner {x : V} (hx : x≠0) : ∃ y, B.pair x y=1 := by
  by_contra! h
  exact hx (B.nondeg x (fun y => (bits _).resolve_right (h y)))

def sp : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ x y, B.pair (g x) (g y) = B.pair x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by
    change B.pair (g.symm x) (g.symm y) = _
    rw [←hg (g.symm x) (g.symm y),g.apply_symm_apply,g.apply_symm_apply]

theorem sp_ext {g h : sp B} (he : ∀ x, g.val x=h.val x) : g=h :=
  Subtype.ext (LinearEquiv.ext he)

@[simp] theorem act_mul (g h : sp B) (x : V) : (g*h).val x=g.val (h.val x) := rfl
@[simp] theorem act_one (x : V) : (1:sp B).val x=x := rfl
@[simp] theorem act_inv (g : sp B) (x : V) : (g⁻¹).val (g.val x)=x := g.val.symm_apply_apply x
@[simp] theorem inv_act (g : sp B) (x : V) : g.val ((g⁻¹).val x)=x := g.val.apply_symm_apply x

def tr (v : V) : sp B := by
  refine ⟨LinearEquiv.transvection (B.alt v),?_⟩
  intro x y
  simp only [LinearEquiv.transvection.apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,B.alt,mul_zero,add_zero,sym B x v]
  rw [mul_comm (B.pair v y),add_assoc (B.pair x y),twice,add_zero]

theorem tr_apply (x v : V) : (tr B v).val x=x+B.pair v x • v := rfl

theorem tr_zero : tr B 0=1 := sp_ext B (fun x => by simp [tr_apply])

theorem tr_sq (v : V) : tr B v * tr B v=1 := by
  apply sp_ext
  intro x
  simp [tr_apply,B.alt,add_assoc,twice]

theorem tr_inj : Function.Injective (tr B) := by
  have h (x y : V) (hx : x≠0) (he : tr B x=tr B y) : x=y := by
    obtain ⟨z,hz⟩ := partner B hx
    have ht := congrArg (fun g : sp B => g.val z) he
    try dsimp only at ht
    rw [tr_apply,tr_apply,hz,one_smul,add_right_inj] at ht
    rcases bits (B.pair y z) with h0|h1
    · rw [h0,zero_smul] at ht
      exact (hx ht).elim
    · rwa [h1,one_smul] at ht
  intro x y he
  by_cases hx : x=0
  · by_cases hy : y=0
    · exact hx.trans hy.symm
    exact (h y x hy he.symm).symm
  exact h x y hx he

theorem conj_tr (g : sp B) (v : V) : g * tr B v * g⁻¹ = tr B (g.val v) := by
  apply sp_ext
  intro x
  obtain ⟨y,rfl⟩ := g.val.surjective x
  simp only [act_mul,act_inv,tr_apply,map_add,map_smul,g.property v y]

theorem tr_comm (x y : V) : Commute (tr B x) (tr B y) ↔ B.pair x y=0 := by
  change tr B x * tr B y=tr B y * tr B x ↔ _
  rw [←mul_inv_eq_iff_eq_mul,conj_tr,tr_inj B |>.eq_iff,tr_apply,add_eq_left,
    smul_eq_zero]
  exact or_iff_left_of_imp (fun h => by rw [h,map_zero,LinearMap.zero_apply])

#print axioms tr_inj
#print axioms tr_comm

end
end HS.AlmostSimple.BinarySp
