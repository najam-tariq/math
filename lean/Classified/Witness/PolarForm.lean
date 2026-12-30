module

public import Witness.SymplecticIncidence
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section


structure Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  pair : V →ₗ[K] V →ₗ[K] K
  alt : ∀ x, pair x x=0
  nondeg : ∀ x, (∀ y, pair x y=0) → x=0

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

theorem skew (x y : V) : B.pair x y = - B.pair y x := by
  have h := B.alt (x+y)
  simp only [map_add,LinearMap.add_apply,B.alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem partner {x : V} (hx : x≠0) : ∃ y, B.pair x y=1 := by
  obtain ⟨y,hy⟩ : ∃ y, B.pair x y≠0 := by
    by_contra! h
    exact hx (B.nondeg x h)
  exact ⟨(B.pair x y)⁻¹ • y,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hy]⟩

def sp : Subgroup (V ≃ₗ[K] V) where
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


instance finite_sp [Finite V] : Finite (sp B) :=
  Finite.of_injective (fun g : sp B => (g.val : V → V)) (fun _ _ h => sp_ext B (congrFun h))

def tr (v : V) (c : K) : sp B := by
  have ho : (c • B.pair v) v=0 := by simp [B.alt]
  refine ⟨LinearEquiv.transvection ho,?_⟩
  intro x y
  simp only [LinearEquiv.transvection.apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,B.alt,skew B x v]
  ring

theorem tr_apply (v : V) (c : K) (x : V) : (tr B v c).val x=x+(c * B.pair v x) • v := rfl

theorem tr_zero (v : V) : tr B v 0=1 := sp_ext B (fun x => by simp [tr_apply])

theorem tr_add (v : V) (a b : K) : tr B v (a+b)=tr B v a*tr B v b := by
  apply sp_ext B
  intro x
  simp [tr_apply,B.alt,add_mul,add_smul]
  abel

theorem conj_tr (g : sp B) (v : V) (a : K) : g*tr B v a*g⁻¹=tr B (g.val v) a := by
  apply sp_ext B
  intro x
  obtain ⟨y,rfl⟩ := g.val.surjective x
  simp only [act_mul,act_inv,tr_apply,map_add,map_smul,g.property v y]

theorem tr_eq (x y : V) (h : B.pair y x ≠ 0) :
    (tr B (y-x) (B.pair y x)⁻¹).val x=y := by
  rw [tr_apply,map_sub,LinearMap.sub_apply,B.alt,sub_zero,inv_mul_cancel₀ h,one_smul,add_sub_cancel]

#print axioms tr_add
#print axioms conj_tr

end
end HS.AlmostSimple.Polar
