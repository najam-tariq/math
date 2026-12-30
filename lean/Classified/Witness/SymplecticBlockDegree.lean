module

public import Witness.SymplecticBlocks

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable {α : Type} [MulAction (sp B) α] {v u : V}

theorem block_conj (hvu : B.pair v u=1) (α : Type) [MulAction (sp B) α]
    (x y : Multiplicative (perp B v u)) (hx : x≠1) (hy : y≠1) :
    ∃ g : Equiv.Perm (Blocks B v α),
      g*blockShear B α v u x*g⁻¹=blockShear B α v u y := by
  have nz (x : Multiplicative (perp B v u)) (h : x≠1) : x.toAdd.val≠0 :=
    fun he => h (Multiplicative.toAdd.injective (Subtype.ext he))
  have ne (z : perp B v u) : z.val≠v := by
    intro he
    have hh := perp_right B z
    rw [he,sym B u v,hvu] at hh
    exact one_ne_zero hh
  obtain ⟨g,hg,hg'⟩ := move_fix B (nz x hx) (nz y hy) (ne x.toAdd) (ne y.toAdd)
    (perp_left B x.toAdd) (perp_left B y.toAdd)
  have hc : Commute (tr B v) g := by
    have h := conj_tr B g v
    rw [hg,mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  refine ⟨onBlocks B α v g hc,mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Equiv.ext
  intro z
  induction z using Quotient.inductionOn with
  | _ a =>
    change block B v (g • (shear B v x.toAdd.val • a)) =
      block B v (shear B v y.toAdd.val • (g • a))
    have ht := shear_conj B g v x.toAdd.val
    rw [hg,hg',mul_inv_eq_iff_eq_mul] at ht
    rw [←mul_smul,←mul_smul,ht]

variable [Finite V] [Finite α]

theorem block_small (hvu : B.pair v u=1) (ha : 4*Nat.card α < Nat.card V)
    (x : Multiplicative (perp B v u)) : blockShear B α v u x=1 := by
  by_contra h
  letI : Nontrivial (Multiplicative (perp B v u)) :=
    ⟨x,1,fun he => h (he ▸ map_one _)⟩
  have hi : Function.Injective (blockShear B α v u) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    by_contra hne
    obtain ⟨g,hg⟩ := block_conj B hvu α y x hne (fun he => h (he ▸ map_one _))
    rw [hy,mul_one,mul_inv_cancel] at hg
    exact h hg.symm
  have ht := degree_ge_of_conjugate_subgroup (α:=Blocks B v α) (blockShear B α v u)
    hi (block_conj B hvu α)
  rw [Nat.card_congr (Multiplicative.toAdd :
    Multiplicative (perp B v u) ≃ perp B v u)] at ht
  have hle := ht.trans (Nat.card_le_card_of_surjective (block B v : α → Blocks B v α)
    Quotient.mk_surjective)
  have := perp_size B v u
  omega

theorem stays (ha : 4*Nat.card α < Nat.card V) {w : V} (hv : v≠0)
    (hw : B.pair v w=0) (a : α) :
    shear B v w • a=a ∨ shear B v w • a=tr B v • a := by
  by_cases h : v=w
  · subst w
    exact Or.inl (by rw [shear_self,one_smul])
  obtain ⟨u,hvu,hwu⟩ := split_one B hv h
  let x : perp B v u := ⟨w,show (B.pair v w,B.pair u w)=(0,0) by rw [hw,sym B u w,hwu]⟩
  have hh := block_small B hvu ha (Multiplicative.ofAdd x)
  exact (block_eq B v _ _).mp (congrArg (fun g : Equiv.Perm (Blocks B v α) => g (block B v a)) hh)

#print axioms stays

end
end HS.AlmostSimple.BinarySp
