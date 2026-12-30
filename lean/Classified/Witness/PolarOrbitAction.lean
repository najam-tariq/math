module

public import Witness.PolarOrbitSize

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {α : Type} [MulAction (sp B) α] {v u : V}

theorem rho_conj (h : B.pair v u=1) (α : Type) [MulAction (sp B) α] (c : K)
    (x y : Multiplicative (perp B v u)) (hx : x≠1) (hy : y≠1) :
    ∃ g : Equiv.Perm (Blocks B v c α),
      g*rho B α v u c x*g⁻¹=rho B α v u c y := by
  obtain ⟨g,hg,hg'⟩ := act_perp B h x.toAdd y.toAdd
    (fun he => hx (Multiplicative.toAdd.injective he)) (fun he => hy (Multiplicative.toAdd.injective he))
  refine ⟨perm B α c hg,mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Equiv.ext
  intro z
  induction z using Quotient.inductionOn with
  | _ a =>
    apply (block_eq B v c _ _).mpr
    refine ⟨0,?_⟩
    change g • (shear B v x.toAdd.val • a.val) =
      tr B v 0 • (shear B v y.toAdd.val • (g • a.val))
    have ht := shear_conj B g v x.toAdd.val
    rw [hg,hg',mul_inv_eq_iff_eq_mul] at ht
    rw [tr_zero,one_smul,←mul_smul,←mul_smul,ht]

theorem rho_injective (h : B.pair v u=1) (c : K)
    (hm : ∃ x, rho B α v u c x≠1) : Function.Injective (rho B α v u c) := by
  obtain ⟨x,hx⟩ := hm
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  by_contra hne
  obtain ⟨g,hg⟩ := rho_conj B h α c y x hne (fun he => hx (he ▸ map_one _))
  rw [hy,mul_one,mul_inv_cancel] at hg
  exact hx hg.symm

theorem stays {c : K} (ht : ∀ x, rho B α v u c x=1)
    (a : Moving B v c α) (w : perp B v u) :
    ∃ t, shear B v w.val • a.val=tr B v t • a.val := by
  let m := transport B (shear_fix B (perp_left B w)) a
  have he : block B v c m=block B v c a :=
    congrArg (fun g : Equiv.Perm (Blocks B v c α) => g (block B v c a)) (ht (Multiplicative.ofAdd w))
  exact (block_eq B v c m a).mp he

theorem orbit_degree [Finite V] [Finite α] (h : B.pair v u=1)
    (p : ℕ) [Fact p.Prime] [CharP K p] (c : K)
    (hm : ∃ x, rho B α v u c x≠1) :
    Nat.card (perp B v u)*p ≤ Nat.card α := by
  obtain ⟨x,hx⟩ := hm
  letI : Nontrivial (Multiplicative (perp B v u)) :=
    ⟨x,1,fun he => hx (he ▸ map_one _)⟩
  have ht := degree_ge_of_conjugate_subgroup (α:=Blocks B v c α) (rho B α v u c)
    (rho_injective B h c ⟨x,hx⟩) (rho_conj B h α c)
  rw [Nat.card_congr (Multiplicative.toAdd :
    Multiplicative (perp B v u) ≃ perp B v u)] at ht
  exact (Nat.mul_le_mul_right p ht).trans (blocks_bound B p v c)

#print axioms orbit_degree

end
end HS.AlmostSimple.Polar
