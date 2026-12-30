module

public import Witness.PolarShear
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {α : Type} [MulAction (sp B) α] (v : V) (c : K)
abbrev Moving (α : Type) [MulAction (sp B) α] := {a : α // tr B v c • a≠a}

def paired (α : Type) [MulAction (sp B) α] : Setoid (Moving B v c α) where
  r a b := ∃ t, a.val=tr B v t • b.val
  iseqv := by
    refine ⟨fun a => ⟨0,by rw [tr_zero,one_smul]⟩,?_,?_⟩
    · rintro a b ⟨t,ht⟩
      exact ⟨-t,by rw [ht,←mul_smul,←tr_add,neg_add_cancel,tr_zero,one_smul]⟩
    · rintro a b d ⟨t,ht⟩ ⟨s,hs⟩
      exact ⟨t+s,by rw [ht,hs,tr_add,mul_smul]⟩

abbrev Blocks (α : Type) [MulAction (sp B) α] := Quotient (paired B v c α)

def block (a : Moving B v c α) : Blocks B v c α := Quotient.mk _ a

theorem block_eq (a b : Moving B v c α) :
    block B v c a=block B v c b ↔ ∃ t, a.val=tr B v t • b.val := Quotient.eq

variable {v c}

def transport {g : sp B} (h : g.val v=v) (a : Moving B v c α) : Moving B v c α :=
  ⟨g • a.val,fun he => a.property ((MulAction.injective g) (by
    dsimp only
    rw [←mul_smul,(vec_fix_comm B h c).eq,mul_smul]
    exact he))⟩

def perm (α : Type) [MulAction (sp B) α] (c : K) {g : sp B} (h : g.val v=v) :
    Equiv.Perm (Blocks B v c α) := by
  have hi : (g⁻¹).val v=v := (congrArg (g⁻¹).val h).symm.trans (act_inv B _ _)
  have aux {k : sp B} (hk : k.val v=v) : ∀ a b : Moving B v c α, (paired B v c α).r a b →
      (paired B v c α).r (transport B hk a) (transport B hk b) := by
    rintro a b ⟨t,ht⟩
    refine ⟨t,?_⟩
    change k • a.val=tr B v t • (k • b.val)
    rw [ht,←mul_smul,←mul_smul,(vec_fix_comm B hk t).eq]
  exact {
    toFun := Quotient.map (transport B h) (aux h)
    invFun := Quotient.map (transport B hi) (aux hi)
    left_inv := fun a => by
      induction a using Quotient.inductionOn with
      | _ x => exact congrArg (block B v c) (Subtype.ext (inv_smul_smul g x.val))
    right_inv := fun a => by
      induction a using Quotient.inductionOn with
      | _ x => exact congrArg (block B v c) (Subtype.ext (smul_inv_smul g x.val)) }

def rho (α : Type) [MulAction (sp B) α] (v u : V) (c : K) :
    Multiplicative (perp B v u) →* Equiv.Perm (Blocks B v c α) where
  toFun w := perm B α c (shear_fix B (perp_left B w.toAdd))
  map_one' := by
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      apply (block_eq B v c _ _).mpr
      exact ⟨0,by change shear B v 0 • x.val=_; rw [shear_trivial,tr_zero]⟩
  map_mul' x y := by
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with
    | _ z =>
      symm
      apply (block_eq B v c _ _).mpr
      refine ⟨B.pair x.toAdd.val y.toAdd.val,?_⟩
      change shear B v x.toAdd.val • (shear B v y.toAdd.val • z.val) =
        _ • (shear B v (x.toAdd.val+y.toAdd.val) • z.val)
      rw [←mul_smul,←mul_smul,shear_mul B (perp_left B x.toAdd) (perp_left B y.toAdd)]

#print axioms rho

end
end HS.AlmostSimple.Polar
