module

public import Witness.SymplecticShears
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

variable {α : Type} [MulAction (sp B) α] (v : V)

theorem tr_twice (a : α) : tr B v • (tr B v • a)=a := by
  rw [←mul_smul,tr_sq,one_smul]

def paired (α : Type) [MulAction (sp B) α] : Setoid α where
  r a b := a=b ∨ a=tr B v • b
  iseqv := by
    refine ⟨fun a => Or.inl rfl,?_,?_⟩
    · rintro a b (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (tr_twice B v _).symm
    · rintro a b c (rfl|rfl) (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (tr_twice B v _)

abbrev Blocks (α : Type) [MulAction (sp B) α] := Quotient (paired B v α)

def block (a : α) : Blocks B v α := Quotient.mk _ a

theorem block_eq (a b : α) : block B v a=block B v b ↔ a=b ∨ a=tr B v • b := Quotient.eq

variable (α) in
def onBlocks (g : sp B) (h : Commute (tr B v) g) : Equiv.Perm (Blocks B v α) := by
  have aux (t : sp B) (ht : Commute (tr B v) t) :
      ∀ a b : α, (paired B v α).r a b → (paired B v α).r (t • a) (t • b) := by
    rintro a b (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by rw [←mul_smul,←mul_smul,ht.eq])
  exact {
    toFun := Quotient.map (g • ·) (aux g h)
    invFun := Quotient.map (g⁻¹ • ·) (aux g⁻¹ h.inv_right)
    left_inv := fun a => by
      induction a using Quotient.inductionOn with
      | _ x => exact congrArg (block B v) (inv_smul_smul g x)
    right_inv := fun a => by
      induction a using Quotient.inductionOn with
      | _ x => exact congrArg (block B v) (smul_inv_smul g x) }

theorem onBlocks_apply (g : sp B) (h : Commute (tr B v) g) (a : α) :
    onBlocks B α v g h (block B v a)=block B v (g • a) := rfl

variable (α) in
def blockShear (u : V) : Multiplicative (perp B v u) →* Equiv.Perm (Blocks B v α) where
  toFun w := onBlocks B α v (shear B v w.toAdd.val) (shear_comm B (perp_left B w.toAdd))
  map_one' := by
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      change block B v (shear B v 0 • x)=block B v x
      rw [shear_trivial,one_smul]
  map_mul' x y := by
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with
    | _ z =>
      change block B v (shear B v (x.toAdd.val+y.toAdd.val) • z) =
        block B v (shear B v x.toAdd.val • (shear B v y.toAdd.val • z))
      rw [←mul_smul,shear_mul B (perp_left B x.toAdd) (perp_left B y.toAdd)]
      split
      · rw [one_mul]
      · rw [mul_smul,block_eq]
        exact Or.inr (tr_twice B v _).symm

#print axioms blockShear

end
end HS.AlmostSimple.BinarySp
