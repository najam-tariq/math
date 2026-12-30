module

public import Witness.PolarBlocks
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {α : Type} [MulAction (sp B) α] {v : V} {c : K}

theorem tr_inv (a : K) : (tr B v a)⁻¹=tr B v (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [←tr_add,add_neg_cancel,tr_zero])

theorem free (p : ℕ) [Fact p.Prime] (ι : ZMod p →+* K) (x : Moving B v c α) :
    Function.Injective (fun i : ZMod p => tr B v (ι i*c) • x.val) := by
  let H : AddSubgroup (ZMod p) := {
    carrier := {i | tr B v (ι i*c) • x.val=x.val}
    zero_mem' := by change tr B v (ι 0*c) • x.val=x.val; simp [tr_zero]
    add_mem' := by
      intro a b ha hb
      change tr B v (ι a*c) • x.val=x.val at ha
      change tr B v (ι b*c) • x.val=x.val at hb
      change tr B v (ι (a+b)*c) • x.val=x.val
      rw [map_add,add_mul,tr_add,mul_smul,hb,ha]
    neg_mem' := by
      intro a ha
      change tr B v (ι a*c) • x.val=x.val at ha
      change tr B v (ι (-a)*c) • x.val=x.val
      rw [map_neg,neg_mul,←tr_inv,inv_smul_eq_iff,ha] }

  have ht : H=⊥ := by
    rcases AddSubgroup.Normal.eq_bot_or_eq_top H with h|h
    · exact h
    have h1 : (1:ZMod p)∈H := h.symm ▸ AddSubgroup.mem_top _
    change tr B v (ι 1*c) • x.val=x.val at h1
    rw [map_one,one_mul] at h1
    exact (x.property h1).elim
  intro a b he
  have hd : b-a∈H := by
    change tr B v (ι (b-a)*c) • x.val=x.val
    rw [map_sub,sub_eq_neg_add,add_mul,neg_mul,tr_add,←tr_inv,mul_smul,inv_smul_eq_iff]
    exact he.symm
  rw [ht,AddSubgroup.mem_bot,sub_eq_zero] at hd
  exact hd.symm

theorem blocks_bound [Finite α] (p : ℕ) [Fact p.Prime] [CharP K p] (v : V) (c : K) :
    Nat.card (Blocks B v c α)*p ≤ Nat.card α := by
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let ι := algebraMap (ZMod p) K
  let F : Blocks B v c α × ZMod p → Moving B v c α :=
    fun x => transport B (tr_fix B v (ι x.2*c)) x.1.out
  have hb (q : Blocks B v c α) (i : ZMod p) : block B v c (F (q,i))=q := by
    refine Eq.trans ?_ (Quotient.out_eq q)
    exact (block_eq B v c _ _).mpr ⟨ι i*c,rfl⟩
  have hi : Function.Injective F := by
    rintro ⟨q,i⟩ ⟨r,j⟩ he
    have h := (hb q i).symm.trans ((congrArg (block B v c) he).trans (hb r j))
    subst r
    exact Prod.ext rfl (free B p ι q.out (congrArg Subtype.val he))
  have hh := Nat.card_le_card_of_injective (fun x => (F x).val) (Subtype.val_injective.comp hi)
  rwa [Nat.card_prod,Nat.card_zmod] at hh

#print axioms blocks_bound

end
end HS.AlmostSimple.Polar
