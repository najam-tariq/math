module

public import Witness.UnitDiagonal

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable [Finite K] [CharP K 2]

theorem six_layers (h : FieldSize K 2) {α : Type} [Finite α] [MulAction (SU K 6) α]
    (x : α) (hx : toggle (standardWindow K 4).null • x≠x) : 96≤Nat.card α := by
  let W := standardWindow K 4
  by_cases he : ∃ z : Vec K 4, z≠0 ∧ held W x z
  · obtain ⟨z,hz,hh⟩ := he
    obtain ⟨i,b,hb,h1,h2,h3⟩ := triple h hz
    obtain ⟨g,hg,hg'⟩ := realize_rot h i hb z
    obtain ⟨k,hk,hk'⟩ := realize_rot h i (b:=star b) (by simpa using hb) z
    exact layer_three W h hx (rotate_moved W hx hg) (rotate_moved W hx hk)
      hh (rotate_held W hh hg hg') (rotate_held W hh hk hk') h1 h2 h3
  have hu (z : {z // held W x z}) : z.val=0 := by
    by_contra hn
    exact he ⟨_,hn,z.property⟩
  letI : Subsingleton {z // held W x z} := ⟨fun a b => Subtype.ext ((hu a).trans (hu b).symm)⟩
  have hs : Nat.card {z // held W x z} ≤ 1 :=
    (Nat.card_le_card_of_injective (fun _ : {z // held W x z} => ())
      (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have hl := (layer_count W h hx).trans (Nat.mul_le_mul (Nat.card_le_card_of_injective
    (fun z : layer W x => z.val) Subtype.val_injective) hs)
  omega

theorem six_degree (h : FieldSize K 2) (α : Type) [Finite α]
    [MulAction (PSU K 6) α] [FaithfulSMul (PSU K 6) α] : 96≤Nat.card α := by
  obtain ⟨x,hx⟩ := moved (standardWindow K 4) h (by decide) α
  letI : MulAction (SU K 6) α := MulAction.compHom α (π K 6)
  exact six_layers h x hx

theorem binary_degree (h : FieldSize K 2) {n : ℕ} (hn : 3≤n) (α : Type) [Finite α]
    [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] : 2^(n-1) ≤ Nat.card α := by
  obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
  let W := standardWindow K d
  obtain ⟨x,hx⟩ := moved W h hn α
  letI : MulAction (SU K (d+2)) α := MulAction.compHom α (π K (d+2))
  exact (layer_min W h hx).trans (Nat.card_le_card_of_injective
    (fun z : layer W x => z.val) Subtype.val_injective)

#print axioms six_degree
#print axioms binary_degree

end
end HS.AlmostSimple.Hermitian
