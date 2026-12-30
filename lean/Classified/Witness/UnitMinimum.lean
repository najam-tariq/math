module

public import Witness.UnitRow

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n q : ℕ} [Finite K]

theorem faithful_min (h : FieldSize K q) (hn : 6≤n)
    (α : Type) [Finite α] [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    minimum n q ≤ Nat.card α := by
  unfold minimum
  split
  · rename_i he
    subst q
    obtain ⟨p,hp,hc,hd⟩ := char_dvd h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    letI : CharP K 2 := hc
    split
    · rename_i he
      subst n
      exact six_degree h α
    exact binary_degree h (by omega : 3≤n) α
  exact rows_degree h (by omega : 3≤n/2) (by omega : 2*(n/2)≤n) α

theorem minimum_index {X : Type} [Group X] [Finite X] [IsSimpleGroup X]
    (h : FieldSize K q) (hn : 6≤n) (e : X ≃* PSU K n)
    (H : Subgroup X) (hH : H≠⊤) : minimum n q ≤ H.index := by
  letI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  let L := H.map e.toMonoidHom
  have hl : L≠⊤ := fun he =>
    hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
  letI : FaithfulSMul (PSU K n) (PSU K n ⧸ L) :=
    ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
  exact (faithful_min h hn (PSU K n ⧸ L)).trans_eq (H.index_map_equiv e)

#print axioms minimum_index

end
end HS.AlmostSimple.Hermitian
