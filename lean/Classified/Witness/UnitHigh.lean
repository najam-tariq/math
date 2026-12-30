module

public import Witness.UnitCount

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n q : ℕ} [Finite K]

theorem rows_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (h : FieldSize K q) (e : N ≃* PSU K n) (hn : 6≤n)
    (hm : 100 ≤ lengthBits q n)
    (ht : Nat.card (G ⧸ N) ≤ (lengthBits q n)^2) : CosetIndexRepetition G := by
  haveI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  have hq := h.two
  have hp : q^exponent n≠0 := pow_ne_zero _ (by omega)
  apply FieldRankOne.solvable_degree_extension N (r:=q^exponent n) _ hm (Nat.log2_self_le hp) _ ht
  · intro H hH
    let L := H.map e.toMonoidHom
    have hl : L≠⊤ := fun he =>
      hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
    letI : FaithfulSMul (PSU K n) (PSU K n ⧸ L) :=
      ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
    exact (rows_degree h (by omega : 3≤n/2) (by omega : 2*(n/2)≤n) (PSU K n ⧸ L)).trans_eq (H.index_map_equiv e)
  · rw [Nat.card_congr e.toEquiv]
    exact prime_count h hn hm

theorem rows_simple [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 6≤n)
    (hm : 100 ≤ lengthBits q n) :
    CosetIndexRepetition (PSU K n) := by
  let N : Subgroup (PSU K n) := ⊤
  letI : IsSimpleGroup N := Subgroup.topEquiv.isSimpleGroup
  letI : Subsingleton (PSU K n ⧸ N) := by
    apply (Nat.card_eq_one_iff_unique.mp (show N.index=1 from Subgroup.index_eq_one.mpr rfl)).1
  letI : Group.IsSolvable (PSU K n ⧸ N) := Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
  apply rows_extension N h Subgroup.topEquiv hn hm
  rw [Nat.card_unique]
  exact Nat.one_le_pow _ _ (by omega)

theorem high_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (h : FieldSize K q) (e : N ≃* PSU K n) (hn : 102≤n)
    (ht : Nat.card (G ⧸ N) ≤ (lengthBits q n)^2) : CosetIndexRepetition G := by
  apply rows_extension N h e (by omega) _ ht
  have hp := h.two
  have he : 99≤exponent n := by unfold exponent; omega
  have he' := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he).trans
    (Nat.pow_le_pow_left hp _)
  exact Nat.succ_le_succ ((Nat.le_log2 (pow_ne_zero _ (by omega : q≠0))).mpr he')

#print axioms high_extension
#print axioms rows_extension
#print axioms rows_simple

end
end HS.AlmostSimple.Hermitian
