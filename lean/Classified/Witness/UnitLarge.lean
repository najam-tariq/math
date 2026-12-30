module

public import Witness.UnitBound

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n q : ℕ} [Finite K]

theorem large_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [IsSimpleGroup N] [Group.IsSolvable (G ⧸ N)]
    (h : FieldSize K q) (e : N ≃* PSU K n) (hn : 3≤n)
    (hm : 100 ≤ q.log2+1) (hd : 4*n*n ≤ q.log2+2)
    (ht : Nat.card (G ⧸ N) ≤ (q.log2+1)^2) : CosetIndexRepetition G := by
  haveI : IsSimpleGroup (PSU K n) := e.symm.isSimpleGroup
  have hq := h.two
  apply FieldRankOne.solvable_degree_extension N (r:=q) _ hm (Nat.log2_self_le (by omega)) _ ht
  · intro H hH
    let L := H.map e.toMonoidHom
    have hl : L≠⊤ := fun he =>
      hH (Subgroup.index_eq_one.mp ((H.index_map_equiv e).symm.trans (Subgroup.index_eq_one.mpr he)))
    letI : FaithfulSMul (PSU K n) (PSU K n ⧸ L) :=
      ⟨fun he => cosetAction_injective_of_simple L hl (Equiv.ext he)⟩
    exact (degree h hn (PSU K n ⧸ L)).trans_eq (H.index_map_equiv e)
  · rw [Nat.card_congr e.toEquiv]
    exact unit_count Nat.card_pos (ambient h n) Nat.lt_log2_self hd

theorem large_simple [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n)
    (hm : 100 ≤ q.log2+1) (hd : 4*n*n ≤ q.log2+2) :
    CosetIndexRepetition (PSU K n) := by
  let N : Subgroup (PSU K n) := ⊤
  letI : IsSimpleGroup N := Subgroup.topEquiv.isSimpleGroup
  letI : Subsingleton (PSU K n ⧸ N) := by
    apply (Nat.card_eq_one_iff_unique.mp (show N.index=1 from Subgroup.index_eq_one.mpr rfl)).1
  letI : Group.IsSolvable (PSU K n ⧸ N) := Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
  apply large_extension N h Subgroup.topEquiv hn hm hd
  rw [Nat.card_unique]
  exact Nat.one_le_pow _ _ (by omega)

#print axioms large_extension
#print axioms large_simple

end
end HS.AlmostSimple.Hermitian
