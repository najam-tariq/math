module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups

@[expose] public section

namespace HS.AlmostSimple

open Equiv MulAction
open scoped Pointwise

private theorem exists_small_orbit {G X : Type*} [Group G] [Finite X] [MulAction G X]
    (h : ¬ IsPretransitive G X) :
    ∃ x : X, 1 ≤ (orbit G x).ncard ∧ 2*(orbit G x).ncard ≤ Nat.card X := by
  classical
  have hmiss : ∃ a b : X, b ∉ orbit G a := by
    by_contra! hh
    exact h ⟨fun a b => mem_orbit_iff.mp (hh a b)⟩
  obtain ⟨a,b,hab⟩ := hmiss
  have hd : Disjoint (orbit G a) (orbit G b) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    have he : orbit G a = orbit G b :=
      (orbit_eq_iff.mpr ha).symm.trans (orbit_eq_iff.mpr hb)
    exact hab (he.symm ▸ mem_orbit_self b)
  have hsum := Set.ncard_le_card (orbit G a ∪ orbit G b)
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)] at hsum
  have hpos (x : X) : 1 ≤ (orbit G x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self x⟩
  by_cases ha : 2*(orbit G a).ncard ≤ Nat.card X
  · exact ⟨a,hpos a,ha⟩
  · exact ⟨b,hpos b,by omega⟩

/-- An intransitive subgroup lies in the stabilizer of a set of size
between one and half the degree. Its index is a multiple of the
corresponding binomial coefficient. -/
theorem alternating_intransitive_index_cover {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Nat.card X) (H : Subgroup (alternatingGroup X)) (h : ¬ IsPretransitive H X) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ Nat.card X ∧ Nat.choose (Nat.card X) k ∣ H.index ∧
      (IsCoatom H → H.index = Nat.choose (Nat.card X) k) := by
  classical
  let A := alternatingGroup X
  obtain ⟨x,hpos,hsmall⟩ := exists_small_orbit h
  let O := orbit H x
  let s := O.toFinset
  let k := s.card
  let t : Set.powersetCard X k := ⟨s,rfl⟩
  let S := stabilizer A t
  have hs : (s : Set X) = O := Set.coe_toFinset _
  have hstab : S = stabilizer A (s : Set X) :=
    Set.powersetCard.stabilizer_coe (G := A) t
  have hle : H ≤ S := by
    intro g hg
    show g ∈ S
    rw [hstab,hs,mem_stabilizer_iff]
    exact smul_orbit (⟨g,hg⟩ : H) x
  letI : IsPretransitive A (Set.powersetCard X k) :=
    Set.powersetCard.isPretransitive_alternatingGroup hX
  have hindex : S.index = Nat.choose (Nat.card X) k := by
    rw [show S = stabilizer A t from rfl, index_stabilizer_of_transitive, Set.powersetCard.card]
  have hk : k = O.ncard := (Set.ncard_eq_toFinset_card' O).symm
  refine ⟨k,by rw [hk]; exact hpos,by rw [hk]; exact hsmall,
    hindex ▸ Subgroup.index_dvd_of_le hle,?_⟩
  intro hmax
  have hcomp : Oᶜ.Nontrivial := by
    have hsum := Set.ncard_add_ncard_compl O
    change 2*O.ncard ≤ Nat.card X at hsmall
    exact Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  have hS : S ≠ ⊤ := by
    rw [hstab,hs]
    exact alternatingGroup.stabilizer_ne_top ⟨x,mem_orbit_self x⟩ hcomp
  rwa [(hmax.le_iff_eq hS).mp hle] at hindex

#print axioms alternating_intransitive_index_cover

end HS.AlmostSimple
