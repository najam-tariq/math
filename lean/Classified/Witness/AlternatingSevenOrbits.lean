module

public import Witness.AlternatingSevenAction

@[expose] public section

namespace HS.AlmostSimple

open Equiv MulAction
open scoped Pointwise

def a7IntransitiveOrders : Finset ℕ :=
  (360:ℕ).divisors ∪ (120:ℕ).divisors ∪ (72:ℕ).divisors

private theorem a7_intransitive_small_orbit (H : Subgroup A7)
    (h : ¬ IsPretransitive H (Fin 7)) : ∃ x : Fin 7, (orbit H x).ncard ≤ 3 := by
  classical
  have hmiss : ∃ a b : Fin 7, b ∉ orbit H a := by
    by_contra! hh
    exact h ⟨fun a b => mem_orbit_iff.mp (hh a b)⟩
  obtain ⟨a,b,hab⟩ := hmiss
  have hd : Disjoint (orbit H a) (orbit H b) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    have he : orbit H a = orbit H b :=
      ((orbit_eq_iff.mpr ha).symm.trans (orbit_eq_iff.mpr hb))
    exact hab (he.symm ▸ mem_orbit_self b)
  have hc := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have hu := Set.ncard_le_card (orbit H a ∪ orbit H b)
  rw [hc,Nat.card_fin] at hu
  by_cases ha : (orbit H a).ncard ≤ 3
  · exact ⟨a,ha⟩
  · exact ⟨b,by omega⟩

/-- A small orbit of an intransitive subgroup puts it in the actual
set stabilizer of a one-, two-, or three-subset of seven letters. -/
theorem a7_intransitive_order (H : Subgroup A7)
    (h : ¬ IsPretransitive H (Fin 7)) : Nat.card H ∈ a7IntransitiveOrders := by
  classical
  obtain ⟨x,hx⟩ := a7_intransitive_small_orbit H h
  let O := orbit H x
  let s := O.toFinset
  let k := s.card
  let t : Set.powersetCard (Fin 7) k := ⟨s,rfl⟩
  let S := stabilizer A7 t
  have hs : (s : Set (Fin 7)) = O := Set.coe_toFinset _
  have hstab : S = stabilizer A7 (s : Set (Fin 7)) :=
    Set.powersetCard.stabilizer_coe (G := A7) t
  have hle : H ≤ S := by
    intro g hg
    show g ∈ S
    rw [hstab,hs,mem_stabilizer_iff]
    exact smul_orbit (⟨g,hg⟩ : H) x
  letI : IsPretransitive A7 (Set.powersetCard (Fin 7) k) :=
    Set.powersetCard.isPretransitive_alternatingGroup (by rw [Nat.card_fin]; decide)
  have hi : S.index = Nat.choose 7 k := by
    rw [show S = stabilizer A7 t from rfl, index_stabilizer_of_transitive,
      Set.powersetCard.card, Nat.card_fin]
  have hkc : k = O.ncard := (Set.ncard_eq_toFinset_card' O).symm
  have hk₁ : 1 ≤ k := by
    rw [hkc]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self x⟩
  have hk₃ : k ≤ 3 := hkc.symm ▸ hx
  have hc := S.index_mul_card
  rw [hi,alternatingSeven_order] at hc
  have hdvd := Subgroup.card_dvd_of_le hle
  unfold a7IntransitiveOrders
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with hk | hk | hk <;> rw [hk] at hc
  · have hh : Nat.card S = 360 := by
      rw [show Nat.choose 7 1 = 7 by decide] at hc
      omega
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Nat.mem_divisors.mpr ⟨hh ▸ hdvd,by decide⟩))
  · have hh : Nat.card S = 120 := by
      rw [show Nat.choose 7 2 = 21 by decide] at hc
      omega
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_divisors.mpr ⟨hh ▸ hdvd,by decide⟩))
  · have hh : Nat.card S = 72 := by
      rw [show Nat.choose 7 3 = 35 by decide] at hc
      omega
    exact Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨hh ▸ hdvd,by decide⟩)

#print axioms a7_intransitive_order

end HS.AlmostSimple
