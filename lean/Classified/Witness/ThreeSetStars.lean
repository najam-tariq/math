module

public import Mathlib

@[expose] public section

namespace HS.AlmostSimple

open Finset

variable {α : Type*} [DecidableEq α]

private theorem missed_pair_intersection_lt {C D : Finset α} (h : ¬ C ⊆ D) :
    (D ∩ C).card < C.card := by
  apply lt_of_le_of_ne (card_le_card inter_subset_right)
  intro he
  apply h
  rw [← eq_of_subset_of_card_le inter_subset_right he.ge]
  exact inter_subset_left

/-- A triple meeting both A and B in two points either contains their
common pair or lies in their four-point union. -/
private theorem missed_pair_subset_union {A B D : Finset α}
    (hAB : (A ∩ B).card = 2) (hD : D.card = 3)
    (hDA : (D ∩ A).card = 2) (hDB : (D ∩ B).card = 2)
    (hnot : ¬ A ∩ B ⊆ D) : D ⊆ A ∪ B := by
  let P := D ∩ A
  let Q := D ∩ B
  have hlt := missed_pair_intersection_lt hnot
  have he : P ∩ Q = D ∩ (A ∩ B) := by
    ext x
    simp [P,Q,and_assoc, and_left_comm, and_comm]
  have hsum := card_union_add_card_inter P Q
  change (P ∪ Q).card + (P ∩ Q).card = (D ∩ A).card + (D ∩ B).card at hsum
  rw [he, hDA, hDB] at hsum
  have hsub : P ∪ Q ⊆ D := union_subset inter_subset_left inter_subset_left
  have heq : P ∪ Q = D := eq_of_subset_of_card_le hsub (by omega)
  rw [← heq]
  exact union_subset (inter_subset_right.trans subset_union_left) (inter_subset_right.trans subset_union_right)

/-- The clique step in reconstructing the shared pair of the images of
the alternating generators. Any five distinct triples that pairwise
meet in two points contain one common pair. -/
theorem common_pair_of_five_triples {I : Type*} [Fintype I]
    (F : I → Finset α) (hcount : 5 ≤ Fintype.card I)
    (hcard : ∀ i, (F i).card = 3)
    (hpair : Pairwise (fun i j => (F i ∩ F j).card = 2)) :
    ∃ C : Finset α, C.card = 2 ∧ ∀ i, C ⊆ F i := by
  classical
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  let C := F a ∩ F b
  let U := F a ∪ F b
  have hc : C.card = 2 := hpair hab
  have hu : U.card = 4 := by
    have he : U.card + C.card = (F a).card + (F b).card := card_union_add_card_inter _ _
    rw [hc,hcard a,hcard b] at he
    omega
  refine ⟨C,hc,?_⟩
  by_contra! hn
  obtain ⟨d,hd⟩ := hn
  have da : d ≠ a := fun e => hd (e.symm ▸ (inter_subset_left : C ⊆ F a))
  have db : d ≠ b := fun e => hd (e.symm ▸ (inter_subset_right : C ⊆ F b))
  have hdU : F d ⊆ U :=
    missed_pair_subset_union hc (hcard d) (hpair da) (hpair db) hd
  have hAll (i : I) : F i ⊆ U := by
    by_cases hi : C ⊆ F i
    · by_contra hiU
      obtain ⟨x,hx,hxU⟩ := Finset.not_subset.mp hiU
      have hCx : x ∉ C := fun h => hxU ((inter_subset_left.trans subset_union_left : C ⊆ U) h)
      have hxD : x ∉ F d := fun h => hxU (hdU h)
      have hid : i ≠ d := fun e => hxD (e ▸ hx)
      have hsub : insert x C ⊆ F i := insert_subset_iff.mpr ⟨hx,hi⟩
      have hEq : insert x C = F i := eq_of_subset_of_card_le hsub
        (by rw [card_insert_of_notMem hCx, hc, hcard i])
      have hep : (F i ∩ F d) = C ∩ F d := by
        rw [← hEq]
        ext y
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyD⟩
          · exact (hxD hyD).elim
          · exact ⟨hy,hyD⟩
        · rintro ⟨hy,hyD⟩
          exact ⟨Or.inr hy,hyD⟩
      have hSmall := missed_pair_intersection_lt hd
      rw [inter_comm] at hSmall
      have he := hpair hid
      change (F i ∩ F d).card = 2 at he
      rw [hep] at he
      omega
    · have hia : i ≠ a := fun e => hi (e.symm ▸ (inter_subset_left : C ⊆ F a))
      have hib : i ≠ b := fun e => hi (e.symm ▸ (inter_subset_right : C ⊆ F b))
      exact missed_pair_subset_union hc (hcard i) (hpair hia) (hpair hib) hi
  have hInj : Function.Injective F := by
    intro i j h
    by_contra hij
    have he := hpair hij
    change (F i ∩ F j).card = 2 at he
    rw [h, inter_self, hcard j] at he
    omega
  have hsub : univ.image F ⊆ U.powersetCard 3 := by
    intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact mem_powersetCard.mpr ⟨hAll i,hcard i⟩
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hInj, card_univ, card_powersetCard, hu,
    show Nat.choose 4 3 = 4 by decide] at hle
  omega

#print axioms common_pair_of_five_triples

end HS.AlmostSimple
