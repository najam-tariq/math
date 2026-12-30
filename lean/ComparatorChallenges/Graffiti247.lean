/- Frozen reference for family 054. Keep separate from the candidate import graph. -/
import NT.GraphTheory.Graffiti247.HubCut
import NT.GraphTheory.Graffiti247.Example

open Finset

namespace W247

def label (v : V) : Fin 4 := (box v).getD 0

theorem labels_preserved_off_hub (v w : V) (hv : v ≠ hub) (hw : w ≠ hub)
    (ha : exampleGraph.Adj v w) : label v = label w := by
  exact congrArg (fun x : Option (Fin 4) => x.getD 0) (box_eq_of_adj hv hw ha)

theorem pathCover_lower (C : List (List V)) (hC : PathCover exampleGraph C) :
    3 ≤ C.length := by
  have hpal : palette hub label C.flatten = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact mem_palette.mpr ⟨vertex i 0, hC.2.2 _, by simp [vertex, hub], rfl⟩
  have hp := palette_le_cover labels_preserved_off_hub C (fun l hl => (hC.1 l hl).2) hC.2.1
  simp only [hpal, card_univ, Fintype.card_fin, if_pos (hC.2.2 hub)] at hp
  omega

theorem totalDomination_lower (S : Finset V) (hS : TotalDominates exampleGraph S) :
    5 ≤ S.card := by
  classical
  have hchoose : ∀ i : Fin 4, ∃ u ∈ S, box u = some i := by
    intro i
    obtain ⟨u, hu, ha⟩ := hS (vertex i 2)
    exact ⟨u, hu, neighbor_of_nonport_box i u ha⟩
  choose f hfS hfB using hchoose
  have hfinj : Function.Injective f := by
    intro i j h
    exact Option.some.inj ((hfB i).symm.trans ((congrArg box h).trans (hfB j)))
  let R : Finset V := univ.image f
  have hR : R ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hfS i
  have hcard : R.card = 4 := by
    simp [R, Finset.card_image_of_injective _ hfinj]
  have hextra : ∃ w ∈ S, w ∉ R := by
    by_cases hhub : hub ∈ S
    · refine ⟨hub, hhub, ?_⟩
      intro hh
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
      have := (congrArg box hi).symm.trans (hfB i)
      simp [box, hub] at this
    · obtain ⟨w, hw, hadj⟩ := hS (f 0)
      have hfhub : f 0 ≠ hub := by
        intro hh
        have hp : box (f 0) = some (0 : Fin 4) := hfB 0
        rw [hh] at hp
        simp [box, hub] at hp
      have hwhub : w ≠ hub := fun h => hhub (h ▸ hw)
      have hwb : box w = some (0 : Fin 4) := (box_eq_of_adj hfhub hwhub hadj).symm.trans (hfB 0)
      refine ⟨w, hw, ?_⟩
      intro h
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
      have hj : j = 0 := Option.some.inj ((hfB j).symm.trans ((congrArg box he).trans hwb))
      subst j
      exact exampleGraph.loopless.irrefl (f 0) (he.symm ▸ hadj)
  obtain ⟨w, hw, hwn⟩ := hextra
  have hi : insert w R ⊆ S := Finset.insert_subset hw hR
  have hic : (insert w R).card = 5 := by rw [Finset.card_insert_of_notMem hwn, hcard]
  exact hic ▸ Finset.card_le_card hi

theorem exact_pathCoverNumber : pathCoverNumber exampleGraph = 3 := by
  have hmem : 3 ∈ {n : ℕ | ∃ C, PathCover exampleGraph C ∧ C.length = n} :=
    ⟨chosenCover, chosenCover_covers, chosenCover_length⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨C, hC, hlen⟩ := Nat.sInf_mem ⟨3, hmem⟩
  have h := pathCover_lower C hC
  rw [hlen] at h
  exact h

theorem exact_totalDominationNumber : totalDominationNumber exampleGraph = 5 := by
  have hmem : 5 ∈ {n : ℕ | ∃ S, TotalDominates exampleGraph S ∧ S.card = n} :=
    ⟨chosenDom, chosenDom_dominates, chosenDom_card⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem ⟨5, hmem⟩
  have h := totalDomination_lower S hS
  rw [hcard] at h
  exact h

theorem conjecture247_false : ¬ Conjecture247 := by
  intro h
  have h' := h exampleGraph (by rw [example_order]; decide) example_connected ⟨8, example_regular⟩
  rw [exact_pathCoverNumber, exact_totalDominationNumber] at h'
  omega

#print axioms exact_totalDominationNumber
#print axioms exact_pathCoverNumber
#print axioms conjecture247_false

end W247
