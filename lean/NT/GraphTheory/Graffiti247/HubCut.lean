import NT.GraphTheory.Graffiti247.Statement

open Finset

namespace W247

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

def palette (hub : V) (label : V → A) (l : List V) : Finset A :=
  ((l.filter (· ≠ hub)).map label).toFinset

@[simp] theorem mem_palette {hub : V} {label : V → A} {l : List V} {a : A} :
    a ∈ palette hub label l ↔ ∃ v ∈ l, v ≠ hub ∧ label v = a := by
  simp only [palette, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  grind

theorem palette_append (hub : V) (label : V → A) (l r : List V) :
    palette hub label (l ++ r) = palette hub label l ∪ palette hub label r := by
  ext a
  simp only [Finset.mem_union, mem_palette, List.mem_append]
  grind

theorem palette_le_one {G : SimpleGraph V} {hub : V} {label : V → A}
    (hlabel : ∀ v w, v ≠ hub → w ≠ hub → G.Adj v w → label v = label w)
    {l : List V} (hchain : l.IsChain G.Adj) (havoid : hub ∉ l) :
    (palette hub label l).card ≤ 1 := by
  cases l with
  | nil => simp [palette]
  | cons v l =>
    have heq : (v :: l).IsChain (fun x y => label x = label y) :=
      hchain.imp_of_mem_imp (fun x y hx hy hxy =>
        hlabel x y (fun he => havoid (he ▸ hx)) (fun he => havoid (he ▸ hy)) hxy)
    have hn (w : V) (hw : w ∈ v :: l) : label v = label w := by
      rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      · letI : Trans (fun x y : V => label x = label y) (fun x y : V => label x = label y)
            (fun x y : V => label x = label y) := ⟨fun h h' => h.trans h'⟩
        have hpair := (List.isChain_iff_pairwise.mp heq)
        exact (List.pairwise_cons.mp hpair).1 w hw
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨u, hu, _, rfl⟩ := mem_palette.mp ha
    obtain ⟨w, hw, _, rfl⟩ := mem_palette.mp hb
    exact (hn u hu).symm.trans (hn w hw)

theorem palette_le_path {G : SimpleGraph V} {hub : V} {label : V → A}
    (hlabel : ∀ v w, v ≠ hub → w ≠ hub → G.Adj v w → label v = label w)
    {l : List V} (hchain : l.IsChain G.Adj) (hn : l.Nodup) :
    (palette hub label l).card ≤ 1 + if hub ∈ l then 1 else 0 := by
  by_cases hv : hub ∈ l
  · obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hv
    have hs : hub ∉ s := by
      have hd := (List.nodup_append.mp hn).2.2
      exact fun h => hd hub h hub (by simp) rfl
    have ht : hub ∉ t := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    have hcs := palette_le_one hlabel hchain.left_of_append hs
    have hct : (palette hub label t).card ≤ 1 :=
      palette_le_one hlabel (hchain.right_of_append.tail : t.IsChain G.Adj) ht
    have hp : palette hub label (hub :: t) = palette hub label t := by simp [palette]
    rw [palette_append, hp, if_pos hv]
    exact (Finset.card_union_le _ _).trans (by omega)
  · simpa [hv] using palette_le_one hlabel hchain hv

/-- Deleting a hub can increase a path cover's number of monochromatic
segments by at most one, since the hub belongs to at most one path. -/
theorem palette_le_cover {G : SimpleGraph V} {hub : V} {label : V → A}
    (hlabel : ∀ v w, v ≠ hub → w ≠ hub → G.Adj v w → label v = label w)
    (C : List (List V)) (hc : ∀ l ∈ C, l.IsChain G.Adj) (hn : C.flatten.Nodup) :
    (palette hub label C.flatten).card ≤ C.length + if hub ∈ C.flatten then 1 else 0 := by
  induction C with
  | nil => simp [palette]
  | cons l C ih =>
    rw [List.flatten_cons] at hn ⊢
    rw [palette_append]
    obtain ⟨hl, hr, hd⟩ := List.nodup_append.mp hn
    have hleft := palette_le_path hlabel (hc l (by simp)) hl
    have hright := ih (fun p hp => hc p (by simp [hp])) hr
    have hu := Finset.card_union_le (palette hub label l) (palette hub label C.flatten)
    by_cases h₁ : hub ∈ l <;> by_cases h₂ : hub ∈ C.flatten
    · exact False.elim (hd hub h₁ hub h₂ rfl)
    all_goals simp [h₁, h₂, List.mem_append] at hleft hright ⊢
    all_goals omega

#print axioms palette_le_cover

end W247
