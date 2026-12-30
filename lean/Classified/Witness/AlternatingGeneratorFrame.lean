module

public import Witness.AlternatingAnchoredGenerators
public import Witness.AlternatingCycleRecognition
public import Witness.ThreeCyclePairs
public import Witness.ThreeSetStars

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev RemainingLetters (a b : α) := ↥(({a,b} : Finset α)ᶜ)

theorem remaining_letters_card {a b : α} (hab : a ≠ b) :
    Fintype.card (RemainingLetters a b) = Fintype.card α - 2 := by
  rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair hab]

theorem remaining_distinct {a b : α} (i : RemainingLetters a b) :
    a ≠ i.1 ∧ b ≠ i.1 := by
  have hi := Finset.mem_compl.mp i.2
  exact ⟨fun h => hi (by simp [← h]), fun h => hi (by simp [← h])⟩

def anchoredTriple {a b : α} (hab : a ≠ b) (i : RemainingLetters a b) :
    alternatingGroup α := altTriple hab (remaining_distinct i).1 (remaining_distinct i).2

omit [Fintype α] in
private theorem triple_pair_product {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    triple a b c * triple a b d = swap a c * swap b d := by
  ext x
  by_cases h₁ : x = a
  · subst x
    simp [mul_apply, triple_apply_left hab had, triple_apply_middle hac hbc,
      swap_apply_of_ne_of_ne hab had]
  by_cases h₂ : x = b
  · subst x
    simp [mul_apply, triple_apply_middle had hbd, triple_apply_other had.symm hbd.symm hcd.symm,
      swap_apply_of_ne_of_ne had.symm hcd.symm]
  by_cases h₃ : x = c
  · subst x
    simp [mul_apply, triple_apply_other hac.symm hbc.symm hcd, triple_apply_right,
      swap_apply_of_ne_of_ne hbc.symm hcd]
  by_cases h₄ : x = d
  · subst x
    simp [mul_apply, triple_apply_right, triple_apply_left hab hac,
      swap_apply_of_ne_of_ne hab.symm hbc]
  simp [mul_apply, triple_apply_other h₁ h₂ h₃, triple_apply_other h₁ h₂ h₄,
    swap_apply_of_ne_of_ne h₁ h₃, swap_apply_of_ne_of_ne h₂ h₄]

theorem anchored_pair_order_two {a b : α} (hab : a ≠ b)
    {i j : RemainingLetters a b} (hne : i ≠ j) :
    (anchoredTriple hab i * anchoredTriple hab j)^2 = 1 ∧
      anchoredTriple hab i * anchoredTriple hab j ≠ 1 := by
  have hi := remaining_distinct i
  have hj := remaining_distinct j
  have hij : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
  have he := triple_pair_product hab hi.1 hj.1 hi.2 hj.2 hij
  constructor
  · apply Subtype.ext
    change (triple a b i.1 * triple a b j.1)^2 = 1
    have hd : Disjoint (swap a i.1) (swap b j.1) :=
      disjoint_swap_swap (by simp [hi.1,hab,hj.1,hi.2.symm,hij,hj.2])
    rw [he, hd.commute.mul_pow]
    simp [pow_two]
  · intro hn
    have h := congrArg (fun t : alternatingGroup α => (t : Perm α) a) hn
    change (triple a b i.1 * triple a b j.1) a = a at h
    rw [he, mul_apply, swap_apply_of_ne_of_ne hab hj.1, swap_apply_left] at h
    exact hi.1 h.symm

private theorem arc_members {f g : Perm α} {a b : α}
    (hf : f a = b) (hg : g a = b) (hab : a ≠ b) :
    a ∈ f.support ∩ g.support ∧ b ∈ f.support ∩ g.support := by
  have hfb : f b ≠ b := fun h => hab (f.injective (hf.trans h.symm))
  have hgb : g b ≠ b := fun h => hab (g.injective (hg.trans h.symm))
  simp [Finset.mem_inter, mem_support, hf,hg,hab.symm,hfb,hgb]

/-- The images of the anchored generators share one actual ordered
pair, with the same orientation in each image. -/
theorem alternating_generator_frame (hn : 7 ≤ Fintype.card α)
    (e : MulAut (alternatingGroup α)) {a b : α} (hab : a ≠ b) :
    ∃ a' b' : α, a' ≠ b' ∧
      ∀ i : RemainingLetters a b, (e (anchoredTriple hab i) : Perm α) a' = b' := by
  let J := RemainingLetters a b
  let f (i : J) : Perm α := e (anchoredTriple hab i)
  have hJ : 5 ≤ Fintype.card J := by
    change 5 ≤ Fintype.card (RemainingLetters a b)
    rw [remaining_letters_card hab]
    omega
  haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcycle (i : J) : (f i).IsThreeCycle :=
    alternating_automorphism_preserves_three_cycles hn e _
      (triple_isThreeCycle hab (remaining_distinct i).1 (remaining_distinct i).2)
  have hshape {i j : J} (hne : i ≠ j) :
      ((f i).support ∩ (f j).support).card = 2 ∧
        ∃ x, f i x = f j x ∧ f i x ≠ x := by
    obtain ⟨hs, ht⟩ := anchored_pair_order_two hab hne
    have hsq : (f i * f j)^2 = 1 := by
      have hh := congrArg (fun u : alternatingGroup α => (e u : Perm α)) hs
      simpa only [map_pow, map_mul, map_one, f, Subgroup.coe_mul, Subgroup.coe_pow,
        Subgroup.coe_one] using hh
    have hne' : f i * f j ≠ 1 := by
      intro h
      apply ht
      apply e.injective
      apply Subtype.ext
      simpa only [map_mul, map_one, f, Subgroup.coe_mul, Subgroup.coe_one] using h
    exact three_cycle_pair_of_involution (by omega) _ _ (hcycle i) (hcycle j) hsq hne'
  obtain ⟨C,hC,hsub⟩ := common_pair_of_five_triples (fun i => (f i).support)
    hJ (fun i => (hcycle i).card_support) (fun _ _ hh => (hshape hh).1)
  have common {i j : J} (hne : i ≠ j) : (f i).support ∩ (f j).support = C :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_inter (hsub i) (hsub j))
      ((hshape hne).1.trans hC.symm).le).symm
  obtain ⟨i₀,j₀,hi₀⟩ := exists_pair_ne J
  obtain ⟨a',ha',ha'₀⟩ := (hshape hi₀).2
  let b' := f i₀ a'
  have hab' : a' ≠ b' := ha'₀.symm
  have hC' := arc_members (f := f i₀) (g := f j₀) rfl ha'.symm hab'
  rw [common hi₀] at hC'
  have he : ({a',b'} : Finset α) = C :=
    Finset.eq_of_subset_of_card_le (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      using hC') (by rw [Finset.card_pair hab', hC])
  refine ⟨a',b',hab',fun i => ?_⟩
  by_cases hEq : i = i₀
  · subst i
    rfl
  obtain ⟨x,hx,hx'⟩ := (hshape hEq).2
  let y := f i x
  have hxy : x ≠ y := hx'.symm
  have hm := arc_members (f := f i) (g := f i₀) rfl hx.symm hxy
  rw [common hEq, ← he] at hm
  rcases Finset.mem_insert.mp hm.1 with hxA | hxB
  · subst x
    exact hx
  · have hxB' := Finset.mem_singleton.mp hxB
    have hyA : y = a' := (Finset.mem_insert.mp hm.2).resolve_right
      (fun hy => hxy (hxB'.trans (Finset.mem_singleton.mp hy).symm))
    have hback : f i₀ b' = a' := by rw [← hxB', ← hx]; exact hyA
    have hnodup := (hcycle i₀).nodup_iff_mem_support.mpr
      (mem_support.mpr ha'₀)
    change [a',b',f i₀ b'].Nodup at hnodup
    simp [hback] at hnodup

#print axioms alternating_generator_frame

end HS.AlmostSimple
