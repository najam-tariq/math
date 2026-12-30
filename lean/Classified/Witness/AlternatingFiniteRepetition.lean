module

public import Witness.AlternatingEightExclusions
public import Witness.AlternatingFiniteOrderData
public import Witness.AlternatingMaximalIndex
public import Witness.AlternatingSocleReduction
public import Witness.AlternatingFiveExtension

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction

theorem finiteAlternatingOrderSet_covers {n : ℕ} (h₀ : 8 ≤ n) (h₁ : n ≤ 18)
    (H : Subgroup (alternatingGroup (Fin n))) (hH : H ≠ ⊤) :
    Nat.card H ∈ finiteAlternatingOrderSet n := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hA : Nat.card (alternatingGroup (Fin n)) = finiteAlternatingOrder n := by
    rw [nat_card_alternatingGroup,Nat.card_fin,finiteAlternatingOrder]
  apply mem_finiteAlternatingOrderSet n _ h₀ h₁ (hA ▸ H.card_subgroup_dvd_card)
  by_cases ht : IsPretransitive H (Fin n)
  · letI := ht
    by_cases hp : IsPreprimitive H (Fin n)
    · letI := hp
      have hprim := alternating_primitive_index_factorial H hH
      rw [Nat.card_fin] at hprim
      have hnd : n ∣ Nat.card H := by
        have h := (stabilizer H (⟨0,by omega⟩ : Fin n)).index_mul_card
        rw [index_stabilizer_of_transitive,Nat.card_fin] at h
        exact ⟨_,h.symm⟩
      have hbnd : ((n+1)/2).factorial * Nat.card H ≤ n.factorial := by
        calc
          _ ≤ (2*H.index)*Nat.card H := Nat.mul_le_mul_right _ hprim
          _ = n.factorial := by
            rw [mul_assoc,H.index_mul_card,two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
      have hex : n ≠ 8 ∨ (¬ 9 ∣ Nat.card H ∧ Nat.card H ≠ 1120) := by
        by_cases he : n = 8
        · subst n
          exact Or.inr ⟨a8_primitive_proper_not_nine_dvd H hH, a8_no_subgroup_order_1120 H⟩
        · exact Or.inl he
      simp [allowableAlternatingOrder,hnd,hbnd,hex]
    · obtain ⟨a,b,ha,hb,hab,hd⟩ := alternating_imprimitive_order_dvd H hp
      rw [Nat.card_fin] at hab
      have hn₂ : a*2 ≤ n := (Nat.mul_le_mul_left a hb).trans_eq hab
      have hdiv : a ∣ n := ⟨b,hab.symm⟩
      have hq : n/a = b := by rw [← hab,Nat.mul_div_cancel_left b (by omega)]
      have hmem : a.factorial^b*b.factorial/2 ∈ alternatingBlockKeys n := by
        apply List.mem_filterMap.mpr
        refine ⟨a-2,List.mem_range.mpr (by omega),?_⟩
        simp only [show a-2+2 = a by omega, if_pos hdiv,hq]
      have htest : (alternatingBlockKeys n).any
          (fun m => decide (Nat.card H ∣ m)) = true :=
        List.any_eq_true.mpr ⟨_,hmem,decide_eq_true hd⟩
      simp [allowableAlternatingOrder,htest]
  · obtain ⟨k,hk,hhalf,hi,_⟩ := alternating_intransitive_index_cover
      (by rw [Nat.card_fin]; omega) H ht
    rw [Nat.card_fin] at hhalf hi
    have hd : Nat.card H * n.choose k ∣ finiteAlternatingOrder n :=
      (Nat.mul_dvd_mul_left _ hi).trans (by rw [H.card_mul_index,hA])
    have hmem : n.choose k ∈ alternatingIntransitiveKeys n := by
      apply List.mem_map.mpr
      refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
      rw [show k-1+1=k by omega]
    have htest : (alternatingIntransitiveKeys n).any
        (fun i => decide (Nat.card H*i ∣ finiteAlternatingOrder n)) = true :=
      List.any_eq_true.mpr ⟨_,hmem,decide_eq_true hd⟩
    simp [allowableAlternatingOrder,htest]

/-- Intersecting a proper symmetric subgroup other than the unique
index-two subgroup with the alternating group gives an order on the
supplied list, doubled if the original subgroup contains odd permutations. -/
theorem symmetric_order_cover_except_index_two {X : Type} [Fintype X] [DecidableEq X]
    [Nontrivial X] (s : Finset ℕ)
    (hcover : ∀ H : Subgroup (alternatingGroup X), H ≠ ⊤ → Nat.card H ∈ s)
    (H : Subgroup (Perm X)) (hH : H ≠ ⊤) (htwo : H.index ≠ 2) :
    Nat.card H ∈ doubledOrderSet s := by
  let A := alternatingGroup X
  let D := H.subgroupOf A
  let E := A.subgroupOf H
  have hn : D ≠ ⊤ := by
    intro h
    have hh : A ≤ H := by
      intro a ha
      exact (show (⟨a,ha⟩ : A) ∈ D from h.symm ▸ Subgroup.mem_top _)
    have hdiv := Subgroup.index_dvd_of_le hh
    rw [show A.index = 2 from alternatingGroup.index_eq_two] at hdiv
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h₁ | h₂
    · exact hH (Subgroup.index_eq_one.mp h₁)
    · exact htwo h₂
  have ha := hcover D hn
  have he : Nat.card E = Nat.card D := by
    calc
      _ = Nat.card (E.map H.subtype) :=
        (Subgroup.card_map_of_injective H.subtype_injective).symm
      _ = Nat.card (D.map A.subtype) := by
        rw [show E = A.subgroupOf H from rfl, show D = H.subgroupOf A from rfl,
          Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, inf_comm]
      _ = _ := Subgroup.card_map_of_injective A.subtype_injective
  have hind := E.card_mul_index
  rw [he] at hind
  have hdiv : E.index ∣ 2 := by
    change A.relIndex H ∣ 2
    rw [← alternatingGroup.index_eq_two (α := X)]
    exact Subgroup.relIndex_dvd_index_of_normal A H
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h₁ | h₂
  · rw [h₁,mul_one] at hind
    exact Finset.mem_union_left _ (hind ▸ ha)
  · rw [h₂,mul_comm] at hind
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Nat.card D,ha,hind⟩)

theorem alternating_cosetIndexRepetition_eight_through_eighteen {n : ℕ}
    (h₀ : 8 ≤ n) (h₁ : n ≤ 18) : CosetIndexRepetition (alternatingGroup (Fin n)) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  intro m hm H g hp
  apply partition_repetition_of_order_envelope hm H g hp (finiteAlternatingOrderSet n)
    (fun i hi => finiteAlternatingOrderSet_covers h₀ h₁ (H i) hi)
  rw [nat_card_alternatingGroup,Nat.card_fin]
  exact (finiteAlternatingOrderSet_strict n h₀ h₁).1

theorem symmetric_cosetIndexRepetition_eight_through_eighteen {n : ℕ}
    (h₀ : 8 ≤ n) (h₁ : n ≤ 18) : CosetIndexRepetition (Perm (Fin n)) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  intro m hm H g hp
  by_cases h : ∃ i, (H i).index = 2
  · obtain ⟨i,hi⟩ := h
    have he := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi
    exact repetition_of_index_two_part_general hm H g hp i hi
      (he.symm ▸ alternating_cosetIndexRepetition_eight_through_eighteen h₀ h₁)
  · apply partition_repetition_of_order_envelope hm H g hp (doubledOrderSet (finiteAlternatingOrderSet n))
      (fun i hi => symmetric_order_cover_except_index_two _ (finiteAlternatingOrderSet_covers h₀ h₁)
        (H i) hi (fun ht => h ⟨i,ht⟩))
    rw [Nat.card_perm,Nat.card_fin]
    exact (finiteAlternatingOrderSet_strict n h₀ h₁).2

theorem alternating_socle_eight_through_eighteen {G : Type} [Group G] [Finite G] {n : ℕ}
    (h₀ : 8 ≤ n) (h₁ : n ≤ 18) (N : Subgroup G) [N.Normal] (e : N ≃* alternatingGroup (Fin n))
    (hC : ∀ g : G, (∀ x : N, Commute g (x:G)) → g = 1) : CosetIndexRepetition G :=
  alternating_socle_repetition_from_two_cases (α := Fin n) (by rw [Fintype.card_fin]; omega) N e hC
    (alternating_cosetIndexRepetition_eight_through_eighteen h₀ h₁)
    (symmetric_cosetIndexRepetition_eight_through_eighteen h₀ h₁)

theorem alternatingEighteen_kernelMass : kernelMass (alternatingGroup (Fin 18)) < (1:ℚ)/3 := by
  let s := finiteAlternatingOrderSet 18
  have hmass := kernelMass_le_order_sum s (finiteAlternatingOrderSet_covers (by decide) (by decide))
  have hsize : Nat.card (alternatingGroup (Fin 18)) = finiteAlternatingOrder 18 := by
    rw [nat_card_alternatingGroup,Nat.card_fin,finiteAlternatingOrder]
  rw [hsize,← Nat.cast_sum] at hmass
  have h := finiteAlternatingOrderList_sum_le 18 (by decide) (by decide)
  rw [if_pos rfl,one_mul] at h
  have hb : 3*s.sum id < finiteAlternatingOrder 18 :=
    (Nat.mul_le_mul_left _ (finiteAlternatingOrderSet_sum_le_list 18)).trans_lt h
  have hb' : 3*((s.sum id : ℕ) : ℚ) < (finiteAlternatingOrder 18 : ℚ) := by exact_mod_cast hb
  have hpos : 0 < (finiteAlternatingOrder 18 : ℚ) := by exact_mod_cast (show 0 < finiteAlternatingOrder 18 by decide)
  refine hmass.trans_lt ((div_lt_iff₀ hpos).mpr ?_)
  change ((s.sum id : ℕ) : ℚ) < ((1:ℚ)/3)*(finiteAlternatingOrder 18 : ℚ)
  linarith only [hb']

#print axioms finiteAlternatingOrderSet_covers
#print axioms alternating_cosetIndexRepetition_eight_through_eighteen
#print axioms symmetric_cosetIndexRepetition_eight_through_eighteen
#print axioms alternating_socle_eight_through_eighteen
#print axioms alternatingEighteen_kernelMass

end HS.AlmostSimple
