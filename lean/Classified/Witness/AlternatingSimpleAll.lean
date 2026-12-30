-- The same standalone alternating simplicity proof as in the full Herzog–Schönheim dossier.
module

public import Mathlib

@[expose] public section

namespace HS.AlternatingFactors

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exists_outside_two (h : 3 ≤ Fintype.card α) (a b : α) :
    ∃ c : α, c ≠ a ∧ c ≠ b := by
  have h₂ := Finset.card_insert_le (a := a) ({b} : Finset α)
  rw [Finset.card_singleton] at h₂
  have hc : ({a,b} : Finset α).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨c, by simpa using hc⟩

theorem exists_three_cycle (h : 3 ≤ Fintype.card α) :
    ∃ f : alternatingGroup α, IsThreeCycle (f : Perm α) := by
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  obtain ⟨c,hca,hcb⟩ := exists_outside_two h a b
  have ht := isThreeCycle_swap_mul_swap_same hab hca.symm hcb.symm
  exact ⟨⟨_, ht.mem_alternatingGroup⟩, ht⟩

theorem alternating_pretransitive (h : 3 ≤ Fintype.card α) :
    MulAction.IsPretransitive (alternatingGroup α) α where
  exists_smul_eq a b := by
    by_cases hab : a = b
    · exact ⟨1, by simpa using hab⟩
    obtain ⟨c,hca,hcb⟩ := exists_outside_two h a b
    have ht := isThreeCycle_swap_mul_swap_same hca.symm hab hcb
    refine ⟨⟨_, ht.mem_alternatingGroup⟩, ?_⟩
    change (swap a c * swap a b) a = b
    simp [mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hcb.symm]

/-- For a nonidentity even permutation one can find a triple which
overlaps its image but whose image is not itself. -/
private theorem overlapping_triple (h₅ : 5 ≤ Fintype.card α)
    (f : alternatingGroup α) (hne : f ≠ 1) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (f : Perm α) a = b ∧
      ∃ z ∈ ({a,b,c} : Finset α), (f : Perm α) z ∉ ({a,b,c} : Finset α) := by
  let σ : Perm α := f
  have hs : σ ≠ 1 := fun h => hne (Subtype.ext h)
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hs (support_eq_empty_iff.mp h))
  let b := σ a
  have hab : a ≠ b := (mem_support.mp ha).symm
  have hbc : σ b ≠ b := fun h => hab (σ.injective h.symm)
  by_cases hba : σ b = a
  · have hsub : ¬ σ.support ⊆ ({a,b} : Finset α) := by
      intro he
      have heq : σ = swap a b := by
        ext z
        by_cases hz : z = a
        · subst z; exact (Equiv.swap_apply_left a b).symm
        by_cases hz' : z = b
        · subst z; rw [Equiv.swap_apply_right]; exact hba
        have hz₀ : z ∉ σ.support := fun h => by
          have h' := he h
          simp [hz, hz'] at h'
        rw [Equiv.swap_apply_of_ne_of_ne hz hz', notMem_support.mp hz₀]
      have hsign := mem_alternatingGroup.mp f.2
      change sign σ = 1 at hsign
      rw [heq, sign_swap hab] at hsign
      norm_num at hsign
    obtain ⟨c, hc, hnot⟩ := Finset.not_subset.mp hsub
    have hca : c ≠ a := fun h => hnot (by simp [h])
    have hcb : c ≠ b := fun h => hnot (by simp [h])
    have h₁ : σ c ≠ a := fun h => hcb (σ.injective (h.trans hba.symm))
    have h₂ : σ c ≠ b := fun h => hca (σ.injective h)
    have h₃ := mem_support.mp hc
    refine ⟨a,b,c,hab,hca.symm,hcb.symm,rfl,c,by simp,?_⟩
    change σ c ∉ ({a,b,c} : Finset α)
    simp [h₁,h₂,h₃]
  · have hcard : ({a,b,σ b} : Finset α).card < (Finset.univ : Finset α).card := by
      have h₁ := Finset.card_insert_le (a := a) ({b, σ b} : Finset α)
      have h₂ := Finset.card_insert_le (a := b) ({σ b} : Finset α)
      rw [Finset.card_univ, Finset.card_singleton] at *
      omega
    obtain ⟨c, _, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hca : c ≠ a := fun h => hn (by simp [h])
    have hcb : c ≠ b := fun h => hn (by simp [h])
    have hcb' : σ b ≠ c := fun h => hn (by simp [← h])
    refine ⟨a,b,c,hab,hca.symm,hcb.symm,rfl,b,by simp,?_⟩
    change σ b ∉ ({a,b,c} : Finset α)
    simp [hba,hbc,hcb']

/-- A nontrivial normal subgroup contains a nonidentity even
permutation supported on at most five letters, by a commutator with
the three-cycle on the overlapping triple. -/
theorem small_support_in_normal (h₅ : 5 ≤ Fintype.card α)
    (N : Subgroup (alternatingGroup α)) (Hn : N.Normal) (hn : N ≠ ⊥) :
    ∃ f : alternatingGroup α, f ∈ N ∧ f ≠ 1 ∧ (f : Perm α).support.card ≤ 5 := by
  obtain ⟨f, hf, hne⟩ := SetLike.not_le_iff_exists.mp (fun h => hn (le_bot_iff.mp h))
  have hf₁ : f ≠ 1 := by simpa using hne
  obtain ⟨a,b,c,hab,hac,hbc,he, z, hz, hnot⟩ := overlapping_triple h₅ f hf₁
  let g : alternatingGroup α := ⟨_, (isThreeCycle_swap_mul_swap_same hab hac hbc).mem_alternatingGroup⟩
  let d := f*g*f⁻¹*g⁻¹
  have hds : (d : Perm α).support ⊆
      (g : Perm α).support.map (f : Perm α).toEmbedding ∪ (g : Perm α).support := by
    change ((f.1 * g.1 * f.1⁻¹) * g.1⁻¹).support ⊆ _
    simpa only [support_inv, support_conj, Finset.sup_eq_union] using
      support_mul_le (f.1 * g.1 * f.1⁻¹) g.1⁻¹
  have hg : (g : Perm α).support = {a,b,c} := by
    change (swap a b * swap a c).support = {a,b,c}
    rw [swap_comm a b, support_swap_mul_swap (x := b) (y := a) (z := c) (by simp [hab.symm,hac,hbc])]
    exact Finset.insert_comm b a {c}
  have hgc : (g : Perm α).support.card = 3 :=
    (isThreeCycle_swap_mul_swap_same hab hac hbc).card_support
  have hUnion : ((g : Perm α).support.map (f : Perm α).toEmbedding ∪ (g : Perm α).support).card ≤ 5 := by
    have hb : b ∈ (g : Perm α).support.map (f : Perm α).toEmbedding :=
      Finset.mem_map.mpr ⟨a, by rw [hg]; simp, he⟩
    have hp : 0 < ((g : Perm α).support.map (f : Perm α).toEmbedding ∩ (g : Perm α).support).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb, by rw [hg]; simp⟩⟩
    have h := Finset.card_union_add_card_inter
      (s := (g : Perm α).support.map (f : Perm α).toEmbedding) (t := (g : Perm α).support)
    rw [Finset.card_map, hgc] at h
    omega
  refine ⟨d, ?_, ?_, (Finset.card_le_card hds).trans hUnion⟩
  · have hi := Hn.conj_mem f⁻¹ (N.inv_mem hf) g
    simpa only [d, mul_assoc] using N.mul_mem hf hi
  · intro hd
    have hfg : f*g*f⁻¹ = g := mul_inv_eq_one.mp hd
    have h := congrArg (fun y : alternatingGroup α => (y : Perm α).support) hfg
    change (f.1*g.1*f.1⁻¹).support = g.1.support at h
    rw [support_conj, hg] at h
    exact hnot (h ▸ Finset.mem_map.mpr ⟨z,hz,rfl⟩)

private def includeFive (s : Finset α) : alternatingGroup s →* alternatingGroup α :=
  ((Equiv.Perm.ofSubtype : Perm s →* Perm α).comp (alternatingGroup s).subtype).codRestrict _
    (fun f => by
      change ofSubtype (f : Perm s) ∈ alternatingGroup α
      rw [mem_alternatingGroup, sign_ofSubtype]
      exact mem_alternatingGroup.mp f.2)

/-- Simplicity in all degrees at least five, reducing only the local
small-support calculation to Mathlib's checked A₅ theorem. -/
theorem alternating_simple (h₅ : 5 ≤ Fintype.card α) : IsSimpleGroup (alternatingGroup α) := by
  obtain ⟨g, hg⟩ := exists_three_cycle (α := α) (by omega)
  have hg₁ : g ≠ 1 := by
    intro h
    have hc := hg.card_support
    rw [h] at hc
    simp at hc
  haveI : Nontrivial (alternatingGroup α) := ⟨⟨g,1,hg₁⟩⟩
  refine ⟨fun N Hn => ?_⟩
  by_cases hn : N = ⊥
  · exact Or.inl hn
  right
  obtain ⟨f, hf, hf₁, hfcard⟩ := small_support_in_normal h₅ N Hn hn
  obtain ⟨s, hsub, _, hs⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) hfcard (by simpa using h₅)
  let E : s ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])
  letI : IsSimpleGroup (alternatingGroup s) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_coe,hs])
  letI : N.Normal := Hn
  let ι := includeFive s
  have hnt : N.comap ι ≠ ⊥ := by
    have hmem : (f : Perm α) ∈ (ofSubtype : Perm s →* Perm α).range :=
      mem_range_ofSubtype_iff.mpr hsub
    obtain ⟨v,hv⟩ := hmem
    have hsign : v ∈ alternatingGroup s := by
      rw [mem_alternatingGroup, ← sign_ofSubtype, hv]
      exact mem_alternatingGroup.mp f.2
    have hv' : ι ⟨v, hsign⟩ = f := Subtype.ext hv
    have hin : (⟨v, hsign⟩ : alternatingGroup s) ∈ N.comap ι := by
      change ι ⟨v,hsign⟩ ∈ N
      rwa [hv']
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hin
    apply hf₁
    rw [← hv', hin, map_one]
  have htop : N.comap ι = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top (N.comap ι)).resolve_left hnt
  obtain ⟨g₀,hg₀⟩ := exists_three_cycle (α := s) (by rw [Fintype.card_coe, hs]; decide)
  have hg₀' : IsThreeCycle ((ι g₀ : alternatingGroup α) : Perm α) := by
    rw [← card_support_eq_three_iff]
    change (ofSubtype (g₀ : Perm s)).support.card = 3
    rw [support_ofSubtype, Finset.card_map]
    convert hg₀.card_support using 1
    congr
    exact Subsingleton.elim _ _
  have hgN : ι g₀ ∈ N := show g₀ ∈ N.comap ι from htop.symm ▸ Subgroup.mem_top _
  apply eq_top_iff.mpr
  rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro x hx
  obtain ⟨y, hy⟩ := isConj_iff.mp (alternatingGroup.isThreeCycle_isConj (by simpa only [Nat.card_eq_fintype_card] using h₅) hg₀' hx)
  rw [← hy]
  exact Hn.conj_mem _ hgN _

theorem alternating_perfect (h₅ : 5 ≤ Fintype.card α) : Group.IsPerfect (alternatingGroup α) := by
  letI := alternating_simple h₅
  let A := alternatingGroup α
  have hc : commutator A ≠ ⊥ := by
    intro he
    have ht := (commutator_eq_bot_iff_center_eq_top A).mp he
    have hcard : 4 ≤ Nat.card α := by rw [Nat.card_eq_fintype_card]; omega
    rw [alternatingGroup.center_eq_bot hcard] at ht
    exact bot_ne_top ht
  exact ⟨(Subgroup.Normal.eq_bot_or_eq_top (commutator A)).resolve_left hc⟩

#print axioms small_support_in_normal
#print axioms alternating_pretransitive
#print axioms alternating_simple
#print axioms alternating_perfect

end HS.AlternatingFactors
