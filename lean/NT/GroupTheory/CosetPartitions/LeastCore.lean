import NT.GroupTheory.CosetPartitions.CommonDisplacement

namespace HS.Fibres

universe u v

variable {G : Type u} [Group G] {I : Type v} [Fintype I]

omit [Fintype I] in
/-- Quotienting by a common normal subgroup preserves the exact
partition and every original index, without assuming the cells are
subgroups or the individual subgroups are normal. -/
theorem quotient_of_common_normal (N : Subgroup G) [N.Normal]
    (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) (hN : ∀ i, N ≤ H i) :
    let π := QuotientGroup.mk' N
    let B := fun i => (H i).map π
    (∀ q : G ⧸ N, ∃! i, q ∈ cell (B i) (π (a i))) ∧
    (∀ i, (B i).index = (H i).index) := by
  dsimp only
  let π := QuotientGroup.mk' N
  let B := fun i => (H i).map π
  have hcomap (i : I) : (B i).comap π = H i := by
    apply Subgroup.comap_map_eq_self
    change (QuotientGroup.mk' N).ker ≤ H i
    rw [QuotientGroup.ker_mk']
    exact hN i
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    have he (i : I) : π x ∈ cell (B i) (π (a i)) ↔ x ∈ cell (H i) (a i) := by
      change (π (a i))⁻¹ * π x ∈ B i ↔ (a i)⁻¹*x ∈ H i
      rw [← map_inv, ← map_mul]
      change (a i)⁻¹*x ∈ (B i).comap π ↔ _
      rw [hcomap i]
    exact existsUnique_congr he |>.mpr (part x)
  · intro i
    exact ((B i).index_comap_of_surjective (QuotientGroup.mk'_surjective N)).symm.trans
      (congrArg Subgroup.index (hcomap i))

omit [Fintype I] in
theorem least_counterexample_core_free [Finite G]
    (H : I → Subgroup G) (a : I → G) (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index)
    (minimal : ∀ (Q : Type u) [Group Q] [Finite Q], Nat.card Q < Nat.card G →
      ∀ (B : I → Subgroup Q) (b : I → Q), (∀ q : Q, ∃! i, q ∈ cell (B i) (b i)) →
        ¬ Function.Injective fun i => (B i).index) :
    (⨅ i, (H i).normalCore) = ⊥ := by
  let N := ⨅ i, (H i).normalCore
  letI : N.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  by_contra hn
  change N ≠ ⊥ at hn
  have hcN : 1 < Nat.card N := by
    have hp : 0 < Nat.card N := Nat.card_pos
    have he : Nat.card N ≠ 1 := fun he => hn (N.eq_bot_iff_card.mpr he)
    omega
  have hcard : Nat.card (G ⧸ N) < Nat.card G := by
    calc
      _ = Nat.card (G ⧸ N) * 1 := (mul_one _).symm
      _ < Nat.card (G ⧸ N) * Nat.card N := Nat.mul_lt_mul_of_pos_left hcN Nat.card_pos
      _ = _ := (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
  have hN (i : I) : N ≤ H i :=
    (iInf_le (fun j => (H j).normalCore) i).trans (H i).normalCore_le
  obtain ⟨hpart, hindex⟩ := quotient_of_common_normal N H a part hN
  let π := QuotientGroup.mk' N
  apply minimal (G ⧸ N) hcard (fun i => (H i).map π) (π ∘ a) hpart
  intro i j he
  exact distinct ((hindex i).symm.trans (he.trans (hindex j)))

/-- The labels on whose coset actions a normal subgroup acts nontrivially.
For a normal subgroup, containment in the stabilizer is equivalent to
containment in the kernel of the whole coset action. -/
noncomputable def activeNormalLabels (H : I → Subgroup G) (N : Subgroup G) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬ N ≤ (MulAction.toPermHom G (G ⧸ H i)).ker

theorem normal_subgroup_active_five [Finite G]
    (H : I → Subgroup G) (a : I → G) (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index)
    (N : Subgroup G) [N.Normal] (hout : ¬ N ≤ ⨅ i, (H i).normalCore) :
    5 ≤ (activeNormalLabels H N).card := by
  classical
  have hmiss : ∃ i, ¬ N ≤ H i := by
    by_contra! hall
    exact hout (le_iInf fun i => Subgroup.normal_le_normalCore.mpr (hall i))
  obtain ⟨i, hi⟩ := hmiss
  obtain ⟨t, htN, ht⟩ := SetLike.not_le_iff_exists.mp hi
  have hm : (movers H t).Nonempty := ⟨i, (mem_movers _ _ _).2 ht⟩
  apply (common_displacement_moves_five H a part distinct t hm).trans
  apply Finset.card_le_card
  intro j hj
  have htj := (mem_movers _ _ _).1 hj
  simp only [activeNormalLabels, Finset.mem_filter, Finset.mem_univ, true_and,
    ← Subgroup.normalCore_eq_ker]
  exact fun h => htj ((H j).normalCore_le (h htN))

theorem least_counterexample_normal_active_five [Finite G]
    (H : I → Subgroup G) (a : I → G) (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index)
    (minimal : ∀ (Q : Type u) [Group Q] [Finite Q], Nat.card Q < Nat.card G →
      ∀ (B : I → Subgroup Q) (b : I → Q), (∀ q : Q, ∃! i, q ∈ cell (B i) (b i)) →
        ¬ Function.Injective fun i => (B i).index)
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) :
    5 ≤ (activeNormalLabels H N).card := by
  apply normal_subgroup_active_five H a part distinct N
  rw [least_counterexample_core_free H a part distinct minimal]
  exact fun h => hne (le_bot_iff.mp h)

#print axioms least_counterexample_core_free
#print axioms least_counterexample_normal_active_five

end HS.Fibres
