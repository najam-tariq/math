import NT.GroupTheory.CosetPartitions.DisplacementGeometry
import NT.GroupTheory.CosetPartitions.FourMoverArithmetic

namespace HS.Fibres

open scoped BigOperators

variable {G I : Type*} [Group G] [Fintype I]

omit [Fintype I] in
theorem partition_cells_disjoint (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) {i j : I} (hne : i ≠ j) :
    Disjoint (cell (H i) (a i)) (cell (H j) (a j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨k, _, hk⟩ := part x
  exact hne ((hk i hi).trans (hk j hj).symm)

omit [Fintype I] in
theorem partition_shifted_cells_disjoint (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i)) (t : G) {i j : I} (hne : i ≠ j) :
    Disjoint (cell (shift (H i) t) (a i*t)) (cell (shift (H j) t) (a j*t)) := by
  rw [shifted_cell, shifted_cell]
  exact Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (partition_cells_disjoint H a part hne) hx hy

theorem fixed_shifted_cell (H : Subgroup G) (a t : G) (ht : t ∈ H) :
    cell (shift H t) (a*t) = cell H a := by
  rw [shifted_cell]
  ext x
  change a⁻¹*(x*t⁻¹) ∈ H ↔ a⁻¹*x ∈ H
  rw [← mul_assoc, H.mul_mem_cancel_right (H.inv_mem ht)]

theorem shifted_self_disjoint (H : Subgroup G) (a t : G) (ht : t ∉ H) :
    Disjoint (cell (shift H t) (a*t)) (cell H a) := by
  rw [shifted_cell, disjoint_comm]
  exact moving_cell_disjoint H a t⁻¹ (fun h => ht (H.inv_mem_iff.mp h))

omit [Group G] [Fintype I] in
private theorem count_partitioned_set [Finite G] (M : Finset I) (A : Set G) (B : I → Set G)
    (hcover : ∀ x ∈ A, ∃! i : M, x ∈ B i.1) :
    ∑ i ∈ M, (A ∩ B i).ncard = A.ncard := by
  classical
  let e : (Σ i : M, ↥(A ∩ B i.1)) ≃ A := Equiv.ofBijective
    (fun z => ⟨z.2.1, z.2.2.1⟩) (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ he
        have hxy : x.1 = y.1 := congrArg Subtype.val he
        obtain ⟨k, _, hk⟩ := hcover x.1 x.2.1
        have hij := (hk i x.2.2).trans (hk j (hxy.symm ▸ y.2.2)).symm
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext hxy)
      · intro x
        obtain ⟨i, hi, _⟩ := hcover x.1 x.2
        exact ⟨⟨i,x.1,x.2,hi⟩,rfl⟩)
  letI (i : M) : Fintype ↥(A ∩ B i.1) := Fintype.ofFinite _
  letI : Fintype A := Fintype.ofFinite _
  have h := Nat.card_congr e
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma] at h
  rw [← Finset.sum_coe_sort M (fun i => (A ∩ B i).ncard)]
  change (∑ i : M, Nat.card ↥(A ∩ B i.1)) = Nat.card A
  simpa only [Nat.card_eq_fintype_card] using h

/-- For one actual common displacement of the original disjoint
partition, a nonempty moving roster has at least five labels. -/
theorem common_displacement_moves_five [Finite G]
    (H : I → Subgroup G) (a : I → G) (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) (t : G) :
    (movers H t).Nonempty → 5 ≤ (movers H t).card := by
  classical
  let M := movers H t
  let C (i : I) := cell (H i) (a i)
  let T (i : I) := cell (shift (H i) t) (a i*t)
  let size (i : I) := Nat.card (H i)
  let flow (i j : I) := (T i ∩ C j).ncard
  have hn (i : I) (hi : i ∈ M) : t ∉ H i := (mem_movers _ _ _).mp hi
  have hsiz (i : I) : (T i).ncard = size i := by
    rw [show T i = cell (shift (H i) t) (a i*t) from rfl, cell_card, shift_card]
  have hCsz (i : I) : (C i).ncard = size i := cell_card _ _
  have hpos (i : I) : 0 < size i := Nat.card_pos
  have hd (i j : I) (he : size i = size j) : i = j := by
    change Nat.card (H i) = Nat.card (H j) at he
    apply distinct
    apply Nat.eq_of_mul_eq_mul_left (hpos i)
    change Nat.card (H i)*(H i).index = Nat.card (H i)*(H j).index
    rw [(H i).card_mul_index, he, (H j).card_mul_index]
  have hrow (i : I) (hi : i ∈ M) : ∑ j ∈ M, flow i j = size i := by
    rw [← hsiz i]
    apply count_partitioned_set
    intro x hx
    obtain ⟨j, hj, huniq⟩ := part x
    have hm : j ∈ M := by
      apply (mem_movers _ _ _).2
      intro ht
      have hne : i ≠ j := fun h => hn i hi (h.symm ▸ ht)
      have htj : x ∈ T j := by
        change x ∈ cell (shift (H j) t) (a j*t)
        rw [fixed_shifted_cell _ _ _ ht]
        exact hj
      exact Set.disjoint_left.mp (partition_shifted_cells_disjoint H a part t hne) hx htj
    exact ⟨⟨j,hm⟩, hj, fun k hk => Subtype.ext (huniq k.1 hk)⟩
  have hdiag (i : I) (hi : i ∈ M) : flow i i = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.disjoint_iff_inter_eq_empty.mp
      (shifted_self_disjoint (H i) (a i) t (hn i hi)))
  have horders (i j : I) (hp : 0 < flow i j) :
      flow i j ∣ size i ∧ flow i j ∣ size j := by
    have hne : (T i ∩ C j).Nonempty := (Set.ncard_pos (Set.toFinite _)).1 hp
    obtain ⟨h₁,h₂⟩ := intersection_order_dvd hne
    rw [shift_card] at h₁
    exact ⟨h₁, h₂⟩
  have hmixed (i j k : I) (hjk : j ≠ k)
      (h2 : 2*flow i j = size i) (h3 : 3*flow i k = size i) : False := by
    apply no_disjoint_half_third (H := shift (H i) t) (a := a i*t)
      (partition_cells_disjoint H a part hjk)
    · rw [shift_card]; exact hpos i
    · rw [shift_card]; exact h2
    · rw [shift_card]; exact h3
  have hfull (i k j : I) (hik : i ≠ k) (he : flow i j = size j) : flow k j = 0 := by
    have hs : T i ∩ C j = C j :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right ((hCsz j).trans he.symm).le
    refine (Set.ncard_eq_zero (Set.toFinite _)).2 ?_
    rw [← hs]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp (partition_shifted_cells_disjoint H a part t hik) hx.2.1 hx.1
  exact five_of_displacement_table M size flow hrow (fun i _ => hpos i) hd hdiag
    (fun i _ j _ => horders i j) (fun i _ j _ k _ => hmixed i j k)
    (fun i _ k _ j _ => hfull i k j)

/-- The ordinary subgroup coset code, upstairs in the original group,
has distance at least five. -/
theorem original_coset_code_distance_five [Finite G]
    (H : I → Subgroup G) (a : I → G) (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) :
    let word := Subgroup.quotientiInfEmbedding H
    ∀ x y : G ⧸ (⨅ i, H i), x ≠ y →
      5 ≤ Nat.card {i : I // word x i ≠ word y i} := by
  classical
  dsimp only
  let word := Subgroup.quotientiInfEmbedding H
  intro x y
  induction x using Quotient.inductionOn' with | _ x =>
    induction y using Quotient.inductionOn' with | _ y =>
      intro hne
      let t := x⁻¹*y
      let M := movers H t
      have ht : t ∉ ⨅ i, H i := fun hm => hne (QuotientGroup.eq.mpr hm)
      have hm : M.Nonempty := by
        have hmiss : ∃ i, t ∉ H i := by
          by_contra! h
          exact ht (Subgroup.mem_iInf.mpr h)
        obtain ⟨i,hi⟩ := hmiss
        exact ⟨i, (mem_movers H t i).2 hi⟩
      have hM := common_displacement_moves_five H a part distinct t hm
      have e : {i : I // word (QuotientGroup.mk x) i ≠ word (QuotientGroup.mk y) i} ≃ M := {
        toFun := fun i => ⟨i.1, (mem_movers _ _ _).2 (fun h => i.2 (QuotientGroup.eq.mpr h))⟩
        invFun := fun i => ⟨i.1, fun h => (mem_movers _ _ _).1 i.2 (QuotientGroup.eq.mp h)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
      }
      change 5 ≤ Nat.card {i : I // word (QuotientGroup.mk x) i ≠ word (QuotientGroup.mk y) i}
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hM

#print axioms common_displacement_moves_five
#print axioms original_coset_code_distance_five

end HS.Fibres
