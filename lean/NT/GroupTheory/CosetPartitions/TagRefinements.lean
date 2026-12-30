import NT.GroupTheory.CosetPartitions.TagBalance

namespace HS.PrivateCoordinates

open HS.Fibres
open scoped BigOperators

variable {I A T : Type*} {P X : I → Type*} [DecidableEq I]
    [Group A] [∀ i, Group (P i)] [MulAction A T] [∀ i, MulAction (P i) (X i)]

/-- Any subroster of size at most the number of tags can be placed
disjointly by assigning different tags. This placement need not
extend the single fixed balanced placement to all labels. -/
theorem small_subroster_disjoint [Finite T] [MulAction.IsPretransitive A T]
    (t₀ : T) (x₀ : ∀ i, X i) (s : Finset I) (hcard : s.card ≤ Nat.card T) :
    ∃ a : I → RosterGroup A P, (s : Set I).Pairwise
      (fun i j => Disjoint (cell (roster t₀ x₀ i) (a i)) (cell (roster t₀ x₀ j) (a j))) := by
  classical
  letI : Fintype T := Fintype.ofFinite _
  obtain ⟨f⟩ : Nonempty (s ↪ T) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := T)] using hcard)
  choose b hb using fun j : s => MulAction.exists_smul_eq A t₀ (f j)
  let a (i : I) : RosterGroup A P := if h : i ∈ s then (b ⟨i,h⟩,1) else 1
  refine ⟨a, ?_⟩
  intro i hi j hj hn
  apply different_tags_disjoint t₀ x₀ i j (a i) (a j)
  change i ∈ s at hi
  change j ∈ s at hj
  simp only [a, dif_pos hi, dif_pos hj, hb]
  exact fun h => hn (congrArg Subtype.val (f.injective h))

omit [DecidableEq I] in
set_option maxHeartbeats 600000 in
/-- Exactness for the fixed placement persists in every quotient
coarser than the tag projection. In particular this includes common
refinements of any collection whose kernels contain the private part. -/
theorem counts_for_tag_overgroup [Finite A] [Fintype I] [∀ i, Finite (P i)]
    (H : I → Subgroup (RosterGroup A P)) (a : I → RosterGroup A P)
    (balanced : ∀ u : A, ∑ i, Nat.card (fibreCell tagMap (H i) (a i) u) =
      Nat.card (fibreCell (tagMap (A := A) (P := P)) ⊤ 1 u))
    (K : Subgroup (RosterGroup A P)) [K.Normal]
    (hK : (tagMap (A := A) (P := P)).ker ≤ K) (q : RosterGroup A P ⧸ K) :
    ∑ i, Nat.card (fibreCell (QuotientGroup.mk' K) (H i) (a i) q) =
      Nat.card (fibreCell (QuotientGroup.mk' K) ⊤ 1 q) := by
  let ρ := QuotientGroup.mk' K
  let φ := ρ.comp (MonoidHom.inl A (∀ i, P i))
  have hf : ρ = φ.comp tagMap := by
    ext g
    have he : ((1,g.2) : RosterGroup A P) ∈ K := hK rfl
    have hm : ρ (1,g.2) = 1 := (QuotientGroup.eq_one_iff _).2 he
    change ρ g = ρ (g.1,1)
    calc
      _ = ρ ((g.1,1) * (1,g.2)) := by simp
      _ = _ := by rw [map_mul,hm,mul_one]
  change (∑ i, Nat.card (fibreCell ρ (H i) (a i) q)) = Nat.card (fibreCell ρ ⊤ 1 q)
  rw [hf]
  exact exact_counts_coarsen (tagMap (A := A) (P := P)) φ H a balanced q

#print axioms small_subroster_disjoint
#print axioms counts_for_tag_overgroup

end HS.PrivateCoordinates
