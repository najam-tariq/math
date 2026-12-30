import NT.GroupTheory.CosetPartitions.RadiusTwo

namespace HS.PrivateCoordinates

open HS.Fibres

variable {I A T : Type*} {P X : I → Type*} [DecidableEq I]
    [Group A] [∀ i, Group (P i)] [MulAction A T] [∀ i, MulAction (P i) (X i)]

abbrev RosterGroup (A : Type*) (P : I → Type*) := A × (∀ i, P i)

def tagMap : RosterGroup A P →* A := MonoidHom.fst _ _

def joint (i : I) : RosterGroup A P →* A × P i :=
  tagMap.prod ((Pi.evalMonoidHom P i).comp (MonoidHom.snd _ _))

theorem joint_surjective (i : I) : Function.Surjective (joint (A := A) (P := P) i) := by
  rintro ⟨a,x⟩
  exact ⟨(a,Pi.mulSingle i x), Prod.ext rfl (Pi.mulSingle_eq_same i x)⟩

def roster (t₀ : T) (x₀ : ∀ i, X i) (i : I) : Subgroup (RosterGroup A P) :=
  ((MulAction.stabilizer A t₀).prod (MulAction.stabilizer (P i) (x₀ i))).comap (joint i)

omit [DecidableEq I] in
theorem roster_mem (t₀ : T) (x₀ : ∀ i, X i) (i : I) (g : RosterGroup A P) :
    g ∈ roster t₀ x₀ i ↔ g.1 • t₀ = t₀ ∧ g.2 i • x₀ i = x₀ i :=
  Iff.rfl

omit [DecidableEq I] in
theorem cell_roster_mem (t₀ : T) (x₀ : ∀ i, X i) (i : I) (a g : RosterGroup A P) :
    g ∈ cell (roster t₀ x₀ i) a ↔
      g.1 • t₀ = a.1 • t₀ ∧ g.2 i • x₀ i = a.2 i • x₀ i := by
  change a⁻¹*g ∈ roster t₀ x₀ i ↔ _
  rw [roster_mem]
  change (a.1⁻¹ * g.1) • t₀ = t₀ ∧ ((a.2 i)⁻¹ * g.2 i) • x₀ i = x₀ i ↔ _
  simp only [mul_smul, inv_smul_eq_iff]

theorem roster_index [MulAction.IsPretransitive A T] [∀ i, MulAction.IsPretransitive (P i) (X i)]
    (t₀ : T) (x₀ : ∀ i, X i) (i : I) :
    (roster (A := A) (P := P) t₀ x₀ i).index = Nat.card T * Nat.card (X i) := by
  rw [roster, Subgroup.index_comap_of_surjective _ (joint_surjective i), Subgroup.index_prod,
    MulAction.index_stabilizer_of_transitive, MulAction.index_stabilizer_of_transitive]

/-- Two translated cells using the same tag can always overlap:
their other two conditions are on separate coordinates. -/
theorem shared_tag_intersects (t₀ : T) (x₀ : ∀ i, X i) {i j : I} (hne : i ≠ j)
    (a b : RosterGroup A P) (htag : a.1 • t₀ = b.1 • t₀) :
    (cell (roster t₀ x₀ i) a ∩ cell (roster t₀ x₀ j) b).Nonempty := by
  refine ⟨(a.1, Function.update a.2 j (b.2 j)), ?_⟩
  exact ⟨(cell_roster_mem _ _ _ _ _).2 ⟨rfl, by simp [Function.update_of_ne hne]⟩,
    (cell_roster_mem _ _ _ _ _).2 ⟨htag, by simp⟩⟩

omit [DecidableEq I] in
theorem different_tags_disjoint (t₀ : T) (x₀ : ∀ i, X i) (i j : I)
    (a b : RosterGroup A P) (htag : a.1 • t₀ ≠ b.1 • t₀) :
    Disjoint (cell (roster t₀ x₀ i) a) (cell (roster t₀ x₀ j) b) :=
  Set.disjoint_left.mpr fun _ hg hg' => htag
    (((cell_roster_mem _ _ _ _ _).1 hg).1.symm.trans ((cell_roster_mem _ _ _ _ _).1 hg').1)

theorem no_placement [Finite I] [Finite T] (t₀ : T) (x₀ : ∀ i, X i)
    (hcard : Nat.card T < Nat.card I) (a : I → RosterGroup A P) :
    ¬ (∀ g : RosterGroup A P, ∃! i, g ∈ cell (roster t₀ x₀ i) (a i)) := by
  intro part
  have hinj : Function.Injective (fun i => (a i).1 • t₀) := by
    intro i j he
    by_contra hn
    obtain ⟨g,hg,hg'⟩ := shared_tag_intersects t₀ x₀ hn (a i) (a j) he
    obtain ⟨k,_,hk⟩ := part g
    exact hn ((hk i hg).trans (hk j hg').symm)
  exact hcard.not_ge (Nat.card_le_card_of_injective _ hinj)

omit [DecidableEq I] in
theorem pairwise_separate_placements [MulAction.IsPretransitive A T] [Nontrivial T]
    (t₀ : T) (x₀ : ∀ i, X i) (i j : I) :
    ∃ a b : RosterGroup A P, Disjoint (cell (roster t₀ x₀ i) a) (cell (roster t₀ x₀ j) b) := by
  obtain ⟨y,hy⟩ := exists_ne t₀
  obtain ⟨b,hb⟩ := MulAction.exists_smul_eq A t₀ y
  exact ⟨(1,1),(b,1),different_tags_disjoint t₀ x₀ i j _ _ (by simpa [hb] using hy.symm)⟩

#print axioms roster_index
#print axioms no_placement
#print axioms pairwise_separate_placements

end HS.PrivateCoordinates
