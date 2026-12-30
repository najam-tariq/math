import NT.Analysis.CrackSupport.PlanarCoordinates

open Set

namespace MumfordShah
noncomputable section

def CrackSystem.mergeEnum (S T : CrackSystem) :
    Fin (Fintype.card (Fin S.count ⊕ Fin T.count)) ≃ (Fin S.count ⊕ Fin T.count) :=
  (Fintype.equivFin _).symm

def CrackSystem.mergeArc (S T : CrackSystem) (i : Fin S.count ⊕ Fin T.count) : Arc :=
  Sum.elim S.arc T.arc i

theorem CrackSystem.arcClosed_subset_carrier (S : CrackSystem) (i : Fin S.count) :
    (S.arc i).map '' Icc (0:ℝ) 1 ⊆ S.closedCarrier :=
  fun _ hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩)

theorem CrackSystem.arcInterior_subset_carrier (S : CrackSystem) (i : Fin S.count) :
    (S.arc i).map '' Ioo (0:ℝ) 1 ⊆ S.closedCarrier :=
  (image_mono Ioo_subset_Icc_self).trans (S.arcClosed_subset_carrier i)

theorem CrackSystem.isolated_subset_carrier (S : CrackSystem) :
    (↑S.isolated : Set Plane) ⊆ S.closedCarrier := fun _ hz => Or.inl hz

theorem CrackSystem.mergeArc_meet {S T : CrackSystem} (hD : Disjoint S.closedCarrier T.closedCarrier)
    {i k : Fin S.count ⊕ Fin T.count} (hne : i≠k) :
    Disjoint ((S.mergeArc T i).map '' Ioo (0:ℝ) 1) ((S.mergeArc T k).map '' Icc (0:ℝ) 1) := by
  cases i with
  | inl i =>
    cases k with
    | inl k => exact S.meetOnlyAtEndpoints (fun h => hne (congrArg Sum.inl h))
    | inr k => exact hD.mono (S.arcInterior_subset_carrier i) (T.arcClosed_subset_carrier k)
  | inr i =>
    cases k with
    | inl k => exact hD.symm.mono (T.arcInterior_subset_carrier i) (S.arcClosed_subset_carrier k)
    | inr k => exact T.meetOnlyAtEndpoints (fun h => hne (congrArg Sum.inr h))

/-- Merge physical crack systems with disjoint closed carriers. This
preserves all endpoint conditions on the constituent systems. -/
def CrackSystem.merge (S T : CrackSystem) (hD : Disjoint S.closedCarrier T.closedCarrier) : CrackSystem := by
  classical
  let e := S.mergeEnum T
  refine {
    count := _
    arc := fun i => S.mergeArc T (e i)
    isolated := S.isolated∪T.isolated
    isolatedWithin := ?_
    isolatedMissInterior := ?_
    meetOnlyAtEndpoints := fun {i k} h => CrackSystem.mergeArc_meet hD (fun he => h (e.injective he)) }
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact S.isolatedWithin h
    · exact T.isolatedWithin h
  · intro i
    apply Set.disjoint_left.mpr
    intro z hz ha
    change z ∈ S.isolated∪T.isolated at hz
    rcases Finset.mem_union.mp hz with h|h
    · cases he : e i with
      | inl k =>
        rw [he] at ha
        exact Set.disjoint_left.mp (S.isolatedMissInterior k) h ha
      | inr k =>
        rw [he] at ha
        exact Set.disjoint_left.mp hD (S.isolated_subset_carrier h) (T.arcInterior_subset_carrier k ha)
    · cases he : e i with
      | inl k =>
        rw [he] at ha
        exact Set.disjoint_left.mp hD (S.arcInterior_subset_carrier k ha) (T.isolated_subset_carrier h)
      | inr k =>
        rw [he] at ha
        exact Set.disjoint_left.mp (T.isolatedMissInterior k) h ha

theorem CrackSystem.merge_carrier (S T : CrackSystem) (hD : Disjoint S.closedCarrier T.closedCarrier) :
    (S.merge T hD).closedCarrier=S.closedCarrier∪T.closedCarrier := by
  classical
  let e := S.mergeEnum T
  ext z
  constructor
  · intro hz
    change z ∈ (↑(S.isolated∪T.isolated) : Set Plane) ∪ ⋃ i, (S.mergeArc T (e i)).map '' Icc (0:ℝ) 1 at hz
    rcases hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact Or.inl (S.isolated_subset_carrier h)
      · exact Or.inr (T.isolated_subset_carrier h)
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases he : e i with
    | inl k =>
      rw [he] at hi
      exact Or.inl (S.arcClosed_subset_carrier k hi)
    | inr k =>
      rw [he] at hi
      exact Or.inr (T.arcClosed_subset_carrier k hi)
  · intro hz
    change z ∈ (↑(S.isolated∪T.isolated) : Set Plane) ∪ ⋃ i, (S.mergeArc T (e i)).map '' Icc (0:ℝ) 1
    rcases hz with h|h
    · rcases h with h|h
      · exact Or.inl (Finset.mem_union.mpr (Or.inl h))
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        refine Or.inr (mem_iUnion.mpr ⟨e.symm (Sum.inl i),?_⟩)
        rw [e.apply_symm_apply]
        exact hi
    · rcases h with h|h
      · exact Or.inl (Finset.mem_union.mpr (Or.inr h))
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        refine Or.inr (mem_iUnion.mpr ⟨e.symm (Sum.inr i),?_⟩)
        rw [e.apply_symm_apply]
        exact hi

theorem CrackSystem.merge_cut (S T : CrackSystem) (hD : Disjoint S.closedCarrier T.closedCarrier) :
    (S.merge T hD).cut=S.cut∪T.cut := by
  change unitSquare∩(S.merge T hD).closedCarrier =
    (unitSquare∩S.closedCarrier)∪(unitSquare∩T.closedCarrier)
  rw [S.merge_carrier T hD,inter_union_distrib_left]

#print axioms CrackSystem.merge_cut

end
end MumfordShah
