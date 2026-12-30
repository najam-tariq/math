import NT.Analysis.CrackSupport.ExteriorArcEdges
import NT.Analysis.CrackSupport.SpliceEnergy

open Set MeasureTheory

namespace MumfordShah
noncomputable section

def exteriorCoordinate (j : ℕ) (z : Plane) : Prop :=
  coordCLM 0 z≤testLeft j ∨ testRight j≤coordCLM 0 z

theorem mem_exteriorOfSite_iff (j : ℕ) (z : Plane) :
    z ∈ exteriorOfSite j ↔ z ∈ unitSquare ∧ exteriorCoordinate j z := by
  constructor
  · rintro ⟨hz,hno⟩
    refine ⟨hz,?_⟩
    by_cases h : coordCLM 0 z≤testLeft j
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hg => hno ⟨⟨lt_of_not_ge h,hg⟩,hz.2⟩)
  · rintro ⟨hz,hout⟩
    exact ⟨hz,fun hx => hout.elim (fun h => (not_lt_of_ge h) hx.1.1)
      (fun h => (not_lt_of_ge h) hx.1.2)⟩

def ExteriorArcIndex (S : CrackSystem) (j : ℕ) (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) :=
  Σ i : Fin S.count, {k : Fin (D i).n // (D i).exteriorEdge k}

noncomputable instance exteriorArcIndex_fintype (S : CrackSystem) (j : ℕ)
    (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) : Fintype (ExteriorArcIndex S j D) := by
  classical
  unfold ExteriorArcIndex
  infer_instance

def exteriorArc {S : CrackSystem} {j : ℕ} {D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j}
    (i : ExteriorArcIndex S j D) : Arc :=
  (D i.1).edgeArc i.2.val

theorem exteriorArc_closed_outside {S : CrackSystem} {j : ℕ}
    {D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j} (i : ExteriorArcIndex S j D) :
    (exteriorArc i).map '' Icc (0:ℝ) 1 ⊆ {z | exteriorCoordinate j z} := by
  change ((D i.1).edgeArc i.2.val).map '' Icc (0:ℝ) 1 ⊆ _
  rw [(D i.1).edgeArc_closed]
  rintro z ⟨t,ht,rfl⟩
  exact i.2.property.elim (fun h => Or.inl (h _ ht)) (fun h => Or.inr (h _ ht))

theorem exteriorArc_closed_subset {S : CrackSystem} {j : ℕ}
    {D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j} (i : ExteriorArcIndex S j D) :
    (exteriorArc i).map '' Icc (0:ℝ) 1 ⊆ (S.arc i.1).map '' Icc (0:ℝ) 1 := by
  change ((D i.1).edgeArc i.2.val).map '' Icc (0:ℝ) 1 ⊆ _
  rw [(D i.1).edgeArc_closed]
  exact image_mono (Icc_subset_Icc ((D i.1).paths _).1 ((D i.1).paths _).2)

theorem exteriorArc_open_subset {S : CrackSystem} {j : ℕ}
    {D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j} (i : ExteriorArcIndex S j D) :
    (exteriorArc i).map '' Ioo (0:ℝ) 1 ⊆ (S.arc i.1).map '' Ioo (0:ℝ) 1 := by
  change ((D i.1).edgeArc i.2.val).map '' Ioo (0:ℝ) 1 ⊆ _
  rw [(D i.1).edgeArc_open]
  exact image_mono (Ioo_subset_Ioo ((D i.1).paths _).1 ((D i.1).paths _).2)

theorem exteriorArc_disjoint {S : CrackSystem} {j : ℕ}
    {D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j}
    {i k : ExteriorArcIndex S j D} (hne : i≠k) :
    Disjoint ((exteriorArc i).map '' Ioo (0:ℝ) 1) ((exteriorArc k).map '' Icc (0:ℝ) 1) := by
  rcases i with ⟨i,ei⟩
  rcases k with ⟨k,ek⟩
  by_cases h : i=k
  · subst k
    have hne' : ei.val≠ek.val := by
      intro hh
      have he : ei=ek := Subtype.ext hh
      exact hne (by rw [he])
    change Disjoint (((D i).edgeArc ei.val).map '' Ioo (0:ℝ) 1)
      (((D i).edgeArc ek.val).map '' Icc (0:ℝ) 1)
    rw [(D i).edgeArc_open,(D i).edgeArc_closed,Set.disjoint_left]
    rintro z ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    have ht' : t∈Icc (0:ℝ) 1 := ⟨((D i).paths _).1.trans ht.1.le,
      ht.2.le.trans ((D i).paths _).2⟩
    have hu' : u∈Icc (0:ℝ) 1 := ⟨((D i).paths _).1.trans hu.1,
      hu.2.trans ((D i).paths _).2⟩
    have hEq := (S.arc i).injective hu' ht' he
    rw [hEq] at hu
    exact Set.disjoint_left.mp ((D i).edge_disjoint hne') ht hu
  · exact (S.meetOnlyAtEndpoints h).mono (exteriorArc_open_subset ⟨i,ei⟩) (exteriorArc_closed_subset ⟨k,ek⟩)

def exteriorArcEnum (S : CrackSystem) (j : ℕ) (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) :
    Fin (Fintype.card (ExteriorArcIndex S j D)) ≃ ExteriorArcIndex S j D :=
  (Fintype.equivFin _).symm

def exteriorCrackSystem (S : CrackSystem) (j : ℕ)
    (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) : CrackSystem := by
  classical
  let e := exteriorArcEnum S j D
  exact {
    count := _
    arc := fun i => exteriorArc (e i)
    isolated := S.isolated.filter (exteriorCoordinate j)
    isolatedWithin := fun _ hz => S.isolatedWithin (Finset.mem_filter.mp hz).1
    isolatedMissInterior := fun i => (S.isolatedMissInterior (e i).1).mono
      (fun _ hz => (Finset.mem_filter.mp hz).1) (exteriorArc_open_subset (e i))
    meetOnlyAtEndpoints := fun {i k} hne => exteriorArc_disjoint (fun h => hne (e.injective h)) }

theorem exteriorCrackSystem_carrier_outside (S : CrackSystem) (j : ℕ)
    (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) :
    (exteriorCrackSystem S j D).closedCarrier ⊆ {z | exteriorCoordinate j z} := by
  classical
  let e := exteriorArcEnum S j D
  intro z hz
  change z ∈ (↑(S.isolated.filter (exteriorCoordinate j)) : Set Plane) ∪
    ⋃ i, (exteriorArc (e i)).map '' Icc (0:ℝ) 1 at hz
  rcases hz with h|h
  · exact (Finset.mem_filter.mp h).2
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact exteriorArc_closed_outside (e i) hi

theorem exteriorCrackSystem_cut_subset (S : CrackSystem) (j : ℕ)
    (D : ∀ i : Fin S.count, ArcSeamPartition (S.arc i) j) :
    (exteriorCrackSystem S j D).cut ⊆ S.cut := by
  classical
  let e := exteriorArcEnum S j D
  intro z hz
  refine ⟨hz.1,?_⟩
  have hz' : z ∈ (↑(S.isolated.filter (exteriorCoordinate j)) : Set Plane) ∪
    ⋃ i, (exteriorArc (e i)).map '' Icc (0:ℝ) 1 := hz.2
  rcases hz' with h|h
  · exact Or.inl (Finset.mem_filter.mp h).1
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨(e i).1,exteriorArc_closed_subset (e i) hi⟩)

theorem AdmissiblePair.supported_cut_off_seams (P : AdmissiblePair)
    (hs : SupportedIncludingEquality fixedImage 1 P) (j : ℕ) (right : Bool)
    {z : Plane} (hz : z∈P.cracks.cut) : coordCLM 0 z≠siteSeam j right := by
  obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
  intro h
  change x=siteSeam j right at h
  subst x
  have hcol : siteSeam j right ∈ siteCollar j right :=
    ⟨by linarith only [radius_pos j],by linarith only [radius_pos j]⟩
  exact (P.intact_on_supported_collar hs hcol hz.1.2).2 hz

/-- The finite exterior arc system has exactly the original physical
cracks outside the open test strip. None of its closed carriers enters
the interior in the horizontal coordinate. -/
theorem exteriorCrackSystem_cut_eq (P : AdmissiblePair)
    (hs : SupportedIncludingEquality fixedImage 1 P) (j : ℕ)
    (D : ∀ i : Fin P.cracks.count, ArcSeamPartition (P.cracks.arc i) j) :
    (exteriorCrackSystem P.cracks j D).cut = exteriorOfSite j∩P.cracks.cut := by
  classical
  let S := P.cracks
  let R := exteriorCrackSystem S j D
  let e := exteriorArcEnum S j D
  ext z
  constructor
  · intro hz
    have hp := exteriorCrackSystem_cut_subset S j D hz
    have hx := exteriorCrackSystem_carrier_outside S j D (show z∈R.closedCarrier from hz.2)
    exact ⟨(mem_exteriorOfSite_iff j z).mpr ⟨hz.1,hx⟩,hp⟩
  · rintro ⟨hE,hP⟩
    refine ⟨hP.1,?_⟩
    have hO := ((mem_exteriorOfSite_iff j z).mp hE).2
    change z ∈ (↑(S.isolated.filter (exteriorCoordinate j)) : Set Plane) ∪
      ⋃ i, (exteriorArc (e i)).map '' Icc (0:ℝ) 1
    rcases hP.2 with hi|hi
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,hO⟩)
    · obtain ⟨i,t,ht,htz⟩ := mem_iUnion.mp hi
      have hXt : coordCLM 0 ((S.arc i).map t)<testLeft j ∨
          testRight j<coordCLM 0 ((S.arc i).map t) := by
        rw [htz]
        rcases hO with hl|hr
        · exact Or.inl (lt_of_le_of_ne hl (P.supported_cut_off_seams hs j false hP))
        · exact Or.inr (lt_of_le_of_ne hr (P.supported_cut_off_seams hs j true hP).symm)
      obtain ⟨k,hk⟩ := (D i).exists_edge_cover ht
      have hgood : (D i).exteriorEdge k := (D i).exteriorEdge_of_point k hk hXt
      let i' : ExteriorArcIndex S j D := ⟨i,⟨k,hgood⟩⟩
      refine Or.inr (mem_iUnion.mpr ⟨e.symm i',?_⟩)
      rw [e.apply_symm_apply]
      change z ∈ ((D i).edgeArc k).map '' Icc (0:ℝ) 1
      rw [(D i).edgeArc_closed]
      exact ⟨t,hk,htz⟩

#print axioms exteriorCrackSystem_carrier_outside
#print axioms exteriorCrackSystem_cut_eq

end
end MumfordShah
