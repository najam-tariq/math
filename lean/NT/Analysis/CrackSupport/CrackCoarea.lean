import NT.Analysis.CrackSupport.PhysicalStatement
import NT.Analysis.CrackSupport.ScalarCoarea

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

/-- One of the actual Euclidean coordinates of the planar model. -/
def coordCLM (i : Fin 2) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap

@[simp] theorem coordCLM_apply (i : Fin 2) (z : Plane) : coordCLM i z = WithLp.ofLp z i := rfl

/-- Interior parameters contributing to a specified planar patch. -/
def Arc.patchParameters (γ : Arc) (A : Set Plane) : Set ℝ := Ioo 0 1 ∩ γ.map ⁻¹' A

/-- Section cardinality in the geometric trace of the arc, not in a parametrized
list with repeated points. Endpoints are accounted for separately at system level. -/
def Arc.patchSectionCount (γ : Arc) (A : Set Plane) (i : Fin 2) (s : ℝ) : ℝ≥0∞ :=
  ((A ∩ γ.map '' Ioo 0 1) ∩ (coordCLM i) ⁻¹' {s}).encard

theorem Arc.patchParameters_measurable (γ : Arc) {A : Set Plane} (hA : MeasurableSet A) :
    MeasurableSet (γ.patchParameters A) := by
  classical
  let D : Set ℝ := Ioo 0 1
  let g := D.piecewise γ.map (fun _ => (0 : Plane))
  have hg : Measurable g := γ.smoothInterior.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioo
  have h : γ.patchParameters A = D ∩ g ⁻¹' A := by
    ext t
    by_cases ht : t ∈ D
    · have hgt : g t = γ.map t := by simp [g, ht]
      change (t ∈ D ∧ γ.map t ∈ A) ↔ (t ∈ D ∧ g t ∈ A)
      rw [hgt]
    · exact ⟨fun h => (ht h.1).elim, fun h => (ht h.1).elim⟩
  rw [h]
  exact measurableSet_Ioo.inter (hg hA)

private theorem Arc.patchSectionCount_eq_scalar (γ : Arc) (A : Set Plane) (i : Fin 2) (s : ℝ) :
    γ.patchSectionCount A i s = sliceMultiplicity (coordCLM i ∘ γ.map) (γ.patchParameters A) s := by
  let T := γ.patchParameters A ∩ (coordCLM i ∘ γ.map) ⁻¹' {s}
  have he : γ.map '' T = (A ∩ γ.map '' Ioo 0 1) ∩ (coordCLM i) ⁻¹' {s} := by
    ext z
    constructor
    · rintro ⟨t,⟨⟨ht,hA⟩,hp⟩,rfl⟩
      exact ⟨⟨hA,⟨t,ht,rfl⟩⟩,hp⟩
    · rintro ⟨⟨hA,⟨t,ht,rfl⟩⟩,hp⟩
      exact ⟨t,⟨⟨ht,hA⟩,hp⟩,rfl⟩
  have hi : InjOn γ.map T := γ.injective.mono fun _ ht => Ioo_subset_Icc_self ht.1.1
  unfold Arc.patchSectionCount sliceMultiplicity
  change (((A ∩ γ.map '' Ioo 0 1) ∩ (coordCLM i) ⁻¹' {s}).encard : ℝ≥0∞) = T.encard
  rw [←he,hi.encard_image]

/-- Coarea for one of the literal regular finite arcs in any Borel planar
patch, with weight on the projected coordinate. -/
theorem Arc.patch_coarea (γ : Arc) {A : Set Plane} (hA : MeasurableSet A) (i : Fin 2)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (γ.patchSectionCount A i) volume ∧
    (∫⁻ s, w s * γ.patchSectionCount A i s) =
      ∫⁻ t in γ.patchParameters A, ENNReal.ofReal |coordCLM i (deriv γ.map t)| * w (coordCLM i (γ.map t)) := by
  have hc : ContDiffOn ℝ 1 (coordCLM i ∘ γ.map) (Ioo 0 1) :=
    (coordCLM i).contDiff.comp_contDiffOn γ.smoothInterior
  have he : γ.patchSectionCount A i = sliceMultiplicity (coordCLM i ∘ γ.map) (γ.patchParameters A) :=
    funext (γ.patchSectionCount_eq_scalar A i)
  have ⟨hm,h⟩ := scalar_coarea hc (γ.patchParameters_measurable hA) inter_subset_left w hw
  rw [he]
  refine ⟨hm,h.trans ?_⟩
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (γ.patchParameters_measurable hA)] with t ht
  have hγ : HasDerivAt γ.map (deriv γ.map t) t :=
    ((γ.smoothInterior t ht.1).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_Ioo.mem_nhds ht.1) |>.hasDerivAt
  rw [((coordCLM i).hasFDerivAt.comp_hasDerivAt t hγ).deriv]
  rfl

/-- The actual endpoints and isolated singular points, including boundary
vertices. Their coordinate images are finite and therefore null. -/
def CrackSystem.vertices (S : CrackSystem) : Set Plane :=
  (↑S.isolated : Set Plane) ∪ ⋃ j, {(S.arc j).map 0, (S.arc j).map 1}

theorem CrackSystem.vertices_finite (S : CrackSystem) : S.vertices.Finite := by
  unfold CrackSystem.vertices
  exact S.isolated.finite_toSet.union (finite_iUnion fun _ => (finite_singleton _).insert _)

/-- Geometric section of the full finite crack system in the test patch. -/
def CrackSystem.patchSectionCount (S : CrackSystem) (A : Set Plane) (i : Fin 2) (s : ℝ) : ℝ≥0∞ :=
  ((A ∩ S.cut) ∩ (coordCLM i) ⁻¹' {s}).encard

private theorem CrackSystem.patchSectionCount_eq_sum (S : CrackSystem) {A : Set Plane}
    (hA : A ⊆ unitSquare) (i : Fin 2) :
    S.patchSectionCount A i =ᵐ[volume] fun s => ∑' j, (S.arc j).patchSectionCount A i s := by
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ coordCLM i '' S.vertices :=
    ((S.vertices_finite.image (coordCLM i)).countable).ae_notMem volume
  filter_upwards [hnull] with s hs
  let T (j : Fin S.count) := (A ∩ (S.arc j).map '' Ioo 0 1) ∩ (coordCLM i) ⁻¹' {s}
  have he : ((A ∩ S.cut) ∩ (coordCLM i) ⁻¹' {s}) = ⋃ j, T j := by
    ext z
    constructor
    · rintro ⟨⟨hzA,hzSq,hzCr⟩,hzs⟩
      have hzv : z ∉ S.vertices := fun h => hs ⟨z,h,mem_singleton_iff.mp hzs⟩
      rcases hzCr with hi|hj
      · exact (hzv (Or.inl hi)).elim
      · obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hj
        have hti : t ∈ Ioo (0 : ℝ) 1 := by
          constructor
          · by_contra! hno
            have ht0 := le_antisymm hno ht.1
            rw [ht0] at hzv
            exact hzv (Or.inr (mem_iUnion.mpr ⟨j,by simp⟩))
          · by_contra! hno
            have ht1 := le_antisymm ht.2 hno
            rw [ht1] at hzv
            exact hzv (Or.inr (mem_iUnion.mpr ⟨j,by simp⟩))
        exact mem_iUnion.mpr ⟨j,⟨⟨hzA,⟨t,hti,rfl⟩⟩,hzs⟩⟩
    · intro hz
      obtain ⟨j,⟨⟨hzA,⟨t,ht,rfl⟩⟩,hzs⟩⟩ := mem_iUnion.mp hz
      exact ⟨⟨hzA,hA hzA,Or.inr (mem_iUnion.mpr ⟨j,⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩)⟩,hzs⟩
  have hj : (univ : Set (Fin S.count)).PairwiseDisjoint T := by
    intro j _ k _ hjk
    exact (S.meetOnlyAtEndpoints hjk).mono (fun _ hz => hz.1.2) (fun _ hz => by
      obtain ⟨t,ht,rfl⟩ := hz.1.2
      exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
  unfold CrackSystem.patchSectionCount
  rw [he,←ENNReal.tsum_set_one,ENNReal.tsum_biUnion (f := fun _ : Plane => 1) hj]
  simp only [ENNReal.tsum_set_one, Arc.patchSectionCount, T]

/-- Coordinate coarea for the exact planar cut of an arbitrary admissible
finite-arc system. The weight can select heights or positions in a strip;
only the finitely many projected vertices are discarded. -/
theorem CrackSystem.patch_coarea (S : CrackSystem) {A : Set Plane} (hA : MeasurableSet A)
    (hAsq : A ⊆ unitSquare) (i : Fin 2) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (S.patchSectionCount A i) volume ∧
    (∫⁻ s, w s * S.patchSectionCount A i s) =
      ∑' j, ∫⁻ t in (S.arc j).patchParameters A,
        ENNReal.ofReal |coordCLM i (deriv (S.arc j).map t)| * w (coordCLM i ((S.arc j).map t)) := by
  have hm (j : Fin S.count) := ((S.arc j).patch_coarea hA i w hw).1
  have he := S.patchSectionCount_eq_sum hAsq i
  refine ⟨(AEMeasurable.ennreal_tsum hm).congr he.symm,?_⟩
  calc
    _ = ∫⁻ s, ∑' j, w s * (S.arc j).patchSectionCount A i s := by
      apply lintegral_congr_ae
      filter_upwards [he] with s hs
      rw [hs, ENNReal.tsum_mul_left]
    _ = _ := by
      rw [lintegral_tsum (fun j => hw.aemeasurable.mul (hm j))]
      exact tsum_congr fun j => ((S.arc j).patch_coarea hA i w hw).2

#print axioms Arc.patch_coarea
#print axioms CrackSystem.patch_coarea

end
end MumfordShah
