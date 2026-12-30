import NT.Analysis.CrackSupport.ArcLengthGlobal

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

private theorem Arc.image_patchParameters (γ : Arc) (A : Set Plane) :
    γ.map '' γ.patchParameters A = A ∩ γ.map '' Ioo 0 1 := by
  ext z
  constructor
  · rintro ⟨t,⟨ht,hA⟩,rfl⟩
    exact ⟨hA,⟨t,ht,rfl⟩⟩
  · rintro ⟨hA,t,ht,rfl⟩
    exact ⟨t,⟨ht,hA⟩,rfl⟩

/-- The original Euclidean Hausdorff length of a Borel patch of the actual
finite cut is the sum of its integrated arc speeds. Isolated points and
endpoints are null for this measure. -/
theorem CrackSystem.patch_hausdorff_length (S : CrackSystem) {A : Set Plane} (hA : MeasurableSet A)
    (hAsq : A ⊆ unitSquare) :
    μH[1] (A ∩ S.cut) = ∑' j, ∫⁻ t in (S.arc j).patchParameters A, (S.arc j).speed t := by
  letI : NoAtoms (μH[1] : Measure Plane) := Measure.noAtoms_hausdorff Plane zero_lt_one
  let T (j : Fin S.count) := A ∩ (S.arc j).map '' Ioo 0 1
  have hV : ∀ᵐ z ∂(μH[1] : Measure Plane), z ∉ S.vertices := S.vertices_finite.countable.ae_notMem _
  let Q : Set Plane := A ∩ S.cut
  have he : Q =ᵐ[(μH[1] : Measure Plane)] (⋃ j, T j) := by
    filter_upwards [hV] with z hzv
    apply propext

    change z ∈ A ∩ S.cut ↔ z ∈ ⋃ j, T j
    constructor
    · rintro ⟨hAz,hSq,hcut⟩
      rcases hcut with hi|hj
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
        exact mem_iUnion.mpr ⟨j,hAz,⟨t,hti,rfl⟩⟩
    · intro hz
      obtain ⟨j,hAz,t,ht,rfl⟩ := mem_iUnion.mp hz
      exact ⟨hAz,hAsq hAz,Or.inr (mem_iUnion.mpr ⟨j,⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩)⟩
  have hm (j : Fin S.count) : MeasurableSet (T j) := by
    apply hA.inter
    exact measurableSet_Ioo.image_of_continuousOn_injOn
      ((S.arc j).continuous.mono Ioo_subset_Icc_self) ((S.arc j).injective.mono Ioo_subset_Icc_self)
  have hd : Pairwise (Disjoint on T) := by
    intro j k hjk
    exact (S.meetOnlyAtEndpoints hjk).mono inter_subset_right (fun z hz => by
      obtain ⟨t,ht,rfl⟩ := hz.2
      exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
  change μH[1] Q = _
  rw [measure_congr he,measure_iUnion hd hm]
  apply tsum_congr
  intro j
  change μH[1] (A ∩ (S.arc j).map '' Ioo 0 1) = _
  rw [←(S.arc j).image_patchParameters A]
  exact (S.arc j).hausdorff_length ((S.arc j).patchParameters_measurable hA) inter_subset_left

theorem coord_abs_le_norm (i : Fin 2) (z : Plane) : |coordCLM i z| ≤ ‖z‖ := by
  change ‖WithLp.ofLp z i‖ ≤ ‖z‖
  exact PiLp.norm_apply_le z i

/-- Parameter form of the arclength-weighted deficit `1 - |τᵢ|`.
Nonzero speed on the arc interior makes it exactly the unit-tangent
expression when multiplied by arclength. -/
def Arc.projectionLoss (γ : Arc) (i : Fin 2) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖deriv γ.map t‖ - |coordCLM i (deriv γ.map t)|)

def CrackSystem.patchTilt (S : CrackSystem) (A : Set Plane) (i : Fin 2) : ℝ≥0∞ :=
  ∑' j, ∫⁻ t in (S.arc j).patchParameters A, (S.arc j).projectionLoss i t

private theorem Arc.aemeasurable_projected_speed (γ : Arc) {A : Set Plane} (hA : MeasurableSet A) (i : Fin 2) :
    AEMeasurable (fun t => ENNReal.ofReal |coordCLM i (deriv γ.map t)|) (volume.restrict (γ.patchParameters A)) := by
  classical
  let D : Set ℝ := Ioo 0 1
  let g := D.piecewise (deriv γ.map) (fun _ => (0 : Plane))
  have hg : Measurable g := ((γ.smoothInterior.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).measurable_piecewise
    continuousOn_const measurableSet_Ioo
  have hM : Measurable (fun t => ENNReal.ofReal |coordCLM i (g t)|) :=
    ((coordCLM i).continuous.measurable.comp hg).abs.ennreal_ofReal
  apply hM.aemeasurable.congr
  filter_upwards [ae_restrict_mem (γ.patchParameters_measurable hA)] with t ht
  have h : g t = deriv γ.map t := by simp [g,show t ∈ D from ht.1]
  rw [h]

private theorem Arc.patch_integral_speed_split (γ : Arc) {A : Set Plane} (hA : MeasurableSet A) (i : Fin 2) :
    (∫⁻ t in γ.patchParameters A, γ.speed t) =
      (∫⁻ t in γ.patchParameters A, ENNReal.ofReal |coordCLM i (deriv γ.map t)|) +
      ∫⁻ t in γ.patchParameters A, γ.projectionLoss i t := by
  have he (t : ℝ) : γ.speed t = ENNReal.ofReal |coordCLM i (deriv γ.map t)| + γ.projectionLoss i t := by
    unfold Arc.speed Arc.projectionLoss
    rw [←ENNReal.ofReal_add (abs_nonneg _) (sub_nonneg.mpr (coord_abs_le_norm i _)),add_sub_cancel]
  simp_rw [he]
  exact lintegral_add_left' (γ.aemeasurable_projected_speed hA i) _

/-- The crack term of the planar slicing identity: exact length is the
horizontal-section count plus tilt for `i = 1`, and the corresponding
vertical-section statement holds for `i = 0`. No rectifiability or
coarea hypothesis is imposed on the planar competitor beyond its arcs. -/
theorem CrackSystem.patch_length_coarea_split (S : CrackSystem) {A : Set Plane} (hA : MeasurableSet A)
    (hAsq : A ⊆ unitSquare) (i : Fin 2) :
    μH[1] (A ∩ S.cut) = (∫⁻ s, S.patchSectionCount A i s) + S.patchTilt A i := by
  have hc := (S.patch_coarea hA hAsq i (fun _ => 1) measurable_const).2
  simp only [one_mul,mul_one] at hc
  rw [S.patch_hausdorff_length hA hAsq, hc]
  simp_rw [Arc.patch_integral_speed_split _ hA i]
  rw [ENNReal.tsum_add]
  rfl

/-- The pointwise two-coordinate bound underlying the transport estimate:
the square of the horizontal component is bounded by twice the speed
times the vertical tilt deficit. -/
theorem horizontal_sq_le_vertical_deficit (z : Plane) :
    |coordCLM 0 z|^2 ≤ 2*‖z‖*(‖z‖-|coordCLM 1 z|) := by
  have he : ‖z‖^2 = |coordCLM 0 z|^2 + |coordCLM 1 z|^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, coordCLM_apply]
  nlinarith only [he, sq_nonneg (‖z‖-|coordCLM 1 z|)]

#print axioms CrackSystem.patch_hausdorff_length
#print axioms CrackSystem.patch_length_coarea_split
#print axioms horizontal_sq_le_vertical_deficit

end
end MumfordShah
