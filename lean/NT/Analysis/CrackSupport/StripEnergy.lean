import NT.Analysis.CrackSupport.StripTransport

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

/-- The same planar Mumford–Shah integral, restricted to the physical strip.
The trial fit, datum and Euclidean Hausdorff cut cost are unchanged. -/
def AdmissiblePair.stripEnergy (P : AdmissiblePair) (J : Set ℝ) (μ ν : ℝ) (g : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ z in stripRegion J \ P.cracks.cut,
    ENNReal.ofReal (dirichletDensity P.fit z + μ^2*(P.fit z-g z)^2)) +
    ENNReal.ofReal ν * μH[1] (stripRegion J ∩ P.cracks.cut)

def AdmissiblePair.stripVerticalL2 (P : AdmissiblePair) (J : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ z in stripRegion J, ENNReal.ofReal ((P.verticalDerivative z)^2)

/-- The fit on the intact open set, extended measurably by zero. The
fidelity term below uses the same mask as the original planar integrand. -/
def AdmissiblePair.maskedFit (P : AdmissiblePair) : Plane → ℝ := by
  classical
  exact (unitSquare \ P.cracks.cut).piecewise P.fit (fun _ => 0)

private theorem AdmissiblePair.maskedFit_measurable (P : AdmissiblePair) : Measurable P.maskedFit := by
  classical
  exact P.differentiable.continuousOn.measurable_piecewise continuousOn_const P.isOpen_intact.measurableSet

theorem AdmissiblePair.maskedFit_eq (P : AdmissiblePair) {z : Plane}
    (hz : z ∈ unitSquare \ P.cracks.cut) : P.maskedFit z = P.fit z := by
  simp [AdmissiblePair.maskedFit, hz]

/-- Horizontal derivative and fidelity, with zero cost off the intact domain. -/
def AdmissiblePair.horizontalBulk (P : AdmissiblePair) (μ : ℝ) (g : Plane → ℝ) : Plane → ℝ≥0∞ :=
  fun z => ENNReal.ofReal ((P.horizontalDerivative z)^2) +
    (unitSquare \ P.cracks.cut).indicator (fun w => ENNReal.ofReal (μ^2*(P.maskedFit w-g w)^2)) z

theorem AdmissiblePair.horizontalBulk_measurable (P : AdmissiblePair) (μ : ℝ) {g : Plane → ℝ}
    (hg : Measurable g) : Measurable (P.horizontalBulk μ g) :=
  (P.horizontalDerivative_measurable.pow_const _).ennreal_ofReal.add
    ((measurable_const.mul ((P.maskedFit_measurable.sub hg).pow_const _)).ennreal_ofReal.indicator
      P.isOpen_intact.measurableSet)

/-- The two bulk terms split exactly in the actual planar volume measure. -/
theorem AdmissiblePair.strip_bulk_split (P : AdmissiblePair) {J : Set ℝ}
    (hJsq : J ⊆ Ioo 0 1) (μ : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    (∫⁻ z in stripRegion J \ P.cracks.cut, ENNReal.ofReal (dirichletDensity P.fit z + μ^2*(P.fit z-g z)^2)) =
      (∫⁻ z in stripRegion J, P.horizontalBulk μ g z) + P.stripVerticalL2 J := by
  let D : Set Plane := unitSquare \ P.cracks.cut
  have hD : MeasurableSet D := P.isOpen_intact.measurableSet
  have hEq : stripRegion J \ P.cracks.cut = D ∩ stripRegion J := by
    ext z
    change (z ∈ stripRegion J ∧ z ∉ P.cracks.cut) ↔ ((z ∈ unitSquare ∧ z ∉ P.cracks.cut) ∧ z ∈ stripRegion J)
    exact ⟨fun h => ⟨⟨stripRegion_subset_square hJsq h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  unfold AdmissiblePair.stripVerticalL2
  rw [hEq, ← Measure.restrict_restrict hD, ← lintegral_indicator hD,
    ← lintegral_add_left (P.horizontalBulk_measurable μ hg)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ D
  · have hgrad : dirichletDensity P.fit z = (P.horizontalDerivative z)^2 + (P.verticalDerivative z)^2 := by
      obtain ⟨⟨x,y⟩,rfl⟩ := pointEquiv.surjective z
      exact P.dirichletDensity_eq_components hz
    have hz' : z ∈ unitSquare \ P.cracks.cut := hz
    simp only [indicator_of_mem hz, hgrad, AdmissiblePair.horizontalBulk, indicator_of_mem hz', P.maskedFit_eq hz']
    rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)]
    congr 1
    ring
  · have hz' : z ∉ unitSquare \ P.cracks.cut := hz
    simp only [AdmissiblePair.horizontalBulk, AdmissiblePair.horizontalDerivative,
      AdmissiblePair.verticalDerivative, indicator_of_notMem hz, indicator_of_notMem hz',
      zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, add_zero]

theorem rectangle_lintegral_reverse {J K : Set ℝ} (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in planeRect J K, F z) = ∫⁻ y in K, ∫⁻ x in J, F (point x y) := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict K
  calc
    _ = ∫⁻ t : ℝ × ℝ, F (pointEquiv t) ∂μ.prod ν :=
      ((pointEquiv_volume_restrict hJ hK).lintegral_comp_emb pointEquiv.measurableEmbedding F).symm
    _ = _ := lintegral_prod_symm _ (hF.comp pointEquiv.measurable).aemeasurable

/-- The actual horizontal slice energy counts each geometric intersection
once. This definition alone does not impose the auxiliary twist condition. -/
def AdmissiblePair.horizontalSliceEnergy (P : AdmissiblePair) (J : Set ℝ)
    (μ ν : ℝ) (g : Plane → ℝ) (y : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in J, P.horizontalBulk μ g (point x y)) + ENNReal.ofReal ν * P.cracks.patchSectionCount (stripRegion J) 1 y

private theorem strip_count_zero_off_height (S : CrackSystem) (J : Set ℝ) {y : ℝ}
    (hy : y ∉ Ioo (0:ℝ) 1) : S.patchSectionCount (stripRegion J) 1 y = 0 := by
  have he : ((stripRegion J ∩ S.cut) ∩ (coordCLM 1) ⁻¹' {y}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨h,_⟩,hz⟩
    have hei : coordCLM 1 z = y := mem_singleton_iff.mp hz
    exact hy (hei ▸ h.2)
  simp only [CrackSystem.patchSectionCount,he,Set.encard_empty,ENat.toENNReal_zero]

/-- Exact strip slicing of the original energy: horizontal energies, the
vertical Dirichlet term, and the arclength-weighted tilt. This is Eq. (2)
before the separate one-dimensional comparison to the reference infimum. -/
theorem AdmissiblePair.stripEnergy_split (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) (μ ν : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    P.stripEnergy J μ ν g =
      (∫⁻ y in Ioo (0:ℝ) 1, P.horizontalSliceEnergy J μ ν g y) +
        P.stripVerticalL2 J + ENNReal.ofReal ν * P.cracks.patchTilt (stripRegion J) 1 := by
  have hc := P.cracks.patch_length_coarea_split (stripRegion_measurable hJ)
    (stripRegion_subset_square hJsq) (1 : Fin 2)
  have hcount : (∫⁻ y, P.cracks.patchSectionCount (stripRegion J) 1 y) =
      ∫⁻ y in Ioo (0:ℝ) 1, P.cracks.patchSectionCount (stripRegion J) 1 y := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, strip_count_zero_off_height P.cracks J hy]
  have hm : Measurable (fun y : ℝ => ∫⁻ x in J, P.horizontalBulk μ g (point x y)) := by
    have hF : Measurable (Function.uncurry (fun y x => P.horizontalBulk μ g (point x y))) :=
      (P.horizontalBulk_measurable μ hg).comp (pointEquiv.measurable.comp measurable_swap)
    exact hF.lintegral_prod_right (ν := (volume : Measure ℝ).restrict J)
  have hb : (∫⁻ z in stripRegion J, P.horizontalBulk μ g z) =
      ∫⁻ y in Ioo (0:ℝ) 1, ∫⁻ x in J, P.horizontalBulk μ g (point x y) :=
    rectangle_lintegral_reverse hJ (K := Ioo (0:ℝ) 1) measurableSet_Ioo _ (P.horizontalBulk_measurable μ hg)
  rw [AdmissiblePair.stripEnergy, P.strip_bulk_split hJsq μ hg, hc, hcount, mul_add,hb]
  unfold AdmissiblePair.horizontalSliceEnergy
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (show ∀ a b c d : ℝ≥0∞, (a+b)+(c+d)=(a+c+b)+d by
    intro a b c d
    simp only [add_assoc]
    rw [add_left_comm b c d]) _ _ _ _

theorem AdmissiblePair.stripVerticalL2_le_energy (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) (μ ν : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    P.stripVerticalL2 J ≤ P.stripEnergy J μ ν g := by
  rw [P.stripEnergy_split hJ hJsq μ ν hg]
  exact le_add_self.trans le_self_add

theorem volume_strip_le_one {J : Set ℝ} (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) :
    volume (stripRegion J) ≤ 1 := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (J ×ˢ Ioo (0:ℝ) 1) = volume (stripRegion J) := by
    rw [← preimage_pointEquiv_planeRect J (Ioo (0:ℝ) 1)]
    exact pointEquiv_volume.measure_preimage (stripRegion_measurable hJ).nullMeasurableSet
  have hy : (volume : Measure ℝ) (Ioo 0 1) = 1 := by simp [Real.volume_Ioo]
  rw [← h, Measure.prod_prod, hy, mul_one]
  exact (measure_mono hJsq).trans_eq hy

/-- Finite strip energy supplies the integrability needed by the actual
transport estimate, without any assumption about traces on the cracks. -/
theorem AdmissiblePair.strip_vertical_integrable (P : AdmissiblePair) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) {μ ν : ℝ} {g : Plane → ℝ} (hg : Measurable g)
    (hfin : P.stripEnergy J μ ν g < ⊤) :
    IntegrableOn P.verticalDerivative (stripRegion J) volume := by
  have hk : P.stripVerticalL2 J < ⊤ := (P.stripVerticalL2_le_energy hJ hJsq μ ν hg).trans_lt hfin
  refine ⟨P.verticalDerivative_measurable.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  have h : P.stripVerticalL1 J ≤ 1 + P.stripVerticalL2 J := by
    unfold AdmissiblePair.stripVerticalL1 AdmissiblePair.stripVerticalL2
    calc
      _ ≤ ∫⁻ z in stripRegion J, 1 + ENNReal.ofReal ((P.verticalDerivative z)^2) := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal |P.verticalDerivative z| ≤ 1 + ENNReal.ofReal ((P.verticalDerivative z)^2)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [sq_nonneg (|P.verticalDerivative z| - 1), sq_abs (P.verticalDerivative z)]
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
        exact add_le_add (volume_strip_le_one hJ hJsq) le_rfl
  exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hk⟩)

#print axioms AdmissiblePair.stripEnergy_split
#print axioms AdmissiblePair.strip_vertical_integrable

end
end MumfordShah
