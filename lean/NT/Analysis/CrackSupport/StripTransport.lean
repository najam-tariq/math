import NT.Analysis.CrackSupport.PlanarCoordinates
import NT.Analysis.CrackSupport.FiniteCutVariation
import NT.Analysis.CrackSupport.CrackFiniteSlices
import NT.Analysis.CrackSupport.CrackProjectionBound
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

/-- The physical vertical strip over an arbitrary horizontal test set. -/
def stripRegion (J : Set ℝ) : Set Plane := planeRect J (Ioo 0 1)

theorem stripRegion_measurable {J : Set ℝ} (hJ : MeasurableSet J) : MeasurableSet (stripRegion J) :=
  planeRect_measurable hJ measurableSet_Ioo

theorem stripRegion_subset_square {J : Set ℝ} (hJ : J ⊆ Ioo 0 1) : stripRegion J ⊆ unitSquare :=
  fun _ h => ⟨hJ h.1, h.2⟩

/-- A physical rectangle's integral is the iterated integral in its actual
Cartesian coordinates and normalized Lebesgue measures. -/
theorem rectangle_lintegral {J K : Set ℝ} (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in planeRect J K, F z) = ∫⁻ x in J, ∫⁻ y in K, F (point x y) := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict K
  calc
    _ = ∫⁻ t : ℝ × ℝ, F (pointEquiv t) ∂μ.prod ν :=
      ((pointEquiv_volume_restrict hJ hK).lintegral_comp_emb pointEquiv.measurableEmbedding F).symm
    _ = _ := lintegral_prod _ (hF.comp pointEquiv.measurable).aemeasurable

/-- Vertical derivative contribution to transport, with the actual crack mask. -/
def AdmissiblePair.stripVerticalL1 (P : AdmissiblePair) (J : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ z in stripRegion J, ENNReal.ofReal |P.verticalDerivative z|

private theorem section_abscissa_ae_off {S : CrackSystem} {y : ℝ}
    (h : (S.cut ∩ (coordCLM 1) ⁻¹' {y}).Finite) (ν : Measure ℝ) [NoAtoms ν] :
    ∀ᵐ x ∂ν, point x y ∉ S.cut := by
  have hfin := (h.image (coordCLM 0)).countable.ae_notMem ν
  filter_upwards [hfin] with x hx
  intro hcut
  exact hx ⟨point x y,⟨hcut,rfl⟩,rfl⟩

/-- The literal one-line variation inequality, before Fubini. The cardinality
is the number of geometric crossings of that vertical line with the cut. -/
theorem AdmissiblePair.vertical_line_transport (P : AdmissiblePair) {J : Set ℝ} {x y₀ y₁ M : ℝ}
    (hJsq : J ⊆ Ioo 0 1) (hx : x ∈ J) (hM : 0 ≤ M)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (h₀ : y₀ ∈ Ioo 0 1) (h₁ : y₁ ∈ Ioo 0 1) (hle : y₀ ≤ y₁)
    (hn₀ : point x y₀ ∉ P.cracks.cut) (hn₁ : point x y₁ ∉ P.cracks.cut)
    (hfin : (P.cracks.cut ∩ (coordCLM 0) ⁻¹' {x}).Finite)
    (hI : IntegrableOn (fun y => P.verticalDerivative (point x y)) (Ioo 0 1) volume) :
    ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)| ≤
      (∫⁻ y in Ioo (0:ℝ) 1, ENNReal.ofReal |P.verticalDerivative (point x y)|) +
        ENNReal.ofReal (2*M) * P.cracks.patchSectionCount (stripRegion J) 0 x := by
  classical
  let T : Set ℝ := {y | y ∈ Ioo y₀ y₁ ∧ point x y ∈ P.cracks.cut}
  have htfin : T.Finite := (hfin.image (coordCLM 1)).subset fun t ht => ⟨point x t,⟨ht.2,rfl⟩,rfl⟩
  let K := htfin.toFinset
  have hK : (↑K : Set ℝ) ⊆ Ioo y₀ y₁ := fun t ht => (htfin.mem_toFinset.mp ht).1
  have hsub : Icc y₀ y₁ ⊆ Ioo (0:ℝ) 1 := fun _ hy => ⟨h₀.1.trans_le hy.1, hy.2.trans_lt h₁.2⟩
  have hoff (t : ℝ) (ht : t ∈ Icc y₀ y₁) (hnot : t ∉ K) : point x t ∉ P.cracks.cut := by
    intro hcut
    have ht₀ : y₀ < t := lt_of_le_of_ne ht.1 (fun he => hn₀ (he ▸ hcut))
    have ht₁ : t < y₁ := lt_of_le_of_ne ht.2 (fun he => hn₁ (he ▸ hcut))
    exact hnot (htfin.mem_toFinset.mpr ⟨⟨ht₀,ht₁⟩,hcut⟩)
  let g (t : ℝ) := P.verticalDerivative (point x t)
  have hIg : IntegrableOn g (Icc y₀ y₁) volume := hI.mono_set hsub
  have hV := bounded_fit_variation (f := fun t => P.fit (point x t)) (g := g) K hle hK
    (fun t ht hn => P.vertical_fit_hasDerivAt ⟨⟨hJsq hx,hsub ht⟩,hoff t ht hn⟩)
    (fun t ht hn => hB (point x t) ⟨⟨hx,hsub ht⟩,hoff t ht hn⟩) hIg
  have hcard : (K.card : ℝ≥0∞) ≤ P.cracks.patchSectionCount (stripRegion J) 0 x := by
    let F := ((stripRegion J ∩ P.cracks.cut) ∩ (coordCLM 0) ⁻¹' {x})
    have him : point x '' (↑K : Set ℝ) ⊆ F := by
      rintro z ⟨t,ht,rfl⟩
      have h := htfin.mem_toFinset.mp ht
      exact ⟨⟨⟨hx,hsub (Ioo_subset_Icc_self h.1)⟩,h.2⟩,rfl⟩
    have hinj : Function.Injective (point x) := by
      intro a b he
      exact congrArg (fun z => coordCLM 1 z) he
    have he := Set.encard_mono him
    rw [hinj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard] at he
    change (K.card : ℝ≥0∞) ≤ (F.encard : ℝ≥0∞)
    exact_mod_cast he
  calc
    _ ≤ ENNReal.ofReal ((∫ t in Icc y₀ y₁, |g t|) + 2*M*(K.card : ℝ)) := ENNReal.ofReal_le_ofReal hV
    _ = (∫⁻ t in Icc y₀ y₁, ENNReal.ofReal |g t|) + ENNReal.ofReal (2*M)*(K.card : ℝ≥0∞) := by
      have hn : 0 ≤ ∫ t in Icc y₀ y₁, |g t| := integral_nonneg (fun _ => abs_nonneg _)
      rw [ENNReal.ofReal_add hn (by positivity), ofReal_integral_eq_lintegral_ofReal hIg.abs
        (Eventually.of_forall fun _ => abs_nonneg _), ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M), ENNReal.ofReal_natCast]
    _ ≤ _ := add_le_add (lintegral_mono_set hsub) (mul_le_mul_right hcard _)

set_option maxHeartbeats 600000 in
/-- Equation (3)'s first inequality, on the actual bounded planar fit.
The two compared heights may be any regular horizontal sections. Integrate
the actual one-line estimates against the Euclidean product measure. -/
theorem AdmissiblePair.strip_transport_of_integrable (P : AdmissiblePair) {J : Set ℝ} {y₀ y₁ M : ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) (hM : 0 ≤ M)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (hI : IntegrableOn P.verticalDerivative (stripRegion J) volume)
    (h₀ : y₀ ∈ Ioo 0 1) (h₁ : y₁ ∈ Ioo 0 1) (hle : y₀ ≤ y₁)
    (hf₀ : (P.cracks.cut ∩ (coordCLM 1) ⁻¹' {y₀}).Finite)
    (hf₁ : (P.cracks.cut ∩ (coordCLM 1) ⁻¹' {y₁}).Finite) :
    (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|) ≤
      P.stripVerticalL1 J + ENNReal.ofReal (2*M) * ∫⁻ x, P.cracks.patchSectionCount (stripRegion J) 0 x := by
  let μ := (volume : Measure ℝ).restrict J
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let D := P.verticalDerivative
  have hprod : Integrable (D ∘ pointEquiv) (μ.prod ν) :=
    (pointEquiv_volume_restrict hJ measurableSet_Ioo).integrable_comp_of_integrable hI
  have hIa : ∀ᵐ x ∂μ, IntegrableOn (fun y => D (point x y)) (Ioo 0 1) volume := hprod.prod_right_ae
  have hFa : ∀ᵐ x ∂μ, (P.cracks.cut ∩ (coordCLM 0) ⁻¹' {x}).Finite :=
    ae_restrict_of_ae (P.cracks.ae_finite_sections 0)
  have hxy : ∀ᵐ x ∂μ, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)| ≤
      (∫⁻ y in Ioo (0:ℝ) 1, ENNReal.ofReal |D (point x y)|) +
        ENNReal.ofReal (2*M) * P.cracks.patchSectionCount (stripRegion J) 0 x := by
    filter_upwards [ae_restrict_mem hJ,hIa,hFa,section_abscissa_ae_off hf₀ μ,section_abscissa_ae_off hf₁ μ]
      with x hx hIx hFx hnx₀ hnx₁
    exact P.vertical_line_transport hJsq hx hM hB h₀ h₁ hle hnx₀ hnx₁ hFx hIx
  have hmeas : Measurable (fun z => ENNReal.ofReal |D z|) := P.verticalDerivative_measurable.abs.ennreal_ofReal
  have hF : Measurable (Function.uncurry (fun x y => ENNReal.ofReal |D (point x y)|)) :=
    hmeas.comp pointEquiv.measurable
  have hm : AEMeasurable (fun x : ℝ => ∫⁻ y in Ioo (0:ℝ) 1, ENNReal.ofReal |D (point x y)|) μ :=
    (hF.lintegral_prod_right (ν := ν)).aemeasurable
  calc
    _ ≤ ∫⁻ x in J, (∫⁻ y in Ioo (0:ℝ) 1, ENNReal.ofReal |D (point x y)|) +
        ENNReal.ofReal (2*M) * P.cracks.patchSectionCount (stripRegion J) 0 x := lintegral_mono_ae hxy
    _ = P.stripVerticalL1 J + ENNReal.ofReal (2*M) * ∫⁻ x in J, P.cracks.patchSectionCount (stripRegion J) 0 x := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← rectangle_lintegral hJ measurableSet_Ioo _ hmeas]
      rfl
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_right
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ := (volume : Measure ℝ))
        (f := P.cracks.patchSectionCount (stripRegion J) 0) (subset_univ J))

/-- Slice transport for almost every pair of physical heights, expressed
using the actual Hausdorff length and projected tilt of the cut. -/
theorem AdmissiblePair.strip_transport_ae (P : AdmissiblePair) {J : Set ℝ} {M r : ℝ}
    (hJ : MeasurableSet J) (hJsq : J ⊆ Ioo 0 1) (hM : 0 ≤ M) (hr : 0 < r)
    (hB : ∀ z ∈ stripRegion J \ P.cracks.cut, |P.fit z| ≤ M)
    (hI : IntegrableOn P.verticalDerivative (stripRegion J) volume) :
    ∀ᵐ y₀ ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ y₁ ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|) ≤
        P.stripVerticalL1 J + ENNReal.ofReal (2*M) *
          (ENNReal.ofReal r * μH[1] (stripRegion J ∩ P.cracks.cut) +
            ENNReal.ofReal (1/(2*r)) * P.cracks.patchTilt (stripRegion J) 1) := by
  have hG : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) 1), y ∈ Ioo (0:ℝ) 1 ∧
    (P.cracks.cut ∩ (coordCLM 1) ⁻¹' {y}).Finite :=
    (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (P.cracks.ae_finite_sections 1))
  filter_upwards [hG] with y₀ hy₀
  filter_upwards [hG] with y₁ hy₁
  have h : (∫⁻ x in J, ENNReal.ofReal |P.fit (point x y₁) - P.fit (point x y₀)|) ≤
      P.stripVerticalL1 J + ENNReal.ofReal (2*M) * ∫⁻ x, P.cracks.patchSectionCount (stripRegion J) 0 x := by
    rcases le_total y₀ y₁ with h|h
    · exact P.strip_transport_of_integrable hJ hJsq hM hB hI hy₀.1 hy₁.1 h hy₀.2 hy₁.2
    · simpa only [abs_sub_comm] using
        P.strip_transport_of_integrable hJ hJsq hM hB hI hy₁.1 hy₀.1 h hy₁.2 hy₀.2
  exact h.trans (add_le_add le_rfl (mul_le_mul_right
    (P.cracks.patch_horizontal_projection_bound (stripRegion_measurable hJ) (stripRegion_subset_square hJsq) hr) _))

#print axioms AdmissiblePair.vertical_line_transport
#print axioms AdmissiblePair.strip_transport_of_integrable
#print axioms AdmissiblePair.strip_transport_ae

end
end MumfordShah
