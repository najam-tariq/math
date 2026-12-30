import NT.Analysis.CrackSupport.CollarBulkComparison

open Set Filter MeasureTheory
open scoped Interval ENNReal

namespace MumfordShah
noncomputable section

private theorem bulk_ofReal_ae_on_intact {P : AdmissiblePair} {μ a b y : ℝ} {g : Plane → ℝ}
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut) :
    (fun x => P.maskedBulk μ g (point x y)) =ᵐ[volume.restrict (Ioo a b)]
      fun x => ENNReal.ofReal (P.originalBulkDensity μ g (point x y)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact P.maskedBulk_eq_intact μ g (hi x (Ioo_subset_Icc_self hx))

private theorem bulkReal_aesm_on_intact {P : AdmissiblePair} {μ a b y : ℝ} {g : Plane → ℝ}
    (hg : Measurable g)
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut) :
    AEStronglyMeasurable (fun x => P.originalBulkDensity μ g (point x y))
      (volume.restrict (Ioo a b)) := by
  have hpoint : Measurable (fun x : ℝ => point x y) :=
    pointEquiv.measurable.comp (measurable_id.prodMk measurable_const)
  have h := (P.maskedBulk_measurable μ hg).comp hpoint
  apply h.ennreal_toReal.aestronglyMeasurable.congr
  filter_upwards [bulk_ofReal_ae_on_intact (μ := μ) (g := g) hi] with x hx
  change (P.maskedBulk μ g (point x y)).toReal = _
  rw [hx,ENNReal.toReal_ofReal (P.originalBulkDensity_nonneg μ g _)]

private theorem bulkReal_of_finite {P : AdmissiblePair} {μ a b y : ℝ} {g : Plane → ℝ}
    (hab : a≤b) (hg : Measurable g)
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut)
    (hfin : (∫⁻ x in Ioo a b, P.maskedBulk μ g (point x y)) ≠ ∞) :
    IntervalIntegrable (fun x => P.originalBulkDensity μ g (point x y)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine (lintegral_ofReal_ne_top_iff_integrable (bulkReal_aesm_on_intact (μ := μ) hg hi)
    (Eventually.of_forall fun _ => P.originalBulkDensity_nonneg μ g _)).mp ?_
  rwa [← lintegral_congr_ae (bulk_ofReal_ae_on_intact (μ := μ) (g := g) hi)]

private theorem bulkReal_lintegral {P : AdmissiblePair} {μ a b y : ℝ} {g : Plane → ℝ}
    (hab : a≤b) (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut)
    (hInt : IntervalIntegrable (fun x => P.originalBulkDensity μ g (point x y)) volume a b) :
    (∫⁻ x in Ioo a b, P.maskedBulk μ g (point x y)) =
      ENNReal.ofReal (∫ x in a..b, P.originalBulkDensity μ g (point x y)) := by
  rw [lintegral_congr_ae (bulk_ofReal_ae_on_intact (μ := μ) (g := g) hi),
    intervalIntegral.integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hInt)
    (Eventually.of_forall fun _ => P.originalBulkDensity_nonneg μ g _)).symm

/-- The signed horizontal flux is integrable even when the original
planar fit has no continuous derivative. The unsigned energy supplies
the integrable horizontal derivative. -/
theorem AdmissiblePair.collarFlux_integrable (P : AdmissiblePair) (j : ℕ)
    {a b y : ℝ} (hab : a≤b)
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut)
    (hI : IntervalIntegrable (fun x => P.horizontalDerivative (point x y)) volume a b) :
    IntervalIntegrable (P.collarFlux j y) volume a b := by
  have hF : ContinuousOn (fun x => P.fit (point x y)) (Icc a b) :=
    fun x hx => (P.horizontal_fit_hasDerivAt (hi x hx)).continuousAt.continuousWithinAt
  have hχ : Continuous (siteMultiplier j) :=
    continuous_iff_continuousAt.mpr fun x => (siteMultiplier_hasDerivAt j x).continuousAt
  have h₁ := ((siteMultiplierSlope_continuous j).continuousOn.mul
    (hF.sub baseDatum_continuous_refit.continuousOn)).intervalIntegrable_of_Icc (μ := volume) hab
  have h₂ := (hI.sub (slope_continuous.intervalIntegrable a b)).continuousOn_mul
    ((hχ.sub (continuous_const (y := (1:ℝ)))).continuousOn)
  refine intervalIntegrable_congr_open_real hab ?_ (h₁.add h₂)
  intro x hx
  change siteMultiplierSlope j x*(P.fit (point x y)-baseDatum x) +
    (siteMultiplier j x-1)*(P.horizontalDerivative (point x y)-slope x) = P.collarFlux j y x
  rw [AdmissiblePair.collarFlux,P.siteCutoff_horizontal j (hi x (Ioo_subset_Icc_self hx))]
  ring

theorem AdmissiblePair.collarFlux_boundary (P : AdmissiblePair) (j : ℕ)
    {a b y : ℝ} (hab : a≤b)
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut)
    (hI : IntervalIntegrable (P.collarFlux j y) volume a b) :
    (∫ x in a..b, P.collarFlux j y x)=P.collarDelta j y b-P.collarDelta j y a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (P.collarDelta_hasDerivAt j (hi x hx)).continuousAt.continuousWithinAt)
    (fun x hx => P.collarDelta_hasDerivAt j (hi x (Ioo_subset_Icc_self hx))) hI

/-- One horizontal interval's real energy accounting. The measures in
both equalities are the actual masked densities, with endpoints ignored
by volume. The signed affine contribution is retained at its endpoints. -/
structure CollarSliceAccount (P : AdmissiblePair) (j : ℕ) (C a b y : ℝ) (g : Plane → ℝ) where
  old : ℝ
  new : ℝ
  old_nonneg : 0≤old
  new_nonneg : 0≤new
  old_eq : (∫⁻ x in Ioo a b, P.maskedBulk (siteMu j) g (point x y)) = ENNReal.ofReal old
  new_eq : (∫⁻ x in Ioo a b, (P.siteCutoff j).maskedBulk (siteMu j) g (point x y)) = ENNReal.ofReal new
  bound : new ≤ old+siteCutoffError C j*(b-a)+(2*collarGrade j)*(P.collarDelta j y b-P.collarDelta j y a)

set_option maxHeartbeats 1100000 in
theorem AdmissiblePair.collar_slice_account (P : AdmissiblePair) (j : ℕ)
    {C : ℝ} (hC : 0≤C) (hC' : ∀ x : ℝ, |deriv yPatch.f x|≤C)
    {a b y : ℝ} (hab : a≤b)
    (hi : ∀ x ∈ Icc a b, point x y ∈ unitSquare \ P.cracks.cut)
    {right : Bool} (hCol : Icc a b ⊆ siteCollar j right)
    {g : Plane → ℝ} (hgM : Measurable g) (hg : ∀ x ∈ Icc a b, g (point x y)=baseDatum x)
    (hB : ∀ x ∈ Ioo a b, |P.fit (point x y)|≤5)
    (hFin : (∫⁻ x in Ioo a b, P.maskedBulk (siteMu j) g (point x y)) ≠ ∞) :
    Nonempty (CollarSliceAccount P j C a b y g) := by
  let μ := siteMu j
  let Q := P.siteCutoff j
  let F (x : ℝ) := P.originalBulkDensity μ g (point x y)
  let H (x : ℝ) := Q.originalBulkDensity μ g (point x y)
  let δ := siteCutoffError C j
  let s := 2*collarGrade j
  let W (x : ℝ) := s*P.collarFlux j y x
  have hδ : 0≤δ := siteCutoffError_nonneg C j
  have hOld : IntervalIntegrable F volume a b := bulkReal_of_finite hab hgM hi hFin
  have hgDir : (∫⁻ x in Ioo a b, ENNReal.ofReal ((P.horizontalDerivative (point x y))^2)) ≤
      ∫⁻ x in Ioo a b, P.maskedBulk μ g (point x y) := by
    apply lintegral_mono
    intro x
    unfold AdmissiblePair.maskedBulk AdmissiblePair.horizontalBulk
    exact le_self_add.trans le_self_add
  have hDirTop : (∫⁻ x in Icc a b, ENNReal.ofReal ((P.horizontalDerivative (point x y))^2)) ≠ ∞ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ne_top_of_le_ne_top hFin hgDir
  have hp := (P.horizontal_window_integrable hab (Subset.rfl : Icc a b ⊆ Icc a b) hDirTop).1
  have hFlux := P.collarFlux_integrable j hab hi hp
  have hW : IntervalIntegrable W volume a b := hFlux.const_mul s
  have hD : IntervalIntegrable (fun _ : ℝ => δ) volume a b := intervalIntegrable_const
  have hEstimate (x : ℝ) (hx : x ∈ Ioo a b) : H x ≤ F x+δ+W x :=
    P.siteCutoff_collar_pointwise j hC hC' (hCol (Ioo_subset_Icc_self hx))
      (hi x (Ioo_subset_Icc_self hx)) (hg x (Ioo_subset_Icc_self hx)) (hB x hx)
  have hQ (x : ℝ) (hx : x ∈ Icc a b) : point x y ∈ unitSquare \ Q.cracks.cut := hi x hx
  have hNew : IntervalIntegrable H volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hm := bulkReal_aesm_on_intact (μ := μ) hgM hQ
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp ((hOld.add hD).add hW)
    apply h.mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Q.originalBulkDensity_nonneg μ g (point x y))]
    exact hEstimate x hx
  have hFull : ∀ᵐ x ∂volume.restrict (Icc a b), H x ≤ F x+δ+W x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hEstimate
  have h := intervalIntegral.integral_mono_ae_restrict hab hNew ((hOld.add hD).add hW) hFull
  rw [intervalIntegral.integral_add (hOld.add hD) hW,intervalIntegral.integral_add hOld hD,
    intervalIntegral.integral_const,smul_eq_mul] at h
  have he : (∫ x in a..b, W x)=s*(P.collarDelta j y b-P.collarDelta j y a) := by
    dsimp only [W]
    rw [intervalIntegral.integral_const_mul,P.collarFlux_boundary j hab hi hFlux]
  rw [he,mul_comm (b-a) δ] at h
  refine ⟨⟨∫ x in a..b, F x, ∫ x in a..b, H x, ?_,?_,?_,?_,h⟩⟩
  · exact intervalIntegral.integral_nonneg_of_forall hab fun _ => P.originalBulkDensity_nonneg _ _ _
  · exact intervalIntegral.integral_nonneg_of_forall hab fun _ => Q.originalBulkDensity_nonneg _ _ _
  · exact bulkReal_lintegral hab hi hOld
  · exact bulkReal_lintegral hab hQ hNew

#print axioms AdmissiblePair.collarFlux_boundary
#print axioms AdmissiblePair.collar_slice_account

end
end MumfordShah
