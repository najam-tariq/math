import NT.DynamicalSystems.AutonomousAttractor.ClockSectionFourier

namespace AutonomousStrange

open MeasureTheory Set Filter Function
open scoped BigOperators Topology ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The vertical coordinate of a point in the fundamental roof strip. -/
def InRoof (R : X→ℝ) (p : X×ℝ) : Prop := 0≤p.2 ∧ p.2<R p.1

def phasedSection (freq : ℝ) (f : X×ℝ→ℂ) (p : X×ℝ) : ℂ :=
  clockCharacter (-freq*p.2)*f p

def shortBand (b : ℝ) : Set ℝ := Ico 0 b

def sectionAverage (b freq : ℝ) (f : X×ℝ→ℂ) (x : X) : ℂ :=
  b⁻¹ • ∫ u in shortBand b, phasedSection freq f (x,u)

/-- The two eigenrelations for paths that remain in one vertical fiber or
cross the roof exactly once. They are stated in height coordinates; no
evaluation at the null section of height zero is assumed. -/
structure RoofEigenRelations (μ : Measure X) (T : X→X) (R : X→ℝ)
    (freq : ℝ) (f : X×ℝ→ℂ) : Prop where
  within : ∀ᵐ p ∂(μ.prod volume), ∀ᵐ u ∂(volume : Measure ℝ),
    InRoof R p → InRoof R (p.1,u) →
      f (p.1,u) = clockCharacter (freq*(u-p.2))*f p
  across : ∀ᵐ p ∂(μ.prod volume), ∀ᵐ u ∂(volume : Measure ℝ),
    InRoof R p → InRoof R (T p.1,u) →
      f (T p.1,u) = clockCharacter (freq*(R p.1-p.2+u))*f p

theorem shortBand_measureReal {b : ℝ} (hb : 0<b) : volume.real (shortBand b) = b := by
  rw [shortBand,measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hb.le]

theorem shortBand_restrict_real_univ {b : ℝ} (hb : 0<b) :
    (volume.restrict (shortBand b)).real univ = b := by
  rw [measureReal_def,Measure.restrict_apply_univ]
  exact shortBand_measureReal hb

theorem shortBand_restrict_ne_zero {b : ℝ} (hb : 0<b) :
    (volume : Measure ℝ).restrict (shortBand b) ≠ 0 := by
  intro h
  have hvol : volume (shortBand b) = ENNReal.ofReal b := by
    rw [shortBand,Real.volume_Ico,sub_zero]
  have hz := congrArg (fun m : Measure ℝ => m univ) h
  change (volume.restrict (shortBand b)) univ = (0 : Measure ℝ) univ at hz
  rw [Measure.restrict_apply_univ, hvol] at hz
  exact (ENNReal.ofReal_ne_zero_iff.mpr hb) (by simpa using hz)

omit [MeasurableSpace X] in
theorem phasedSection_norm (freq : ℝ) (f : X×ℝ→ℂ) (p : X×ℝ) :
    ‖phasedSection freq f p‖=‖f p‖ := by
  rw [phasedSection,norm_mul,clockCharacter_norm,one_mul]

theorem sectionAverage_ae_representation
    {μ : Measure X} {T : X→X} {R : X→ℝ} {b freq : ℝ} {f : X×ℝ→ℂ}
    (hb : 0<b) (hR : ∀ x, b≤R x) (hE : RoofEigenRelations μ T R freq f) :
    ∀ᵐ p ∂(μ.prod volume), InRoof R p →
      sectionAverage b freq f p.1 = phasedSection freq f p := by
  filter_upwards [hE.within] with p hp
  intro hpR
  have h : (fun u => phasedSection freq f (p.1,u)) =ᵐ[volume.restrict (shortBand b)]
      fun _ => phasedSection freq f p := by
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [hp] with u hu huB
    have huR : InRoof R (p.1,u) := ⟨huB.1,huB.2.trans_le (hR p.1)⟩
    have he := hu hpR huR
    change clockCharacter (-freq*u)*f (p.1,u) = clockCharacter (-freq*p.2)*f p
    rw [he,← mul_assoc,← clockCharacter_add,show -freq*u+freq*(u-p.2)=-freq*p.2 by ring]
  rw [sectionAverage,integral_congr_ae h,integral_const,shortBand_restrict_real_univ hb]
  calc
    _ = (b⁻¹*b:ℝ) • phasedSection freq f p := smul_smul (b⁻¹ : ℝ) b _
    _ = _ := by
      rw [inv_mul_cancel₀ hb.ne']
      exact one_smul ℝ _

theorem sectionAverage_ae_band {μ : Measure X} [SFinite μ]
    {T : X→X} {R : X→ℝ} {b freq : ℝ} {f : X×ℝ→ℂ}
    (hb : 0<b) (hR : ∀ x, b≤R x) (hE : RoofEigenRelations μ T R freq f) :
    ∀ᵐ x ∂μ, ∀ᵐ u ∂volume.restrict (shortBand b),
      sectionAverage b freq f x = phasedSection freq f (x,u) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (sectionAverage_ae_representation hb hR hE)] with x hx
  apply (ae_restrict_iff' measurableSet_Ico).mpr
  filter_upwards [hx] with u hu huB
  exact hu ⟨huB.1,huB.2.trans_le (hR x)⟩

/-- A genuine roof crossing gives the section cocycle almost everywhere.
The fixed band supplies positive-measure choices of both heights. -/
theorem sectionAverage_cocycle {μ : Measure X} [SFinite μ]
    {T : X→X} {R : X→ℝ} {b freq : ℝ} {f : X×ℝ→ℂ}
    (hb : 0<b) (hR : ∀ x, b≤R x) (hT : MeasurePreserving T μ μ)
    (hE : RoofEigenRelations μ T R freq f) :
    ∀ᵐ x ∂μ, sectionAverage b freq f (T x) =
      clockCharacter (freq*R x)*sectionAverage b freq f x := by
  let ρ := volume.restrict (shortBand b)
  letI : NeZero ρ := ⟨shortBand_restrict_ne_zero hb⟩
  have hRep := sectionAverage_ae_band hb hR hE
  have hRepT := hT.quasiMeasurePreserving.ae hRep
  have hAcross : ∀ᵐ x ∂μ, ∀ᵐ s ∂ρ, ∀ᵐ u ∂ρ,
      f (T x,u) = clockCharacter (freq*(R x-s+u))*f (x,s) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hE.across] with x hx
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [hx] with s hs hsB
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [hs] with u hu huB
    exact hu ⟨hsB.1,hsB.2.trans_le (hR x)⟩ ⟨huB.1,huB.2.trans_le (hR (T x))⟩
  filter_upwards [hRep,hRepT,hAcross] with x hS hU hX
  obtain ⟨s,hs,hCross⟩ := (hS.and hX).exists
  obtain ⟨u,hu,he⟩ := (hU.and hCross).exists
  rw [hs,hu]
  change clockCharacter (-freq*u)*f (T x,u) =
    clockCharacter (freq*R x)*(clockCharacter (-freq*s)*f (x,s))
  rw [he,← mul_assoc,← mul_assoc,← clockCharacter_add,← clockCharacter_add]
  congr 2
  ring

theorem band_product_le (μ : Measure X) [SFinite μ] (b : ℝ) :
    μ.prod (volume.restrict (shortBand b)) ≤ μ.prod volume := by
  calc
    _ = (μ.restrict univ).prod (volume.restrict (shortBand b)) := by rw [Measure.restrict_univ]
    _ = (μ.prod volume).restrict (univ ×ˢ shortBand b) := Measure.prod_restrict _ _
    _ ≤ _ := Measure.restrict_le_self

/-- The section coefficient is in L², with no assumption about pointwise
values of a representative at height zero. -/
theorem sectionAverage_memLp {μ : Measure X} [IsFiniteMeasure μ]
    {T : X→X} {R : X→ℝ} {b freq : ℝ} {f : X×ℝ→ℂ}
    (hb : 0<b) (hR : ∀ x, b≤R x) (hf : MemLp f 2 (μ.prod volume))
    (hE : RoofEigenRelations μ T R freq f) :
    MemLp (sectionAverage b freq f) 2 μ := by
  let ρ := volume.restrict (shortBand b)
  letI : IsFiniteMeasure ρ := ⟨by
    change (volume.restrict (shortBand b)) univ < ∞
    rw [Measure.restrict_apply_univ,shortBand,Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  have hf' : MemLp f 2 (μ.prod ρ) := hf.mono_measure (band_product_le μ b)
  have hRep := sectionAverage_ae_band hb hR hE
  have hI : Integrable f (μ.prod ρ) := MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) hf'
  have hchar : Continuous clockCharacter := by unfold clockCharacter; fun_prop
  have hcharM : AEStronglyMeasurable (fun p : X×ℝ => clockCharacter (-freq*p.2)) (μ.prod ρ) :=
    (hchar.measurable.comp (measurable_const.mul measurable_snd)).aestronglyMeasurable
  have hGauge : Integrable (phasedSection freq f) (μ.prod ρ) :=
    hI.bdd_smul 1 hcharM (ae_of_all _ fun p => (clockCharacter_norm _).le)
  have hm : AEStronglyMeasurable (sectionAverage b freq f) μ :=
    (continuous_const_smul (b⁻¹ : ℝ)).comp_aestronglyMeasurable
      hGauge.integral_prod_left.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hL : Integrable (fun x => b⁻¹*(∫ u, ‖f (x,u)‖^2 ∂ρ)) μ :=
    (MemLp.integrable_norm_pow (p := 2) hf' (by decide)).integral_prod_left.const_mul _
  refine hL.congr ?_
  filter_upwards [hRep] with x hx
  have he : (fun u => ‖f (x,u)‖^2) =ᵐ[ρ] fun _ => ‖sectionAverage b freq f x‖^2 := by
    filter_upwards [hx] with u hu
    rw [← phasedSection_norm freq f (x,u), ← hu]
  rw [integral_congr_ae he,integral_const,shortBand_restrict_real_univ hb,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]

#print axioms sectionAverage_ae_representation
#print axioms sectionAverage_cocycle
#print axioms sectionAverage_memLp

end
end AutonomousStrange
