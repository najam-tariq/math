import NT.QuantumInformation.BellInjection.GaussianRadial

open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal
namespace FastScramblers
noncomputable section

lemma comap_subtype_withDensity_eq {S : Type*} [MeasurableSpace S] {s : Set S}
    (hs : MeasurableSet s) (μ : Measure S) (w : S → ℝ≥0∞) :
    (μ.withDensity w).comap (Subtype.val : s → S) =
      (μ.comap (Subtype.val : s → S)).withDensity (fun x => w x.1) := by
  ext u hu
  rw [comap_subtype_coe_apply hs,withDensity_apply _ (hs.subtype_image hu),
    withDensity_apply _ hu,setLIntegral_subtype hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev GaussianNonzero (E : Type*) [Zero E] := ({0}ᶜ : Set E)

def gaussianNonzeroMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure (GaussianNonzero E) :=
  (stdGaussian E).comap (Subtype.val : GaussianNonzero E → E)

def gaussianRadialFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Measure (Ioi (0:ℝ)) :=
  (Measure.volumeIoiPow (Module.finrank ℝ E-1)).withDensity
    (fun r => standardRadialProfile (Module.finrank ℝ E) r.1)

instance : SFinite (gaussianRadialFactor E) := by unfold gaussianRadialFactor; infer_instance

def gaussianDirection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    GaussianNonzero E → UnitSphere E :=
  Prod.fst ∘ homeomorphUnitSphereProd E

def gaussianRadius (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    GaussianNonzero E → Ioi (0:ℝ) :=
  Prod.snd ∘ homeomorphUnitSphereProd E

lemma gaussianDirection_measurable : Measurable (gaussianDirection E) :=
  measurable_fst.comp (homeomorphUnitSphereProd E).measurable

lemma gaussianRadius_measurable : Measurable (gaussianRadius E) :=
  measurable_snd.comp (homeomorphUnitSphereProd E).measurable

@[simp] lemma gaussianRadius_coe (x : GaussianNonzero E) :
    ((gaussianRadius E x):ℝ)=‖(x:E)‖ :=
  homeomorphUnitSphereProd_apply_snd_coe E x

/-- Polar pushforward of the standard Gaussian on the nonzero
subspace. Before normalizing either factor, the direction is exactly
the volume-induced sphere measure used by the archive. -/
theorem stdGaussian_polar_raw :
    (gaussianNonzeroMeasure E).map (homeomorphUnitSphereProd E) =
      (volume : Measure E).toSphere.prod (gaussianRadialFactor E) := by
  let μ : Measure E := volume
  let ν := Measure.volumeIoiPow (Module.finrank ℝ E-1)
  let ρ := μ.toSphere
  let w : UnitSphere E × Ioi (0:ℝ) → ℝ≥0∞ := fun z =>
    standardRadialProfile (Module.finrank ℝ E) z.2.1
  have hwm : Measurable w := (standardRadialProfile_measurable _).comp
    (measurable_subtype_coe.comp measurable_snd)
  have hM := measurePreserving_withDensity_comp (μ.measurePreserving_homeomorphUnitSphereProd)
    (w := w) hwm
  have hmap := hM.map_eq
  unfold gaussianNonzeroMeasure
  rw [stdGaussian_radial,comap_subtype_withDensity_eq (measurableSet_singleton _).compl]
  change ((μ.comap (Subtype.val : GaussianNonzero E → E)).withDensity
    (fun x => standardRadialProfile (Module.finrank ℝ E) ‖(x:E)‖)).map (homeomorphUnitSphereProd E) =
      ρ.prod (gaussianRadialFactor E)
  have hw : (fun x : GaussianNonzero E => standardRadialProfile (Module.finrank ℝ E) ‖(x:E)‖) =
      w ∘ homeomorphUnitSphereProd E := by
    funext x
    rw [Function.comp_apply]
    change _ = standardRadialProfile _ (((homeomorphUnitSphereProd E x).2):ℝ)
    rw [homeomorphUnitSphereProd_apply_snd_coe]
  rw [hw,hmap]
  exact (prod_withDensity_right ((standardRadialProfile_measurable _).comp measurable_subtype_coe)).symm

variable [Nontrivial E]

lemma stdGaussian_singleton_zero : (stdGaussian E) ({0} : Set E)=0 := by
  rw [stdGaussian_radial]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton _)

lemma gaussianNonzeroMeasure_univ : (gaussianNonzeroMeasure E) Set.univ=1 := by
  unfold gaussianNonzeroMeasure
  rw [comap_subtype_coe_apply (measurableSet_singleton _).compl,
    Set.image_univ,Subtype.range_coe,
    measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    stdGaussian_singleton_zero,tsub_zero,measure_univ]

instance : IsProbabilityMeasure (gaussianNonzeroMeasure E) := ⟨gaussianNonzeroMeasure_univ⟩

lemma gaussianRadialFactor_univ :
    (gaussianRadialFactor E) Set.univ=(((volume : Measure E).toSphere) Set.univ)⁻¹ := by
  let ρ := (volume : Measure E).toSphere
  let ν := gaussianRadialFactor E
  have h := congrArg (fun μ : Measure (UnitSphere E × Ioi (0:ℝ)) => μ Set.univ)
    (stdGaussian_polar_raw (E := E))
  change ((gaussianNonzeroMeasure E).map (homeomorphUnitSphereProd E)) Set.univ = (ρ.prod ν) Set.univ at h
  rw [Measure.map_apply (homeomorphUnitSphereProd E).measurable MeasurableSet.univ,
    Set.preimage_univ,gaussianNonzeroMeasure_univ] at h
  have ht : ρ Set.univ*ν Set.univ=1 := by
    calc
      _ = (ρ.prod ν) (Set.univ ×ˢ Set.univ) := (Measure.prod_prod _ _).symm
      _ = _ := by rw [Set.univ_prod_univ]; exact h.symm
  have hn : ρ Set.univ≠0 := by
    intro h'
    exact Measure.toSphere_ne_zero (volume : Measure E) (Measure.measure_univ_eq_zero.mp h')
  have hf : ρ Set.univ≠∞ := (measure_lt_top _ _).ne
  calc
    ν Set.univ = ((ρ Set.univ)⁻¹*ρ Set.univ)*ν Set.univ := by
      rw [ENNReal.inv_mul_cancel hn hf,one_mul]
    _ = (ρ Set.univ)⁻¹*(ρ Set.univ*ν Set.univ) := mul_assoc _ _ _
    _ = _ := by rw [ht,mul_one]

/-- Dividing a standard Gaussian by its norm samples precisely the
existing Haar-sphere probability, not a newly assumed angular law. -/
theorem gaussianDirection_pushforward :
    (gaussianNonzeroMeasure E).map (gaussianDirection E)=uniformSphere E := by
  unfold gaussianDirection uniformSphere
  rw [← Measure.map_map measurable_fst (homeomorphUnitSphereProd E).measurable,stdGaussian_polar_raw,
    Measure.map_fst_prod,gaussianRadialFactor_univ]

/-- The direction and the radius of the standard Gaussian are
independent; the normalized angular factor is the archive's sphere law. -/
theorem stdGaussian_polar_factorization :
    (gaussianNonzeroMeasure E).map (homeomorphUnitSphereProd E) =
      (uniformSphere E).prod ((gaussianNonzeroMeasure E).map (gaussianRadius E)) := by
  let ρ := (volume : Measure E).toSphere
  unfold gaussianRadius uniformSphere
  rw [← Measure.map_map measurable_snd (homeomorphUnitSphereProd E).measurable,stdGaussian_polar_raw,
    Measure.map_snd_prod,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have hn : ρ Set.univ≠0 := by
    intro h
    exact Measure.toSphere_ne_zero (volume : Measure E) (Measure.measure_univ_eq_zero.mp h)
  rw [ENNReal.inv_mul_cancel hn (measure_lt_top _ _).ne,one_smul]

#print axioms stdGaussian_polar_raw
#print axioms gaussianDirection_pushforward
#print axioms stdGaussian_polar_factorization

end
end FastScramblers
