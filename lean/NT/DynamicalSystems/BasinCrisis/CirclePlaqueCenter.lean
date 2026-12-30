import NT.DynamicalSystems.BasinCrisis.ReferencePlaqueDistribution
import NT.DynamicalSystems.BasinCrisis.FullPlaqueLaw

namespace BasinCrisis

open Set Function MeasureTheory Real
open scoped Topology ENNReal

noncomputable section

/-- The angular logarithm is Lipschitz in the physical phase
metric. The estimate does not require a chosen lift of a chart. -/
theorem physical_angular_log_phase_variation {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (x θ φ : Circle) :
    |log (physicalAngularMultiplier δ (x,θ,0))-
      log (physicalAngularMultiplier δ (x,φ,0))| ≤ 20*δ*dist θ φ := by
  obtain ⟨a, ha : (a:Circle)=x⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, hb : (b:Circle)=θ⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨t, ht : (t:Circle)=φ⟩ := QuotientAddGroup.mk_surjective φ
  let j := round (b-t)
  have hZero : (((j:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
  have hφ : ((t+(j:ℝ):ℝ):Circle)=φ := by rw [AddCircle.coe_add,hZero,add_zero,ht]
  have hh : dist θ φ=|b-(t+(j:ℝ))| := by
    rw [←hb,←ht,dist_eq_norm,←AddCircle.coe_sub,AddCircle.norm_eq]
    simp only [inv_one,one_mul,mul_one,j]
    congr 1
    ring
  have h : (x,θ,0)=liftProjection (a,b,0) := by simp only [liftProjection,ha,hb]
  have h' : (x,φ,0)=liftProjection (a,t+(j:ℝ),0) := by simp only [liftProjection,ha,hφ]
  rw [h,h',physicalAngularMultiplier_liftProjection,physicalAngularMultiplier_liftProjection,hh]
  exact angular_log_phase_variation hδ hδ' a b (t+(j:ℝ))

theorem unitPlaqueLength_circle :
    MeasurePreserving (fun t : PlaqueInterval => ((t:ℝ):Circle))
      (unitPlaqueLength : Measure PlaqueInterval) volume := by
  let qR : ℝ→Circle := (↑)
  refine ⟨(AddCircle.continuous_mk' (p:=(1:ℝ))).measurable.comp measurable_subtype_coe,?_⟩
  change ((volume : Measure ℝ).comap Subtype.val).map (qR ∘ Subtype.val)=volume
  have hqR : Measurable qR := (AddCircle.continuous_mk' (p:=(1:ℝ))).measurable
  rw [←Measure.map_map hqR measurable_subtype_coe,
    map_comap_subtype_coe measurableSet_Icc, ←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  letI : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  simpa only [qR,zero_add] using (AddCircle.measurePreserving_mk (1:ℝ) 0).map_eq

/-- An angular chart with the stated oscillation in circle
distance has the same contraction estimate as a real graph.
In particular a weak limit need not inherit a chosen real lift. -/
theorem physical_unit_plaque_angular_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (θ : PlaqueInterval→Circle) (hθ : Continuous θ)
    (hTilt : ∀ s t : PlaqueInterval, dist (θ s) (θ t)≤δ/320) :
    (∫ t, log (physicalAngularMultiplier δ (((t:ℝ):Circle),θ t,0))
      ∂(unitPlaqueLength : Measure PlaqueInterval))≤-δ^2/16 := by
  let θ₀ := θ ⟨0,by norm_num⟩
  let q : PlaqueInterval→Circle := fun t => ((t:ℝ):Circle)
  let p (x : Circle) := log (physicalAngularMultiplier δ (x,θ₀,0))
  let f (t : PlaqueInterval) := log (physicalAngularMultiplier δ (q t,θ t,0))
  have hp : Continuous p := (physical_angular_log_continuous hδ.le hδ').comp
    (continuous_id.prodMk continuous_const)
  have hq : Continuous q := (AddCircle.continuous_mk' (p:=(1:ℝ))).comp continuous_subtype_val
  have hf : Continuous f := (physical_angular_log_continuous hδ.le hδ').comp
    (hq.prodMk (hθ.prodMk continuous_const))
  have hIf : Integrable f (unitPlaqueLength : Measure PlaqueInterval) := integrableOn_univ.mp
    (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hIg₀ : Integrable p (volume : Measure Circle) := integrableOn_univ.mp
    (hp.continuousOn.integrableOn_compact isCompact_univ)
  have hIg : Integrable (fun t => p (q t)) (unitPlaqueLength : Measure PlaqueInterval) :=
    unitPlaqueLength_circle.integrable_comp_of_integrable hIg₀
  have hMono (t : PlaqueInterval) : f t≤ p (q t)+δ^2/16 := by
    have h := (physical_angular_log_phase_variation hδ.le hδ' (q t) (θ t) θ₀).trans
      (mul_le_mul_of_nonneg_left (hTilt t ⟨0,by norm_num⟩) (by positivity : 0≤20*δ))
    have H := (le_abs_self (f t-p (q t))).trans h
    linarith only [H]
  have hMean : (∫ x : Circle, p x)≤-δ^2/8 := by
    letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
    rw [←AddCircle.intervalIntegral_preimage (1:ℝ) 0 p,zero_add]
    obtain ⟨b,hb : (b:Circle)=θ₀⟩ := QuotientAddGroup.mk_surjective θ₀
    have h (x : ℝ) : p (x:Circle)=log (angularMultiplier δ x b) := by
      unfold p
      rw [←hb]
      exact congrArg log (physicalAngularMultiplier_liftProjection δ (x,b,0))
    simp_rw [h]
    exact angular_log_mean hδ hδ' b
  have hInt := integral_mono hIf (hIg.add (integrable_const _)) hMono
  change (∫ t, f t ∂(unitPlaqueLength : Measure PlaqueInterval)) ≤
    ∫ t, p (q t)+δ^2/16 ∂(unitPlaqueLength : Measure PlaqueInterval) at hInt
  rw [integral_add hIg (integrable_const _),integral_const,probReal_univ,one_smul] at hInt
  have hPub := integral_map (μ:=(unitPlaqueLength : Measure PlaqueInterval))
    unitPlaqueLength_circle.measurable.aemeasurable (f:=p) hp.aestronglyMeasurable
  rw [unitPlaqueLength_circle.map_eq] at hPub
  change (∫ x : Circle, p x)=(∫ t, p (q t) ∂(unitPlaqueLength : Measure PlaqueInterval)) at hPub
  rw [←hPub] at hInt
  linarith only [hInt,hMean]

#print axioms physical_angular_log_phase_variation
#print axioms unitPlaqueLength_circle
#print axioms physical_unit_plaque_angular_mean

end
end BasinCrisis
