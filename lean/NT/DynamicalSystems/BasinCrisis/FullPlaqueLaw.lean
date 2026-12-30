import NT.DynamicalSystems.BasinCrisis.PlaqueLawLimit
import NT.DynamicalSystems.BasinCrisis.PlaqueDensity

namespace BasinCrisis

open Set Real Function MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- Length on the common closed unit parameter interval. Its
endpoints have zero measure, so it also serves for half-open cuts. -/
def unitPlaqueLength : ProbabilityMeasure PlaqueInterval :=
  ⟨(volume : Measure ℝ).comap Subtype.val, ⟨by
    rw [comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,
      Subtype.range_coe,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]⟩⟩

/-- The genuine normalized pushforward on a complete image
piece, expressed as a probability on the common unit interval.
The comparison is a measure inequality on all measurable sets. -/
theorem normalized_full_plaque_law (g : ℝ→ℝ) (hg : Differentiable ℝ g)
    (hPos : ∀ x, 0 < deriv g x) {a b t D : ℝ} (hab : a < b)
    (ha : g a=t) (hb : g b=t+1)
    (hDist : ∀ x∈Icc a b, ∀ y∈Icc a b, |log (deriv g x)-log (deriv g y)|≤D) :
    ∃ p : ProbabilityMeasure PlaqueInterval,
      (p : Measure PlaqueInterval)=
        (((ENNReal.ofReal (b-a))⁻¹ • (volume : Measure ℝ).restrict (Icc a b)).map
          (fun s => g s-t)).comap Subtype.val ∧
      ENNReal.ofReal (exp (-D)) • (unitPlaqueLength : Measure PlaqueInterval) ≤
        (p : Measure PlaqueInterval) ∧
      (p : Measure PlaqueInterval) ≤ ENNReal.ofReal (exp D) •
        (unitPlaqueLength : Measure PlaqueInterval) := by
  let q := ENNReal.ofReal (b-a)
  let B := Icc (0:ℝ) 1
  let G : ℝ→ℝ := fun s => g s-t
  let V := (volume : Measure ℝ).restrict (Icc a b)
  let P : Measure PlaqueInterval := ((q⁻¹ • V).map G).comap Subtype.val
  let E (S : Set PlaqueInterval) : Set ℝ := (fun r : ℝ => r-t) ⁻¹' (Subtype.val '' S)
  have hQ : q≠0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hQ' : q≠∞ := ENNReal.ofReal_ne_top
  have hMeas (S : Set PlaqueInterval) (hS : MeasurableSet S) :
      MeasurableSet (Subtype.val '' S) := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hS
  have hE (S : Set PlaqueInterval) (hS : MeasurableSet S) : MeasurableSet (E S) :=
    (hMeas S hS).preimage (measurable_id.sub_const _)
  have hES (S : Set PlaqueInterval) : E S⊆Icc t (t+1) := by
    intro x hx
    obtain ⟨u,_,he⟩ := hx
    have hU := u.property
    change 0≤(u:ℝ) ∧ (u:ℝ)≤1 at hU
    change (u:ℝ)=x-t at he
    exact ⟨by linarith only [hU.1,he],by linarith only [hU.2,he]⟩
  have hTrans (S : Set PlaqueInterval) (hS : MeasurableSet S) :
      volume (E S)=(unitPlaqueLength : Measure PlaqueInterval) S := by
    change volume (E S)=(volume : Measure ℝ).comap Subtype.val S
    rw [comap_subtype_coe_apply measurableSet_Icc]
    exact (measurePreserving_add_right (volume : Measure ℝ) (-t)).measure_preimage (hMeas S hS).nullMeasurableSet
  have hP (S : Set PlaqueInterval) (hS : MeasurableSet S) :
      P S=volume (Icc a b ∩ g ⁻¹' E S)/q := by
    unfold P
    rw [comap_subtype_coe_apply measurableSet_Icc,
      Measure.map_apply (hg.continuous.measurable.sub_const _) (hMeas S hS),
      Measure.smul_apply,Measure.restrict_apply ((hMeas S hS).preimage (hg.continuous.measurable.sub_const _)),
      ENNReal.div_eq_inv_mul,smul_eq_mul]
    rw [inter_comm]
    rfl
  have hOne : P univ=1 := by
    rw [hP _ MeasurableSet.univ]
    have hm : Monotone g := (strictMono_of_deriv_pos hPos).monotone
    have hf : Icc a b ∩ g ⁻¹' E univ=Icc a b := by
      apply subset_antisymm inter_subset_left
      intro x hx
      refine ⟨hx,?_⟩
      have hL := hm hx.1
      have hU := hm hx.2
      rw [ha] at hL
      rw [hb] at hU
      exact ⟨⟨g x-t,⟨by linarith only [hL],by linarith only [hU]⟩⟩,mem_univ _,rfl⟩
    rw [hf,Real.volume_Icc]
    exact ENNReal.div_self hQ hQ'
  refine ⟨⟨P,⟨hOne⟩⟩,rfl,?_,?_⟩
  · refine Measure.le_iff.mpr fun S hS => ?_
    change (ENNReal.ofReal (exp (-D)) • (unitPlaqueLength : Measure PlaqueInterval)) S≤P S
    rw [Measure.smul_apply,smul_eq_mul,←hTrans _ hS,hP _ hS]
    exact (unit_plaque_pushforward_density g hg hPos hab ha hb hDist _ (hE _ hS) (hES _)).1
  · refine Measure.le_iff.mpr fun S hS => ?_
    change P S≤(ENNReal.ofReal (exp D) • (unitPlaqueLength : Measure PlaqueInterval)) S
    rw [Measure.smul_apply,smul_eq_mul,←hTrans _ hS,hP _ hS]
    exact (unit_plaque_pushforward_density g hg hPos hab ha hb hDist _ (hE _ hS) (hES _)).2

#print axioms normalized_full_plaque_law

end
end BasinCrisis
