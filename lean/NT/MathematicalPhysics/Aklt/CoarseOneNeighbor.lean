import NT.MathematicalPhysics.Aklt.CoarseSpecification

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace AKLT.CoarseRegion

variable {d : ℕ}

theorem coarseNeighbor_injective (x : Base d) : Function.Injective (coarseNeighbor x) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have he := congrFun h i
  rw [coarseNeighbor_apply,coarseNeighbor_apply] at he
  by_cases hij : i=j
  · subst j
    cases s <;> cases t <;> simp_all <;> omega
  · cases s <;> cases t <;> simp_all

theorem otherHub_eq_neighbor (U : Finset (Base d)) (v : HubSlots U) (c : Eligible U)
    (hc : Incident U v c) :
    (otherHub U v c).val = coarseNeighbor v.val (incidentDirection U v c) := by
  classical
  by_cases hL : leftHub U c=v
  · have he : c.val.1=v.val := congrArg Subtype.val hL
    simp [otherHub,incidentDirection,hL,coarseNeighbor,rightHub,he]
  · have hR := hc.resolve_left hL
    have he : c.val.1+Site.unit c.val.2=v.val := congrArg Subtype.val hR
    simp only [otherHub,incidentDirection,hL,if_false,coarseNeighbor,if_true]
    change c.val.1 = v.val-Site.unit c.val.2
    simp [←he]

theorem otherHub_injOn (U : Finset (Base d)) (v : HubSlots U) :
    Set.InjOn (otherHub U v) (↑(incidentChains U v) : Set (Eligible U)) := by
  intro a ha b hb he
  apply incidentDirection_injOn U v ha hb
  apply coarseNeighbor_injective v.val
  rw [← otherHub_eq_neighbor U v a ((mem_incidentChains U v a).mp ha),
    ← otherHub_eq_neighbor U v b ((mem_incidentChains U v b).mp hb),he]

theorem oneHubWeight_integral_pos (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (v : HubSlots U) : 0 < ∫ w, oneHubWeight U r h v w ∂sphereUniform := by
  have hm : 0<(1-|coarseCoupling d r|)^(incidentChains U v).card :=
    pow_pos (sub_pos.mpr (coarseCoupling_lt_one d r)) _
  exact hm.trans_le (by
    simpa using (integral_mono (integrable_const ((1-|coarseCoupling d r|)^(incidentChains U v).card))
      (sphere_integrable_continuous (oneHubWeight_continuous U r h v)) (oneHubWeight_lower U r h v)))

/-- Absorb the common local factors into a probability law. The
normalized L¹ distance is exactly the same on either side. -/
theorem normalizedVariation_common_factor (f g g' : Sphere → ℝ)
    (hf : Measurable f) (hfint : Integrable f sphereUniform) (hfpos : ∀ w, 0 ≤ f w)
    (hm : 0 < ∫ w, f w ∂sphereUniform)
    (hB : (∫ w, f w*g w ∂sphereUniform) ≠ 0)
    (hB' : (∫ w, f w*g' w ∂sphereUniform) ≠ 0) :
    let A := ∫ w, f w ∂sphereUniform
    let ν := sphereUniform.withDensity (fun w => ENNReal.ofReal (f w/A))
    IsProbabilityMeasure ν ∧
      normalizedVariation sphereUniform (fun w => f w*g w) (fun w => f w*g' w)
        = normalizedVariation ν g g' := by
  let A := ∫ w, f w ∂sphereUniform
  let ν := sphereUniform.withDensity (fun w => ENNReal.ofReal (f w/A))
  have hp (w : Sphere) : 0≤f w/A := div_nonneg (hfpos w) hm.le
  have hn (k : Sphere → ℝ) :
      (∫ w, k w ∂ν) = (∫ w, f w*k w ∂sphereUniform)/A := by
    change (∫ w, k w ∂sphereUniform.withDensity
      (fun w => ENNReal.ofReal (f w/A))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (hf.div_const A).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) k]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
    have hpoint (w : Sphere) : f w/A*k w = (f w*k w)*A⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    simp_rw [hpoint]
    rw [integral_mul_const,div_eq_mul_inv]
  change IsProbabilityMeasure ν ∧ _
  constructor
  · constructor
    change (sphereUniform.withDensity (fun w => ENNReal.ofReal (f w/A))) Set.univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hfint.div_const A) (ae_of_all _ hp)]
    have he : (∫ w, f w/A ∂sphereUniform)=1 := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
      exact mul_inv_cancel₀ hm.ne'
    rw [he,ENNReal.ofReal_one]
  · change normalizedVariation sphereUniform (fun w => f w*g w) (fun w => f w*g' w)
      = normalizedVariation ν g g'
    unfold normalizedVariation
    rw [hn g,hn g']
    let B := ∫ y, f y*g y ∂sphereUniform
    let B' := ∫ y, f y*g' y ∂sphereUniform
    rw [hn (fun w => |g w/(B/A)-g' w/(B'/A)|)]
    congr 1
    rw [div_eq_mul_inv,←integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ (fun w => ?_)
    change |f w*g w/B-f w*g' w/B'| = f w*|g w/(B/A)-g' w/(B'/A)| * A⁻¹
    rw [show f w*|g w/(B/A)-g' w/(B'/A)| * A⁻¹ =
        (f w/A)*|g w/(B/A)-g' w/(B'/A)| by rw [div_eq_mul_inv]; ring]
    rw [←abs_of_nonneg (hp w),←abs_mul]
    congr 1
    field_simp [show A≠0 from hm.ne',show B≠0 from hB,show B'≠0 from hB']

/-- Changing one actual assembled neighbor costs at most the
checked single-edge influence, with every other incident factor
kept in the common reference measure. -/
theorem oneHub_actual_neighbor_influence (U : Finset (Base d)) (r : ℕ)
    (v : HubSlots U) (h h' : HubDirections U) (c : Eligible U) (hc : c∈incidentChains U v)
    (he : ∀ a, a≠otherHub U v c → h a=h' a) :
    normalizedVariation sphereUniform (oneHubWeight U r h v) (oneHubWeight U r h' v) ≤
      2*|coarseCoupling d r|/(1-|coarseCoupling d r|) := by
  classical
  let γ := coarseCoupling d r
  let S := (incidentChains U v).erase c
  let f (w : Sphere) := ∏ a∈S, biasedFactor γ (h (otherHub U v a)) w
  let g := biasedFactor γ (h (otherHub U v c))
  let g' := biasedFactor γ (h' (otherHub U v c))
  have hF : Continuous f := by
    unfold f
    apply continuous_finset_prod
    intro a _
    unfold biasedFactor
    refine continuous_const.add (continuous_const.mul ?_)
    unfold dot
    exact continuous_finset_sum _ (fun i _ => (continuous_direction i).mul continuous_const)
  have hf (w : Sphere) : (1-|γ|)^S.card ≤ f w := by
    unfold f
    simpa only [prod_const] using
      prod_le_prod (s:=S) (f:=fun _ => 1-|γ|) (fun _ _ => sub_nonneg.mpr (coarseCoupling_lt_one d r).le)
        (fun _ _ => biasedFactor_lower _ _ _)
  have h₀ : 0<(1-|γ|)^S.card := pow_pos (sub_pos.mpr (coarseCoupling_lt_one d r)) _
  have hFint := sphere_integrable_continuous hF
  have hA : 0 < ∫ w, f w ∂sphereUniform :=
    h₀.trans_le (by simpa using integral_mono (integrable_const ((1-|γ|)^S.card)) hFint hf)
  have hl (w : Sphere) : oneHubWeight U r h v w=f w*g w := by
    unfold oneHubWeight
    rw [← prod_erase_mul _ _ hc]
  have hr (w : Sphere) : oneHubWeight U r h' v w=f w*g' w := by
    unfold oneHubWeight
    rw [← prod_erase_mul _ _ hc]
    have he' : (∏ a∈S, biasedFactor γ (h' (otherHub U v a)) w) = f w := by
      apply prod_congr rfl
      intro a ha
      have hn : otherHub U v a ≠ otherHub U v c := fun eq =>
        (mem_erase.mp ha).1 (otherHub_injOn U v (mem_erase.mp ha).2 hc eq)
      rw [he _ hn]
    rw [he']
  have hL : (∫ x, f x*g x ∂sphereUniform)≠0 := by
    simp_rw [←hl]
    exact (oneHubWeight_integral_pos U r h v).ne'
  have hR : (∫ x, f x*g' x ∂sphereUniform)≠0 := by
    simp_rw [←hr]
    exact (oneHubWeight_integral_pos U r h' v).ne'
  obtain ⟨hν,hvar⟩ := normalizedVariation_common_factor f g g' hF.measurable hFint
    (fun w => h₀.le.trans (hf w)) hA hL hR
  rw [funext hl,funext hr,hvar]
  letI := hν
  exact neighbor_influence _ (coarseCoupling_lt_one d r) _ _

#print axioms otherHub_injOn
#print axioms normalizedVariation_common_factor
#print axioms oneHub_actual_neighbor_influence

end AKLT.CoarseRegion
