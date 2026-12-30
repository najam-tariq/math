import NT.MathematicalPhysics.Aklt.CoarseCoupledUpdate
import Mathlib.Probability.Kernel.Composition.MeasureComp

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace AKLT.CoarseRegion

variable {d : ℕ}

noncomputable def disagreementProfile (U : Finset (Base d))
    (Q : Measure (HubDirections U × HubDirections U)) (a : HubSlots U) : ℝ≥0∞ :=
  Q (disagreement U a)

noncomputable def matrixEntry (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U) : ℝ≥0∞ :=
  ENNReal.ofReal (influenceEntry U r v a)

theorem matrixEntry_row (U : Finset (Base d)) (v : HubSlots U) :
    ∑ a : HubSlots U, matrixEntry U (8*(d+1)) v a ≤ (1/2 : ℝ≥0∞) := by
  unfold matrixEntry
  rw [←ENNReal.ofReal_sum_of_nonneg (fun a _ => influenceEntry_nonneg U _ v a)]
  calc
    _ ≤ ENNReal.ofReal (1/2:ℝ) := ENNReal.ofReal_le_ofReal (influenceEntry_row U v)
    _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num

private noncomputable def dIndicator (U : Finset (Base d)) (a : HubSlots U) :
    (HubDirections U × HubDirections U) → ℝ≥0∞ :=
  (disagreement U a).indicator 1

private theorem dIndicator_apply (U : Finset (Base d)) (a : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    dIndicator U a q = if q.1 a=q.2 a then 0 else 1 := by
  classical
  by_cases h : q.1 a=q.2 a <;> simp [dIndicator,disagreement,h]

private theorem dIndicator_measurable (U : Finset (Base d)) (a : HubSlots U) :
    Measurable (dIndicator U a) := measurable_const.indicator (measurableSet_disagreement U a)

theorem coupledHubUpdate_law_here (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U)) :
    disagreementProfile U (coupledHubUpdate U r v ∘ₘ Q) v ≤
      ∑ a : HubSlots U, matrixEntry U r v a * disagreementProfile U Q a := by
  classical
  unfold disagreementProfile
  rw [Measure.bind_apply (measurableSet_disagreement U v) (Kernel.aemeasurable _)]
  have pointwise (q : HubDirections U × HubDirections U) :
      coupledHubUpdate U r v q (disagreement U v) ≤
        ∑ a : HubSlots U, matrixEntry U r v a * dIndicator U a q := by
    refine (coupledHubUpdate_here U r v q).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply sum_congr rfl
      intro a _
      by_cases h : q.1 a=q.2 a <;> simp [dIndicator_apply,h,matrixEntry]
    · intro a _
      by_cases h : q.1 a=q.2 a
      · simp [h]
      · simpa only [h,if_false] using influenceEntry_nonneg U r v a
  refine (lintegral_mono pointwise).trans_eq ?_
  rw [lintegral_finset_sum _ (fun a _ => measurable_const.mul (dIndicator_measurable U a))]
  apply sum_congr rfl
  intro a _
  rw [lintegral_const_mul _ (dIndicator_measurable U a),dIndicator,
    lintegral_indicator_one (measurableSet_disagreement U a)]

theorem coupledHubUpdate_law_away (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U)) (ha : a≠v) :
    disagreementProfile U (coupledHubUpdate U r v ∘ₘ Q) a = disagreementProfile U Q a := by
  classical
  unfold disagreementProfile
  rw [Measure.bind_apply (measurableSet_disagreement U a) (Kernel.aemeasurable _)]
  calc
    _ = ∫⁻ q, dIndicator U a q ∂Q := by
      apply lintegral_congr
      intro q
      rw [coupledHubUpdate_away U r v a q ha,dIndicator_apply]
    _ = _ := lintegral_indicator_one (measurableSet_disagreement U a)

/-- The first marginal evolves by the single-configuration heat-bath kernel. -/
theorem coupledHubUpdate_law_fst (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U)) :
    (coupledHubUpdate U r v ∘ₘ Q).map Prod.fst = singleHubUpdate U r v ∘ₘ Q.map Prod.fst := by
  ext s hs
  rw [Measure.map_comp Q _ measurable_fst,
    Measure.bind_apply hs (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
  apply lintegral_congr
  intro q
  rw [Kernel.map_apply _ measurable_fst,coupledHubUpdate_fst,singleHubUpdate_apply]

/-- The second marginal evolves by the same single-configuration kernel. -/
theorem coupledHubUpdate_law_snd (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (Q : Measure (HubDirections U × HubDirections U)) :
    (coupledHubUpdate U r v ∘ₘ Q).map Prod.snd = singleHubUpdate U r v ∘ₘ Q.map Prod.snd := by
  ext s hs
  rw [Measure.map_comp Q _ measurable_snd,
    Measure.bind_apply hs (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_snd]
  apply lintegral_congr
  intro q
  rw [Kernel.map_apply _ measurable_snd,coupledHubUpdate_snd,singleHubUpdate_apply]

#print axioms coupledHubUpdate_law_fst
#print axioms coupledHubUpdate_law_snd
#print axioms matrixEntry_row
#print axioms coupledHubUpdate_law_here
#print axioms coupledHubUpdate_law_away

end AKLT.CoarseRegion
