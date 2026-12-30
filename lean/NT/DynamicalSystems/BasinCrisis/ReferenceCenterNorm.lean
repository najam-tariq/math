import NT.DynamicalSystems.BasinCrisis.ReferenceCenterDerivative

namespace BasinCrisis

open Filter Function Real Set MeasureTheory
open scoped Topology

noncomputable section

def centerDiagonal (a b : ℝ) : (ℝ×ℝ)→L[ℝ] (ℝ×ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem centerDiagonal_norm (a b : ℝ) : ‖centerDiagonal a b‖=max |a| |b| := by
  let D := centerDiagonal a b
  have hV (v : ℝ×ℝ) : D v=(a*v.1,b*v.2) := rfl
  have hU : ‖D‖ ≤ max |a| |b| := by
    refine D.opNorm_le_bound (le_max_of_le_left (abs_nonneg a)) fun v => ?_
    rw [hV,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    exact max_le (mul_le_mul (le_max_left _ _) (norm_fst_le v) (abs_nonneg _) (le_max_of_le_left (abs_nonneg _)))
      (mul_le_mul (le_max_right _ _) (norm_snd_le v) (abs_nonneg _) (le_max_of_le_left (abs_nonneg _)))
  have h1 : |a|≤‖D‖ := by
    have h := D.le_opNorm ((1:ℝ),(0:ℝ))
    rw [hV,Prod.norm_mk,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one,mul_one,
      mul_one,mul_zero,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at h
    exact h
  have h2 : |b|≤‖D‖ := by
    have h := D.le_opNorm ((0:ℝ),(1:ℝ))
    rw [hV,Prod.norm_mk,Prod.norm_mk,norm_one,norm_zero,max_eq_right zero_le_one,mul_one,
      mul_zero,mul_one,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs] at h
    exact h
  exact le_antisymm hU (max_le h1 h2)

/-- Project the derivative of a true lifted iterate to the
center plane, after restricting its input to that plane. -/
def referenceCenterOperator (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) (n : ℕ) :
    (ℝ×ℝ)→L[ℝ] (ℝ×ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
    ((fderiv ℝ ((referenceRealLift k δ ν ε η μ)^[n]) p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ×ℝ)))

theorem referenceCenterOperator_diag (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) (n : ℕ) :
    let F := reference k δ ν ε η μ
    let x := liftProjection p
    referenceCenterOperator k δ ν ε η μ p n =
      centerDiagonal (referenceMultiplierProduct F (physicalAngularMultiplier δ) n x)
        (referenceMultiplierProduct F (referenceHeightMultiplier ε) n x) := by
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ ((referenceRealLift k δ ν ε η μ)^[n]) p (0,v)).2 = _
  rw [reference_center_iterated_derivative]
  rfl

/-- The top reference center rate in the product max norm
is strictly negative on the selected ergodic state law.
This is the norm of the derivative of the actual lift,
not a bound on an artificial matrix process. -/
theorem reference_ergodic_negative_top_center_rate
    {δ ν ε η μ ρ B : ℝ} (hδ : 0 < δ) (hδ' : δ≤1/8)
    (P : GoodParameters ε η ρ) (hμ : μ≤0) (hμρ : |μ|≤ρ)
    (hεB : ε*B < 1) (hB : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ m : ProbabilityMeasure State,
      let F := reference k δ ν ε η μ
      Ergodic F (m : Measure State) ∧
      ∀ᵐ p ∂(m : Measure State), ∃ rate : ℝ, rate≤-(min (δ^2/16) (ε^2*η)) ∧
        ∀ q : LiftState, liftProjection q=p →
          Tendsto (fun n => log ‖referenceCenterOperator k δ ν ε η μ q n‖/(n:ℝ)) atTop (𝓝 rate) := by
  obtain ⟨k₀,h⟩ := reference_ergodic_negative_center_means (ν:=ν) hδ hδ' P hμ hμρ hεB hB
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨m,hE,hUpper,_hHor,hAng,hHei⟩ := h k hk
  let F := reference k δ ν ε η μ
  have hEach (i : ℕ) : ∀ᵐ p ∂(m : Measure State), (F^[i]) p∈upperBand := by
    have hMP := hE.toMeasurePreserving.iterate i
    have he := Measure.tendsto_ae_map (μ:=(m : Measure State)) hMP.measurable.aemeasurable
    rw [hMP.map_eq] at he
    exact he.eventually hUpper
  have hScalar :=
    reference_center_scalar_rates hδ hδ' P.positive_step.le hεB hB m hE hUpper hAng hHei
  refine ⟨m,hE,?_⟩
  filter_upwards [hScalar,ae_all_iff.mpr hEach] with p hp hOrbit
  obtain ⟨lθ,lz,hlθ,hlz,htθ,htz⟩ := hp
  refine ⟨max lθ lz,max_le ?_ ?_,?_⟩
  · exact hlθ.trans (by simpa only [neg_div] using
      (neg_le_neg (min_le_left (δ^2/16) (ε^2*η))))
  · exact hlz.trans (neg_le_neg (min_le_right _ _))
  · intro q hq
    let a (n : ℕ) := referenceMultiplierProduct F (physicalAngularMultiplier δ) n p
    let b (n : ℕ) := referenceMultiplierProduct F (referenceHeightMultiplier ε) n p
    have ha (n : ℕ) : 0 < a n := Finset.prod_pos fun i _ =>
      (by norm_num : (0:ℝ)<3/4).trans_le (reference_angular_multiplier_bounds hδ.le hδ' _).1
    have hb (n : ℕ) : 0 < b n := Finset.prod_pos fun i _ =>
      (heightDerivative_on_upper P.positive_step.le hεB hB (hOrbit i)).1
    have hNorm (n : ℕ) : ‖referenceCenterOperator k δ ν ε η μ q n‖=max (a n) (b n) := by
      rw [referenceCenterOperator_diag,hq,centerDiagonal_norm,abs_of_pos (ha n),abs_of_pos (hb n)]
    have hNormRate (n : ℕ) :
        log ‖referenceCenterOperator k δ ν ε η μ q n‖/(n:ℝ)=
        max (log (a n)/(n:ℝ)) (log (b n)/(n:ℝ)) := by
      rw [hNorm n]
      rcases le_total (a n) (b n) with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (log_le_log (ha n) h) (by positivity))]
      · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (log_le_log (hb n) h) (by positivity))]
    simp_rw [hNormRate]
    exact htθ.max htz

#print axioms centerDiagonal_norm
#print axioms referenceCenterOperator_diag
#print axioms reference_ergodic_negative_top_center_rate

end
end BasinCrisis
