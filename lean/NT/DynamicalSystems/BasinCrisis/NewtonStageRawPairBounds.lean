import NT.DynamicalSystems.BasinCrisis.NewtonCenteredStageInputs
import NT.DynamicalSystems.BasinCrisis.NewtonRetainedCoefficientRestriction

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

theorem newton_restricted_shift_pair {R s α β : ℝ}
    (h : s < R) (u v : NewtonAnalytic R) :
    ‖(newtonRestrict h.le (newtonShiftAlg R α u-newtonShiftAlg R β v)).val‖ ≤
      ‖(u-v).val‖+(‖v.val‖/((R-s)/2))*|α-β| := by
  let r := newtonRestrict h.le
  have he : r (newtonShiftAlg R α u-newtonShiftAlg R β v) =
      r (newtonShiftAlg R α (u-v))+r (newtonShiftAlg R α v-newtonShiftAlg R β v) := by
    simp only [map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((newtonRestrict_val_norm_le _ _).trans (stripShift_norm_le α _))
    (newton_restricted_shift_variation h α β v))

theorem newton_restricted_vector_shift_pair {R s α β B A : ℝ}
    (h : s < R) (u v : NewtonAnalyticVector R)
    (hd : newtonVectorSup (u-v) ≤ A) (hm : newtonVectorSup v ≤ B) :
    newtonVectorSup (newtonAnalyticVectorRestrict h.le (newtonVectorShift R α u)-
      newtonAnalyticVectorRestrict h.le (newtonVectorShift R β v)) ≤ A+(B/((R-s)/2))*|α-β| := by
  obtain ⟨h₀,h₁,h₂⟩ := newtonVectorSup_coordinates hd
  obtain ⟨g₀,g₁,g₂⟩ := newtonVectorSup_coordinates hm
  have hδ := (half_pos (sub_pos.mpr h)).le
  have col {u v : NewtonAnalytic R} (hx : ‖(u-v).val‖ ≤ A) (hy : ‖v.val‖ ≤ B) :
      ‖(newtonRestrict h.le (newtonShiftAlg R α u)-
        newtonRestrict h.le (newtonShiftAlg R β v)).val‖ ≤ A+(B/((R-s)/2))*|α-β| := by
    rw [← map_sub]
    exact (newton_restricted_shift_pair (α:=α) (β:=β) h u v).trans
      (add_le_add hx (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy hδ) (abs_nonneg _)))
  exact max_le (col h₀ g₀) (max_le (col h₁ g₁) (col h₂ g₂))

/-- The unshifted actual tangent in the mesh observation has the
mixed bound from the centered state norm. -/
theorem literal_centered_pair_tangent
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (h : literalCenteredPairSize X Y ≤ D) :
    let q := newtonMeasuredActive_lt s hw i
    newtonVectorSup (newtonLiftTangent q X.path.k-newtonLiftTangent q Y.path.k) ≤ D := by
  let q := newtonMeasuredActive_lt s hw i
  let u := newtonLiftTangent q X.path.k
  let v := newtonLiftTangent q Y.path.k
  have ht := (newtonActive_dist_components h).2.1
  change ‖newtonVectorBounded u-newtonVectorBounded v‖ ≤ D at ht
  apply newtonVectorSup_le_of_eval (dist_nonneg.trans h)
  intro z
  exact ((newtonVectorBounded u-newtonVectorBounded v).norm_coe_le_norm z).trans ht

theorem newton_sampleFirst_basis_size {R s B : ℝ} (I : NewtonAdmissiblePath R)
    (h : s ≤ R) (v : NewtonParameterizedState) (hv : ‖v‖ = 1) (hB : 0 ≤ B)
    (hD : ∀ z : fourierStrip s, ‖I.ambient.first (newtonLiftPath I.k I.μ I.ν z)‖ ≤ B) :
    newtonVectorSup (I.sampleFirst h v) ≤ B := by
  apply newtonVectorSup_le_of_eval hB
  intro z
  rw [I.sampleFirst_eval]
  have h := (I.ambient.first (newtonLiftPath I.k I.μ I.ν z)).le_opNorm v
  rw [hv,mul_one] at h
  exact h.trans (hD z)

/-- The four actual ambient derivative columns used by the top rows,
including both physical parameter columns. -/
structure NewtonRawColumnBounds {s : ℝ} (X : NewtonSampledColumns s) (B : ℝ) : Prop where
  fast : newtonVectorSup X.fast ≤ B
  slow : newtonVectorSup X.slow ≤ B
  height : newtonVectorSup X.height ≤ B
  angle : newtonVectorSup X.angle ≤ B

def newtonRawColumnsDifference {s : ℝ} (X Y : NewtonSampledColumns s) : NewtonSampledColumns s :=
  ⟨X.tangent-Y.tangent,X.fast-Y.fast,X.slow-Y.slow,X.height-Y.height,X.angle-Y.angle⟩

set_option maxHeartbeats 1150000 in
/-- The old and new sampled derivative columns are compared on the
same actual narrower strip, using the centered stage metric and
common physical balls. -/
theorem literal_stage_raw_columns_from_common_balls
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D t r K : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t ≤ newtonFiveWork s w i 0) (h : literalCenteredPairSize X Y ≤ D)
    (c : fourierStrip t → NewtonParameterizedState) (hK : 0 ≤ K)
    (hBall : ∀ z, closedBall (c z) r ⊆ A.tube)
    (hSecond : ∀ z x, x ∈ closedBall (c z) r → ‖A.second x‖ ≤ K)
    (hFirst : ∀ z : fourierStrip t, ‖A.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K)
    (hX : ∀ z, newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r) :
    NewtonRawColumnBounds (Y.old.raw.restrict ht) K ∧
    NewtonRawColumnBounds (newtonRawColumnsDifference (X.old.raw.restrict ht) (Y.old.raw.restrict ht))
      (K*(D+|α-β|)) := by
  let q := newtonMeasuredActive_lt s hw i
  let hR := ht.trans q.le
  have hD := dist_nonneg.trans h
  have hD₁ : 0 ≤ D+|α-β| := by positivity
  have hPaths (z : fourierStrip t) :
      ‖newtonLiftPath X.path.k X.path.μ X.path.ν z-newtonLiftPath Y.path.k Y.path.μ Y.path.ν z‖ ≤ D+|α-β| :=
    (literal_centered_pair_path_inputs X Y h).2.2.2.2 (stripInclusion ht z)
  have hFirst' (z : fourierStrip t) : ‖Y.path.ambient.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K := by
    rw [Y.map_eq]
    exact hFirst z
  have hcol (v : NewtonParameterizedState) (hv : ‖v‖ = 1) :
      newtonVectorSup (X.path.sampleFirst hR v-Y.path.sampleFirst hR v) ≤ K*(D+|α-β|) := by
    apply first_sample_variation_on_common_balls _ _ hR hR (Y.map_eq.trans X.map_eq.symm) c v hv hK hD₁
    · simpa only [X.map_eq] using hBall
    · simpa only [X.map_eq] using hSecond
    · exact hX
    · exact hY
    · exact hPaths
  have hXr : X.old.raw.restrict ht = newtonSampledColumns X.path (lt_of_le_of_lt ht q) α :=
    (newtonSampledColumns_restrict_width X.path q ht α).symm
  have hYr : Y.old.raw.restrict ht = newtonSampledColumns Y.path (lt_of_le_of_lt ht q) β :=
    (newtonSampledColumns_restrict_width Y.path q ht β).symm
  rw [hXr,hYr]
  exact ⟨⟨newton_sampleFirst_basis_size _ hR _ (newtonAmbientBasis_norm (1:Fin 5)) hK hFirst',
      newton_sampleFirst_basis_size _ hR _ (newtonAmbientBasis_norm (2:Fin 5)) hK hFirst',
      newton_sampleFirst_basis_size _ hR _ (newtonAmbientBasis_norm (3:Fin 5)) hK hFirst',
      newton_sampleFirst_basis_size _ hR _ (newtonAmbientBasis_norm (4:Fin 5)) hK hFirst'⟩,
    ⟨hcol _ (newtonAmbientBasis_norm (1:Fin 5)),hcol _ (newtonAmbientBasis_norm (2:Fin 5)),
      hcol _ (newtonAmbientBasis_norm (3:Fin 5)),hcol _ (newtonAmbientBasis_norm (4:Fin 5))⟩⟩

#print axioms literal_centered_pair_tangent
#print axioms literal_stage_raw_columns_from_common_balls

end
end CoupledNewtonData
end BasinCrisis
